module

public import Digitization.Capacity.CoherentCapacity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped InnerProductSpace
open Finset Module
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {κ : Type} [Fintype κ] [FiniteDimensional ℂ H]

def countBelow (e : κ → ℝ) (Λ : ℝ) : ℕ := (univ.filter fun i => e i ≤ Λ).card

def SpectralRegister : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {κ : Type} [Fintype κ] (b : OrthonormalBasis κ ℂ H) (A : H →ₗ[ℂ] H)
    (e : κ → ℝ) (o : κ), e o = 0 → (∀ i, 0 ≤ e i) →
    (∀ i, A (b i) = (e i : ℂ) • b i) →
    ∀ E ε : ℝ, 0 < E → 0 < ε → ε < 1 →
    (∃ (ι : Type) (_ : Fintype ι) (K : ι → H →ₗ[ℂ] H),
      Register K (countBelow e (E / threshold ε)) ∧ Accurate A K E ε) ∧
    (∀ {ι : Type} [Fintype ι] {m : ℕ} (K : ι → H →ₗ[ℂ] H),
      Register K m → Accurate A K E ε → ∀ p : ℝ, threshold ε < p → p < 1 →
      ((countBelow e (E / p) - 1 : ℕ) : ℝ) *
        ((loss p - ε) / (p + Real.sqrt (p * (1 - p)))) ^ 2 ≤ m)

omit [FiniteDimensional ℂ H] in
private lemma energy_sum (b : OrthonormalBasis κ ℂ H) (A : H →ₗ[ℂ] H)
    (e : κ → ℝ) (hA : ∀ i, A (b i) = (e i : ℂ) • b i) (x : H) :
    expect A x = ∑ i, e i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  have hAx : A x = ∑ i, ⟪b i, x⟫_ℂ • ((e i : ℂ) • b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, hA, OrthonormalBasis.repr_apply_apply]
  unfold expect
  rw [hAx, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, inner_smul_right, ← mul_assoc, mul_comm _ (e i : ℂ),
    mul_assoc, ← inner_conj_symm x (b i), Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma cutoff (b : OrthonormalBasis κ ℂ H) (A : H →ₗ[ℂ] H)
    (e : κ → ℝ) (he : ∀ i, 0 ≤ e i) (hA : ∀ i, A (b i) = (e i : ℂ) • b i)
    (Λ : ℝ) (hΛ : 0 < Λ) (L : Submodule ℂ H) (hL : ∀ i, e i ≤ Λ → b i ∈ L) (x : H) :
    Λ * ‖x - L.starProjection x‖ ^ 2 ≤ expect A x := by
  classical
  let s := univ.filter fun i => e i ≤ Λ
  have hlo : ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 ≤ ‖L.starProjection x‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (b.orthonormal.sum_inner_products_le
      (s := s) (L.starProjection x))
    refine sum_congr rfl fun i hi => ?_
    have hiL := hL i (mem_filter.mp hi).2
    have hc : ⟪b i, L.starProjection x⟫_ℂ = ⟪b i, x⟫_ℂ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (⟨b i, hiL⟩ : L) x
    rw [hc]
  have hsplit := Submodule.norm_sq_eq_add_norm_sq_starProjection x L
  rw [Submodule.starProjection_orthogonal_val] at hsplit
  have hmass := (sum_add_sum_compl s (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2)).trans
    (b.sum_sq_norm_inner_right x)
  rw [energy_sum b A e hA x]
  calc
    _ ≤ Λ * ∑ i ∈ sᶜ, ‖⟪b i, x⟫_ℂ‖ ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
    _ ≤ ∑ i ∈ sᶜ, e i * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_of_not_ge (fun h => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (he i) (sq_nonneg _)

theorem above_threshold {p ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hp : threshold ε < p) (hp1 : p < 1) : ε < loss p := by
  obtain ⟨ht, ht1, hf⟩ := threshold_spec hε hε1
  obtain ⟨hl, _, h2⟩ := loss_bounds (ht.trans hp).le hp1.le
  have h3 := (loss_bounds ht.le ht1.le).2.2
  rw [← hf]
  refine (loss_mono ht.le hp.le hp1.le).lt_of_ne ?_
  intro h
  rw [h] at h3
  have hpos : 0 < (p - threshold ε) * (loss p + 1 - p - threshold ε) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem spectral_register : SpectralRegister := by
  classical
  intro H _ _ _ κ _ b A e o ho he hA E ε hE hε hε1
  obtain ⟨ht, ht1, hf⟩ := threshold_spec hε hε1
  have hzero : A (b o) = 0 := by simp [hA, ho]
  have hground : ‖b o‖ = 1 := b.orthonormal.1 o
  constructor
  · let Λ := E / threshold ε
    let s := univ.filter fun i => e i ≤ Λ
    let L := Submodule.span ℂ (Set.range fun i : ↥s => b i)
    have hΛ : 0 < Λ := div_pos hE ht
    have hL (i) (hi : e i ≤ Λ) : b i ∈ L :=
      Submodule.subset_span ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, rfl⟩
    have hrank : finrank ℂ L = countBelow e Λ := by
      have h := b.orthonormal.comp (fun i : ↥s => i.val) Subtype.val_injective
      exact (finrank_span_eq_card h.linearIndependent).trans (Fintype.card_coe _)
    obtain ⟨ι, hi, K, hr, hacc⟩ := finite_register_upper A (b o) L Λ (threshold ε)
      hground hzero (hL o (ho.le.trans hΛ.le)) hΛ ht.le ht1.le (cutoff b A e he hA Λ hΛ L hL)
    rw [hrank] at hr
    rw [hf, show threshold ε * Λ = E by exact mul_div_cancel₀ _ ht.ne'] at hacc
    exact ⟨ι, hi, K, hr, hacc⟩
  · intro ι _ m K hK hacc p htp hp1
    have hp := ht.trans htp
    let s := univ.filter fun i => e i ≤ E / p
    have hos : o ∈ s := mem_filter.mpr ⟨mem_univ _, ho.le.trans (div_pos hE hp).le⟩
    let D := (s.erase o).card
    have hcard : D = countBelow e (E / p) - 1 := card_erase_of_mem hos
    rw [← hcard]
    by_cases hD : D = 0
    · simp [hD]
    let f : Fin D ≃ ↥(s.erase o) := (Finset.equivFinOfCardEq rfl).symm
    let v := fun j => b (f j).val
    have hv : Orthonormal ℂ v :=
      b.orthonormal.comp _ (Subtype.val_injective.comp f.injective)
    have hort (j) : ⟪b o, v j⟫_ℂ = 0 :=
      b.orthonormal.inner_eq_zero (mem_erase.mp (f j).property).1.symm
    refine finite_register_lower A (b o) v K E ε p hground hzero hv hort (Nat.pos_of_ne_zero hD)
      hp hp1 hε.le (above_threshold hε hε1 htp hp1) ?_ hK hacc
    rw [mul_sum]
    calc
      _ ≤ ∑ _j : Fin D, E := by
        refine sum_le_sum fun j _ => ?_
        have hmem := (mem_filter.mp (mem_erase.mp (f j).property).2).2
        have hval : expect A (v j) = e (f j).val := by
          unfold expect v
          rw [hA, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
          simp
        rw [hval, mul_comm]
        exact (le_div_iff₀ hp).mp hmem
      _ = _ := by simp

end Digitization.Capacity
