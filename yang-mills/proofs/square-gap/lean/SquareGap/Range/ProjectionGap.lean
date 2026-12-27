module

public import SquareGap.Range.EnergyBudget
public import SquareGap.FieldClasses

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
open Results.YMSquareBound.Layers

namespace Results.YMSquareBound.Range
namespace Overlap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : Layers H}
  {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {P : Allocation} {w : Fin 4 → ℝ} {g : ℝ}

lemma evaluate (L : Layers H) (f : Fin 4 → H) (y : H) (m : ∀ i, f i ∈ L.space {i})
    (hy : ∀ i : Fin 4, L.P {i} y = 0) (t : ℝ) (w : Fin 4 → ℝ) :
    L.energy w (t • L.one + (∑ i, f i) + y) =
      (∑ i, w i * (‖f i‖ ^ 2 - ‖L.P (others i) (f i)‖ ^ 2)) + (∑ i, w i) * ‖y‖ ^ 2 -
      ∑ i, w i * (‖L.P (others i) y‖ ^ 2 + 2 * ⟪residual L i (f i), y⟫) := by
  rw [Layers.energy, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have mem : t • L.one + ∑ j ∈ univ.erase i, f j ∈ L.space (others i) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (L.one_mem _))
      (Submodule.sum_mem _ fun j hj => L.mono (singleton_subset_iff.mpr hj) (m j))
  have p : ⟪f i, y⟫ = 0 := by
    calc
      _ = ⟪L.P {i} (f i), y⟫ := by rw [L.P_of_mem (m i)]
      _ = 0 := by rw [L.inner_P, hy i, inner_zero_right]
  have h := L.rest_split mem p
  rw [add_assoc (t • L.one) _ (f i), sum_erase_add _ _ (mem_univ i)] at h
  rw [h, residual_inner L i _ hy]
  ring

lemma centered_norm (L : Layers H) (f : Fin 4 → H) (y : H) (m : ∀ i, f i ∈ L.space {i})
    (hz : ∀ i, ⟪f i, L.one⟫ = 0) (hy : ∀ i : Fin 4, L.P {i} y = 0) (t : ℝ) :
    ‖t • L.one + (∑ i, f i) + y‖ ^ 2 - ⟪t • L.one + (∑ i, f i) + y, L.one⟫ ^ 2 =
      ‖∑ i, f i‖ ^ 2 + ‖y‖ ^ 2 := by
  have ortho (i : Fin 4) (x : H) (mx : x ∈ L.space {i}) : ⟪y, x⟫ = 0 := by
    rw [← L.P_of_mem mx, ← L.inner_P, hy, inner_zero_left]
  have zy := ortho 0 _ (L.one_mem _)
  have fz : ⟪∑ i, f i, L.one⟫ = 0 := by simp only [sum_inner, hz, sum_const_zero]
  have yf : ⟪y, ∑ i, f i⟫ = 0 := by
    rw [inner_sum]
    exact sum_eq_zero fun i _ => ortho i _ (m i)
  rw [add_assoc, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, L.norm_one, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm _ L.one, inner_add_left, real_inner_comm y (∑ i, f i), zy, fz, yf]
  ring

lemma split (test : Valid P a d b w g) (pairs : L.Pairs a d b) {f : Fin 4 → H}
    (m : ∀ i, f i ∈ L.space {i}) (z : ∀ i, ⟪f i, L.one⟫ = 0)
    {y : H} (hy : ∀ i : Fin 4, L.P {i} y = 0) (t : ℝ) :
    g * (‖t • L.one + (∑ i, f i) + y‖ ^ 2 - ⟪t • L.one + (∑ i, f i) + y, L.one⟫ ^ 2) ≤
      L.energy w (t • L.one + (∑ i, f i) + y) := by
  rw [centered_norm L f y m z hy, evaluate L f y m hy, ← test.sum]
  have s := singles test pairs m z
  have v := overlap L test.first.1 test.first.2 test.next
    (fun i j ij => (pairs.two i j ij).weaken (test.cap₂ i j ij))
    (fun i j k ij ik jk => (pairs.one i j k ij ik jk).weaken (test.cap₃ i j k ij ik jk))
    test.wt test.positive.1 test.positive.2 test.re test.ve
    (fun i => residual_mem L i (f i)) hy
  apply le_of_mul_le_mul_left _ (mul_pos test.positive.1 test.positive.2)
  unfold Allocation.R at s
  linarith only [v, s]

lemma by_parts [CompleteSpace H] (L : Layers H) {T : Set H} (closed : IsClosed T)
    (test : ∀ (f : Fin 4 → H) (y : H) (t : ℝ), (∀ i, f i ∈ L.space {i}) → (∀ i, ⟪f i, L.one⟫ = 0) →
      (∀ i : Fin 4, L.P {i} y = 0) → t • L.one + (∑ i, f i) + y ∈ T) (x : H) : x ∈ T := by
  let S := (⨆ i : Fin 4, L.space {i} : Submodule ℝ H)
  let M := S.topologicalClosure
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure S).completeSpace_coe
  let y := x - M.starProjection x
  have hy (i : Fin 4) : L.P {i} y = 0 := by
    have le : L.space {i} ≤ M := (le_iSup (fun j => L.space {j}) i).trans (Submodule.le_topologicalClosure S)
    have h : ⟪y, L.P {i} y⟫ = 0 := Submodule.starProjection_inner_eq_zero x _ (le (L.P_mem _ _))
    rw [L.inner_P_self] at h
    simpa using h
  have sub : (S : Set H) ⊆ (fun u => u + y) ⁻¹' T := by
    intro u hu
    obtain ⟨p, hp, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp (fun i : Fin 4 => L.space {i}) u).mp hu
    let a := fun i => ⟪p i, L.one⟫
    have b := test (fun i => p i - a i • L.one) y (∑ i, a i)
      (fun i => Submodule.sub_mem _ (hp i) (Submodule.smul_mem _ _ (L.one_mem _)))
      (fun i => by rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, L.norm_one]; simp [a]) hy
    rw [sum_sub_distrib, sum_smul, add_sub_cancel, ← Finsupp.sum_fintype p (fun _ x => x) (fun _ => rfl), e] at b
    exact b
  have e := closure_minimal sub (closed.preimage (continuous_id.add continuous_const))
    (show M.starProjection x ∈ closure (S : Set H) from Submodule.starProjection_apply_mem M x)
  change M.starProjection x + y ∈ T at e
  simpa only [y, add_sub_cancel] using e

theorem gap [CompleteSpace H] (test : Valid P a d b w g) (pairs : L.Pairs a d b) (x : H) :
    g * (‖x‖ ^ 2 - ⟪x, L.one⟫ ^ 2) ≤ L.energy w x := by
  apply by_parts L (T := {v | g * (‖v‖ ^ 2 - ⟪v, L.one⟫ ^ 2) ≤ L.energy w v}) _ _ x
  · exact isClosed_le (continuous_const.mul ((continuous_id.norm.pow 2).sub
      ((continuous_id.inner continuous_const).pow 2))) (L.continuous_energy w)
  · exact fun _ _ t m z hy => split test pairs m z hy t

open YMMassGap.VolumeGap.LocalGap Results.YMPlaquetteGap

theorem weighted {S : Fun (Fin 4)} (pairs : (layers S).Pairs a d b) (σ : Equiv.Perm (Fin 4))
    (test : Valid P (fun i j => a (σ i) (σ j)) (fun i j => d (σ i) (σ j))
      (fun i j k => b (σ i) (σ j) (σ k)) (fun i => w (σ i)) g) :
    Weighted S g w := by
  intro F
  let v : State S := F
  have eq := gap test (pairs.relabel σ) (liftMap S v)
  rw [energy_relabel, energy_lift, ← real_inner_self_eq_norm_sq, inner_lift] at eq
  have e : (layers S).one = liftMap S (show State S from (1 : Fun (Fin 4))) := rfl
  change g * (_ - ⟪liftMap S v, (layers S).one⟫ ^ 2) ≤ _ at eq
  rw [e, inner_lift] at eq
  exact eq

end Overlap
end Results.YMSquareBound.Range
