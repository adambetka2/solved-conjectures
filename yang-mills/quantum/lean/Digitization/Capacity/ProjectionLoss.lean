module

public import Digitization.Capacity.CoherentStates

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped InnerProductSpace
open Finset Module
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R ι : Type} [Fintype R] [Fintype ι]

theorem loss_bounds {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    p ≤ loss p ∧ loss p ≤ 1 ∧ loss p ^ 2 = p * (loss p + 1 - p) := by
  have h : p ^ 2 ≤ 4 * p - 3 * p ^ 2 := by nlinarith
  have hs := Real.sq_sqrt ((sq_nonneg _).trans h)
  have hn := Real.sqrt_nonneg (4 * p - 3 * p ^ 2)
  unfold loss
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (1 - p)]

theorem loss_mono {q p : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    loss q ≤ loss p := by
  obtain ⟨hqf, _, hq2⟩ := loss_bounds hq (hqp.trans hp)
  obtain ⟨hpf, _, hp2⟩ := loss_bounds (hq.trans hqp) hp
  by_contra! h
  have h1 : 0 ≤ (p - q) * (loss p + 1 - p - q) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 < (loss q - loss p) * (loss q + loss p - q) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem threshold_spec {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < threshold ε ∧ threshold ε < 1 ∧ loss (threshold ε) = ε := by
  have hd : 0 ≤ 1 + 2 * ε - 3 * ε ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (1 + 2 * ε - 3 * ε ^ 2)
  have ht : 0 < threshold ε := by unfold threshold; nlinarith
  have he : threshold ε ≤ ε := by unfold threshold; nlinarith
  obtain ⟨hl, _, hsq⟩ := loss_bounds ht.le (he.trans h1.le)
  have hEq : ε ^ 2 = threshold ε * (ε + 1 - threshold ε) := by
    unfold threshold; nlinarith
  refine ⟨ht, he.trans_lt h1, ?_⟩
  apply (mul_left_inj' (show loss (threshold ε) + ε - threshold ε ≠ 0 by linarith)).mp
  nlinarith

private lemma scaled_expect (F : H →ₗ[ℂ] H) (a b : ℝ) (x y : H) :
    expect F ((a : ℂ) • x + (b : ℂ) • y) =
      a ^ 2 * expect F x + b ^ 2 * expect F y +
      a * b * ((⟪x, F y⟫_ℂ).re + (⟪y, F x⟫_ℂ).re) := by
  simp only [expect, map_add, map_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right]
  simp [Complex.mul_re]
  ring

private lemma expect_id (x : H) : expect LinearMap.id x = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma effect_cut {F : H →ₗ[ℂ] H} (hF : IsEffect F) (z x : H)
    (hz : ‖z‖ ^ 2 = 1) (hx : ‖x‖ ^ 2 + ‖z - x‖ ^ 2 = 1) :
    expect F z - expect F x ≤ loss (‖z - x‖ ^ 2) := by
  let q := ‖z - x‖ ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  change ‖x‖ ^ 2 + q = 1 at hx
  change _ ≤ loss q
  rcases hq.eq_or_lt with hzero | hq'
  · have h : z = x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero.symm))
    simp [← hzero, loss, h]
  let d := Real.sqrt (4 * q - 3 * q ^ 2)
  have hd2 : d ^ 2 = 4 * q - 3 * q ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg ‖x‖])
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖x‖])
  let a := q / d
  have ha : 0 < a := div_pos hq' hd
  have had : a * d = q := div_mul_cancel₀ _ hd.ne'
  have ha2 : a ^ 2 * (4 - 3 * q) = q := by
    apply (mul_right_inj' hq'.ne').mp
    calc
      _ = a ^ 2 * d ^ 2 := by rw [hd2]; ring
      _ = _ := by rw [← mul_pow, had]; ring
  let w (a b : ℝ) := (a : ℂ) • z + (b : ℂ) • x
  have hpol : 4 * a * (expect F z - expect F x) =
      expect F (w (a+1) (a-1)) - expect F (w (a-1) (a+1)) := by
    unfold w
    rw [scaled_expect, scaled_expect]
    ring
  have hc : (⟪z, x⟫_ℂ).re = 1 - q := by
    have hh : q = 1 - 2 * (⟪z, x⟫_ℂ).re + ‖x‖ ^ 2 := by
      unfold q
      rw [norm_sub_sq (𝕜 := ℂ), hz]
      rfl
    linarith
  have hw : ‖w (a+1) (a-1)‖ ^ 2 = 4 * a * loss q := by
    have he := scaled_expect (LinearMap.id : H →ₗ[ℂ] H) (a+1) (a-1) z x
    have hrev : (⟪x,z⟫_ℂ).re = (⟪z,x⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) x z
    simp only [expect_id, LinearMap.id_apply, hz, hrev, hc, show ‖x‖ ^ 2 = 1-q by linarith] at he
    change _ = 4 * a * ((q+d)/2)
    unfold w
    rw [he]
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 4 * a by positivity)
  rw [hpol, ← hw]
  exact (sub_le_self _ (hF _).1).trans (hF _).2

lemma register_joint {K : ι → H →ₗ[ℂ] H} {m : ℕ} (h : Register K m) (ψ : Joint H R) :
    ∑ i, ‖act (K i) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => h.1 (ψ j)

private lemma effect_compl (F : H →ₗ[ℂ] H) (x : H) :
    expect (LinearMap.id - F) x = ‖x‖ ^ 2 - expect F x := by
  rw [← expect_id]
  simp only [expect, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]

variable [FiniteDimensional ℂ H]

def resetMap (u : H) (L : Submodule ℂ H) :
    Option (Fin (finrank ℂ Lᗮ)) → H →ₗ[ℂ] H
  | none => L.starProjection.toLinearMap
  | some i => (InnerProductSpace.rankOne ℂ u ((stdOrthonormalBasis ℂ Lᗮ i : Lᗮ) : H)).toLinearMap

lemma reset_register (u : H) (L : Submodule ℂ H) (hu : ‖u‖ = 1) (huL : u ∈ L) :
    Register (resetMap u L) (finrank ℂ L) := by
  constructor
  · intro x
    rw [Fintype.sum_option, Submodule.norm_sq_eq_add_norm_sq_projection x L]
    congr 1
    change ∑ i, ‖(InnerProductSpace.rankOne ℂ u
      ((stdOrthonormalBasis ℂ Lᗮ i : Lᗮ) : H)) x‖ ^ 2 = _
    rw [← (stdOrthonormalBasis ℂ Lᗮ).sum_sq_norm_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      InnerProductSpace.rankOne_apply, norm_smul, hu, mul_one]
  · intro i
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    cases i with
    | none => exact L.starProjection_apply_mem x
    | some i =>
      change InnerProductSpace.rankOne ℂ u _ x ∈ L
      rw [InnerProductSpace.rankOne_apply]
      exact L.smul_mem _ huL

theorem finite_register_upper : RegisterUpper := by
  intro H _ _ _ A u L Λ p hu _ huL hΛ hp hp1 hcut
  have hr := reset_register u L hu huL
  refine ⟨_, inferInstance, resetMap u L, hr, ?_⟩
  intro R _ ψ hψ hE F hF
  let x := act (resetMap u L none) ψ
  let q := ‖ψ - x‖ ^ 2
  have hq : q ≤ p := by
    apply le_of_mul_le_mul_left _ hΛ
    rw [mul_comm Λ p]
    refine le_trans ?_ hE
    dsimp only [q, meanEnergy]
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact sum_le_sum fun j _ => hcut (ψ j)
  have hx : ‖x‖ ^ 2 + q = 1 := by
    rw [← hψ]
    unfold q
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (ψ j) L
    rw [Submodule.starProjection_orthogonal_val] at h
    exact h.symm
  have htest (B : Joint H R →ₗ[ℂ] Joint H R) (hB : IsEffect B) :
      expect B ψ - ∑ i, expect B (act (resetMap u L i) ψ) ≤ loss p := by
    have hmain := effect_cut hB ψ x hψ hx
    refine le_trans ?_ (hmain.trans (loss_mono (sq_nonneg _) hq hp1))
    exact sub_le_sub_left (single_le_sum (f := fun i => expect B (act (resetMap u L i) ψ))
      (fun i _ => (hB _).1) (mem_univ none)) _
  refine abs_le.mpr ⟨?_, htest F hF⟩
  have hc : IsEffect (LinearMap.id - F) := by
    intro v
    rw [effect_compl]
    exact ⟨sub_nonneg.mpr (hF v).2, sub_le_self _ (hF v).1⟩
  have h := htest _ hc
  simp only [effect_compl, sum_sub_distrib, register_joint hr] at h
  linarith

end Digitization.Capacity
