module

public import Fusion.Geometry.Detector

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Detector

open Set MeasureTheory

variable (J : Detector)

theorem radius_nonneg : 0 ≤ J.radius := div_nonneg (sub_nonneg.mpr J.error.2) (by positivity)

theorem span_nonneg : 0 ≤ J.span := mul_nonneg (by positivity) J.radius_nonneg

theorem partition : ((J.n:ℝ)+1) * J.radius = J.A-J.δ := by
  unfold radius
  field_simp

theorem bias_eq : J.bias = J.δ+J.radius := by
  unfold bias span
  linarith [J.partition]

theorem budget : J.allowance = J.bias+J.span*J.ε := by
  unfold allowance bias
  ring

theorem allowance_nonneg : 0 ≤ J.allowance := by
  rw [budget,bias_eq]
  exact add_nonneg (add_nonneg J.error.1 J.radius_nonneg) (mul_nonneg J.span_nonneg J.noise.1)

theorem weight_bound (i : J.Channel) : |J.weight i| ≤ J.span := by
  have hi : (i.val:ℝ) ≤ J.n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hz : (0:ℝ) ≤ i.val := by positivity
  unfold weight span
  rw [abs_mul,abs_of_nonneg J.radius_nonneg]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) J.radius_nonneg

theorem index_mono : Monotone J.index := by
  intro x y h
  have := sub_nonneg.mpr J.error.2
  apply Fin.mk_le_mk.mpr
  exact min_le_min le_rfl (Nat.floor_mono (by gcongr))

theorem index_measurable : Measurable J.index := J.index_mono.measurable

theorem indexed {l t : ℝ} (hl : |l| ≤ J.A) (ht : |t-l| ≤ J.δ) :
    |J.weight (J.index t)-l| ≤ J.bias := by
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hr := J.radius_nonneg
  rcases lt_or_eq_of_le J.error.2 with he | he
  · let x := (J.n + 1 : ℝ) * (t + J.A - J.δ) / (2 * (J.A-J.δ))
    have hx : 2*J.radius*x = t + J.A - J.δ := by
      have := sub_pos.mpr he
      unfold radius x
      field_simp
    have hu : 2*J.radius*((min J.n ⌊x⌋₊:ℕ):ℝ) ≤ l+J.A := by
      rcases le_total x 0 with hz | hz
      · rw [Nat.floor_of_nonpos hz, min_eq_right (Nat.zero_le _)]
        push_cast
        linarith
      have h₁ : ((min J.n ⌊x⌋₊:ℕ):ℝ) ≤ x :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hz)
      linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*J.radius by positivity)]
    have hv : l+J.A ≤ 2*J.radius*(((min J.n ⌊x⌋₊:ℕ):ℝ)+1) + 2*J.δ := by
      rcases le_total J.n ⌊x⌋₊ with hz | hz
      · rw [min_eq_left hz]
        linarith [J.partition]
      rw [min_eq_right hz]
      linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le
        (show 0 ≤ 2*J.radius by positivity)]
    rw [weight,bias,span,abs_le]
    change _ ≤ (2 * ((min J.n ⌊x⌋₊:ℕ):ℝ) - J.n) * J.radius - l ∧
      (2 * ((min J.n ⌊x⌋₊:ℕ):ℝ) - J.n) * J.radius - l ≤ _
    constructor <;> linarith [J.partition]
  · have h₀ : J.radius = 0 := by simp [radius,he]
    simpa [weight,h₀,bias,span] using hl

end Fusion.Geometry.Detector
