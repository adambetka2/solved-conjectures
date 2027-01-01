module

public import CoverEntropy.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff

variable {V W : Type} [Fintype V] [DecidableEq W]

theorem lift_pos (π : V → W) {p : V → ℝ} (hp : ∀ x, 0 ≤ p x) {x : V} (hx : 0 < p x) :
    0 < liftLaw π p x := by
  have hm : x ∈ fibre π x := by simp [fibre]
  exact div_pos (hx.trans_le (single_le_sum (fun i _ => hp i) hm))
    (by exact_mod_cast card_pos.mpr ⟨x, hm⟩)

theorem ratio_sum (π : V → W) (p : V → ℝ) :
    ∑ y, p y / liftLaw π p y ≤ (Fintype.card V : ℝ) := by
  let S := univ.image π
  have hm : ∀ y ∈ (univ : Finset V), π y ∈ S := fun y hy => mem_image_of_mem π hy
  calc
    _ = ∑ z ∈ S, ∑ y ∈ univ.filter (fun y => π y = z), p y / liftLaw π p y :=
      (sum_fiberwise_of_maps_to hm _).symm
    _ ≤ ∑ z ∈ S, ∑ _y ∈ univ.filter (fun y => π y = z), (1 : ℝ) := by
      refine sum_le_sum fun z _ => ?_
      let s := univ.filter (fun y => π y = z)
      let a := ∑ y ∈ s, p y
      calc
        _ = ∑ y ∈ s, p y / (a / s.card) := by
          refine sum_congr rfl fun y hy => ?_
          simp only [liftLaw, fibre, (mem_filter.mp hy).2, a, s]
        _ ≤ _ := by
          rw [← sum_div, sum_const, nsmul_eq_mul, mul_one]
          change a / (a / (s.card : ℝ)) ≤ s.card
          by_cases h : a = 0
          · simp [h]
          rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ h]
    _ = _ := by rw [sum_fiberwise_of_maps_to hm]; simp

private theorem tangent {p w b : ℝ} (hp : 0 ≤ p) (hw : 0 < p → 0 < w) (hb : 0 < b) :
    b * (p * Real.log (p / w)) ≤
      2 * (|p - w| * Real.sqrt (p / w) + p * (1 - b + b * Real.log b)) := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have hw' := hw h
  let t := Real.sqrt (p / w)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos h hw')
  have ht2 : t ^ 2 = p / w := Real.sq_sqrt (div_pos h hw').le
  have he : t ^ 2 * w = p := (eq_div_iff hw'.ne').mp ht2
  have hlin : p * (t - 1) ≤ |p - w| * t := by
    rcases le_total t 1 with hl|hl
    · exact (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hl)).trans
        (mul_nonneg (abs_nonneg _) ht.le)
    have htw : t * w ≤ p := by
      rw [← he]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hw'.le
    exact (show p * (t - 1) ≤ (p - w) * t by linarith).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) ht.le)
  have hl := Real.log_le_sub_one_of_pos (div_pos ht hb)
  rw [Real.log_div ht.ne' hb.ne', show Real.log t = Real.log (p / w) / 2 from
    Real.log_sqrt (div_pos h hw').le] at hl
  have hh := (le_div_iff₀ hb).mp (show
    Real.log (p / w) / 2 - Real.log b + 1 ≤ t / b by linarith)
  change _ ≤ 2 * (|p - w| * t + _)
  linarith [mul_le_mul_of_nonneg_left hh hp]

theorem collision_bound : CollisionBound := by
  intro V W _ _ _ π B hB hsum
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by unfold n; positivity
  let b := 1 + residual π B
  have hr : 0 ≤ residual π B := Real.sqrt_nonneg _
  have hb : 0 < b := by unfold b; linarith
  let f (z : V × V) := |B z.1 z.2 - liftLaw π (B z.1) z.2|
  let g (z : V × V) := Real.sqrt (B z.1 z.2 / liftLaw π (B z.1) z.2)
  have hf : Real.sqrt (∑ z, f z ^ 2) = residual π B := by
    simp only [Fintype.sum_prod_type, f, sq_abs, residual]
  have hg : Real.sqrt (∑ z, g z ^ 2) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hn.le, ?_⟩
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _x : V, n := by
        refine sum_le_sum fun x _ => ?_
        apply le_trans _ (ratio_sum π (B x))
        refine sum_le_sum fun y _ => ?_
        by_cases hy : B x y = 0
        · simp [g, hy]
        exact le_of_eq (Real.sq_sqrt (div_nonneg (hB x y)
          (lift_pos π (hB x) ((hB x y).lt_of_ne (Ne.symm hy))).le))
      _ = n ^ 2 := by simp [n, sq]
  have hc := Real.sum_mul_le_sqrt_mul_sqrt univ f g
  rw [hf, Fintype.sum_prod_type] at hc
  have hcross := hc.trans (mul_le_mul_of_nonneg_left hg hr)
  have hbound : b * (∑ x, kl (B x) (liftLaw π (B x))) ≤
      2 * (residual π B * n + n * (1 - b + b * Real.log b)) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ x, 2 * ((∑ y, f (x,y) * g (x,y)) + 1 * (1 - b + b * Real.log b)) := by
        refine sum_le_sum fun x _ => ?_
        conv_rhs => arg 2; arg 2; lhs; rw [← hsum x]
        rw [kl, mul_sum, sum_mul, ← sum_add_distrib, mul_sum]
        exact sum_le_sum fun y _ => tangent (hB x y) (lift_pos π (hB x)) hb
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add_left hcross _) (by norm_num)
  unfold deficit
  apply (div_le_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hb
  exact hbound.trans (by unfold b; exact le_of_eq (by ring))

end CoverEntropy
end
