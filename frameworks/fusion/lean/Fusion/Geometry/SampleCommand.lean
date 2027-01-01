module

public import Fusion.Geometry.CurrentSteps

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Diagnostic

open Set

variable {Y : Type} {O : Diagnostic Y} {U t I J d ε : ℝ} {N : ℕ} {u q : ℕ → ℝ} {y : ℕ → Y}

theorem reverse_size (hI : 0 ≤ I) (t : ℝ) : |reverse I t| = I := by
  unfold reverse
  split <;> simp [abs_of_nonneg hI]

theorem reverse_margin (hI : 0 ≤ I) (t x : ℝ) :
    I + |t| - |t-x| ≤ |reverse I t - x| := by
  have he : |reverse I t - t| = I + |t| := by
    unfold reverse
    split
    · next ht =>
        rw [abs_of_nonneg ht,abs_of_nonpos (by linarith : -I-t ≤ 0)]
        ring
    · next ht =>
        rw [abs_of_neg (not_le.mp ht),abs_of_nonneg (by linarith : 0 ≤ I-t)]
        ring
  have h := abs_sub_le (reverse I t) x t
  rw [he,abs_sub_comm x t] at h
  linarith

theorem fixed_margin (hI : 0 ≤ I) {ξ : ℝ} (hξ : |ξ| ≤ U) (t : ℝ) :
    I-U+|t| ≤ |reverse I t-ξ-t| := by
  rw [sub_sub]
  apply le_trans _ (reverse_margin hI _ _)
  rw [show t-(ξ+t) = -ξ by ring,abs_neg]
  linarith

theorem limits (O : Diagnostic Y) (U t : ℝ) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (N : ℕ) (y : ℕ → Y) : steps I J N (O.sampled U t I J ∘ y) := by
  have hi : 0 ≤ min I (J/2) := le_min hI (by positivity)
  have he := min_le_right I (J/2)
  unfold steps
  simp only [Function.comp_apply,sampled]
  split
  · exact ⟨fun _ _ => (reverse_size hI t).le,fun _ _ => by rwa [sub_self,abs_zero]⟩
  refine ⟨fun i _ => (reverse_size hi _).le.trans (min_le_left _ _),?_⟩
  intro i _
  apply (abs_sub _ _).trans
  rw [reverse_size hi,reverse_size hi]
  linarith

theorem sharp_command (t : ℝ) (he : O.exactOn U) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    {ξ : ℝ} (hξ : |ξ| ≤ U) {z : Y} (hz : O.report ξ z) :
    O.clearance U t I J ≤ |O.sampled U t I J z - ξ - t| := by
  refine max_le (abs_nonneg _) ?_
  unfold sampled
  split
  · next h =>
      rw [max_eq_left h]
      exact fixed_margin hI hξ t
  next h =>
    rw [max_eq_right (not_le.mp h).le,sub_sub]
    apply le_trans _ (reverse_margin (le_min hI (by positivity)) _ _)
    rw [add_sub_add_right_eq_sub]
    linarith [abs_nonneg (O.estimate z+t),he.2.1 ξ hξ z hz]

theorem at_steps (t d : ℝ) (he : O.exactOn U) (hI : 0 ≤ I) (hJ : 0 ≤ J) :
    O.achieves U t I J d := by
  intro N y
  refine ⟨O.limits U t hI hJ N y,?_⟩
  intro x hx i hi
  exact sharp_command t he hI hJ (hx.1.1 i hi) (hx.2 i hi)

end Fusion.Geometry.Diagnostic
