module

public import Fusion.Geometry.OffsetRecords

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Diagnostic

open Set Real

variable {Y : Type} {O : Diagnostic Y} {U t I ξ : ℝ}

theorem saturation (O : Diagnostic Y) (t U : ℝ) (hI : 0 ≤ I) (y : Y) :
    |O.command t I U y| = I := by
  unfold command
  split <;> split <;> simp [abs_of_nonneg hI]

theorem separation (t I : ℝ) (he : O.exactOn U) (hξ : |ξ| ≤ U) {y : Y} (hy : O.report ξ y) :
    I - O.ambiguity t U ≤ |O.command t I U y - ξ - t| := by
  unfold ambiguity command
  rcases le_or_gt O.error (U - |t|) with h|h
  · rw [ite_eq_left h, min_eq_left h]
    obtain ⟨hl,hu⟩ := abs_le.mp (he.2.1 ξ hξ y hy)
    split
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  rw [min_eq_right h.le,ite_eq_right (not_le.mpr h),zero_add]
  obtain ⟨hl,hu⟩ := abs_le.mp hξ
  split
  · next ht =>
      rw [abs_of_nonneg ht]
      exact le_trans (by linarith) (neg_le_abs _)
  · next ht =>
      rw [abs_of_neg (not_le.mp ht)]
      exact le_trans (by linarith) (le_abs_self _)

theorem adversary (t : ℝ) (hU : 0 ≤ U) (he : O.exactOn U) :
    ∃ y, ∀ u, |u| ≤ I → ∃ ξ, |ξ| ≤ U ∧ O.report ξ y ∧
      |u - ξ - t| ≤ max 0 (I - O.ambiguity t U) := by
  let z := O.ambiguity t U
  rcases le_total |t| U with h|h
  · have hz : 0 ≤ z := le_min he.1 (sub_nonneg.mpr h)
    have hzt : z ≤ U - |t| := min_le_right _ _
    obtain ⟨y,hy⟩ := he.2.2 (-t)
    refine ⟨y,?_⟩
    intro u hu
    let x := trim z u
    have hx : |x| ≤ z := trim_range hz u
    have hξ : |x - t| ≤ U := (abs_sub _ _).trans (by linarith)
    refine ⟨x - t,hξ,hy _ hξ ?_,?_⟩
    · rw [sub_neg_eq_add,sub_add_cancel]
      exact hx.trans (min_le_left _ _)
    rw [show u - (x - t) - t = u - x by ring]
    exact trim_margin hz (hu.trans (by change I ≤ z + max 0 (I-z); linarith [le_max_right 0 (I-z)]))
      (by rw [sub_self,abs_zero]; exact le_max_left _ _)
  have hz : z = U - |t| := min_eq_right (by linarith [he.1])
  let x := trim U (-t)
  have hx : |x| ≤ U := trim_range hU (-t)
  obtain ⟨y,hy⟩ := he.2.2 x
  have hd : |x + t| ≤ |t| - U := by
    rw [show x + t = -(-t-x) by ring,abs_neg]
    have hd' : |-t - x| ≤ |t| - U :=
      trim_margin hU (by rw [abs_neg]; linarith) (by rw [sub_self,abs_zero]; linarith)
    exact hd'
  refine ⟨y,fun u hu => ⟨x,hx,hy _ hx (by rw [sub_self,abs_zero]; exact he.1),?_⟩⟩
  rw [sub_sub]
  exact (abs_sub u (x+t)).trans ((add_le_add hu hd).trans
    (by change I + (|t| - U) ≤ max 0 (I-z); linarith [le_max_right 0 (I-z)]))

end Diagnostic

open Diagnostic

theorem focal_sensing : FocalSensingTarget := by
  constructor
  · intro X S J k _ _ hx
    refine ⟨fun _ => CoilLine.state hx,?_,?_,tilted_exact X S J k,scanned_exact X S J k⟩
    · refine ⟨le_rfl,?_,fun q => ⟨q,?_⟩⟩
      · rintro ξ _ y (rfl : y = ξ)
        simp [full]
      intro ξ _ hξ
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hξ)).symm
    · refine ⟨X.size,?_,fun _ => ⟨(),fun _ _ _ => trivial⟩⟩
      intro ξ hξ y _
      simpa [fixed] using hξ
  intro Y O U t I hU hI he
  exact ⟨saturation O t U hI,fun _ hξ _ => separation t I he hξ,adversary t hU he⟩

end Fusion.Geometry
