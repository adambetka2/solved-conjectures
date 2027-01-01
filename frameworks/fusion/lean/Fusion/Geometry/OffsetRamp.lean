module

public import Fusion.Geometry.CurrentSteps
public import Mathlib.Topology.UnitInterval

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Diagnostic

open Set

variable {Y : Type} {O : Diagnostic Y} {U t I J d ε : ℝ} {N : ℕ} {u q : ℕ → ℝ} {y : ℕ → Y}

theorem fine_ramp (he : O.exactOn U) (hU : 0 ≤ U) (hd : 0 < d) (hε : 0 < ε) :
    ∃ N y q, O.ramp U d N y q ∧ ∀ i, |q (i+1)-q i| ≤ ε := by
  let L := min O.error U
  let w := min d ε
  have hw : 0 < w := lt_min hd hε
  have hL : 0 ≤ L := le_min he.1 hU
  have hu : L ≤ U := min_le_right _ _
  have hs : -U+L ≤ U-L := by linarith
  let f := Icc.addNSMul hs w
  let q (i : ℕ) := (f i).val
  have hm : Monotone f := Icc.monotone_addNSMul hs hw.le
  have hg (i : ℕ) : |q (i+1)-q i| ≤ w :=
    Icc.abs_sub_addNSMul_le hs hw.le i ⟨hm (Nat.le_succ i),le_rfl⟩
  obtain ⟨m,hm'⟩ := Icc.addNSMul_eq_right hs hw
  choose r hr using he.2.2
  refine ⟨m+1,r ∘ q,q,?_,fun i => (hg i).trans (min_le_right _ _)⟩
  refine ⟨Nat.succ_pos _,Icc.addNSMul_zero hs,hm' _ (Nat.le_succ _),
    fun i _ => hm (Nat.le_succ i),?_⟩
  intro z hz
  have hx (i : ℕ) : |shift q z i| ≤ U := by
    have hh : q i ∈ Icc (-U+L) (U-L) := (f i).property
    obtain ⟨hl,hu'⟩ := abs_le.mp hz
    unfold shift
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2]
  refine ⟨⟨fun i _ => hx i,?_⟩,?_⟩
  · intro i _
    rw [shift,shift,add_sub_add_right_eq_sub]
    exact (hg i).trans (min_le_left _ _)
  · intro i _
    exact hr (q i) (shift q z i) (hx i) (by
      rw [shift,add_sub_cancel_left]
      exact hz.trans (min_le_left _ _))

end Fusion.Geometry.Diagnostic
