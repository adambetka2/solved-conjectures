module

public import Fusion.Geometry.GradeTaper

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

theorem signal_bound (ht : T.ready) (hd : 0 < response T) (hs : D.allowed s) :
    |signal T s| ≤ D.range T := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (share_bound ht hs.2))
  rw [abs_mul,abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left hs.1 hd.le

theorem state_at (ha : available W D.L) (ht : W.covers T) {ω q : ℝ} (hw : |ω| ≤ D.Ω)
    (hq : |q| ≤ D.c) : ∃ s, D.allowed s ∧ s.ω = ω ∧ signal T s = response T*ω+q := by
  obtain ⟨φ,hφ,he⟩ := ha D.c q hq
  exact ⟨⟨ω,φ⟩,⟨hw,hφ⟩,rfl,congrArg (fun x => response T*ω+x) (he T ht)⟩

theorem signal_range (ha : available W D.L) (ht : W.covers T) (hv : D.valid)
    (hd : 0 < response T) (hx : |x| ≤ D.range T) :
    ∃ s, D.allowed s ∧ signal T s = x := by
  let d := response T
  let t := Geometry.trim (d*D.Ω) x
  have hh := mul_nonneg hd.le hv.1
  have hu : |t| ≤ d*D.Ω := trim_range hh x
  have hl : |t/d| ≤ D.Ω := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_iff₀' hd).mpr hu
  have hc : |x-t| ≤ D.c := trim_margin hh hx (by
    rw [sub_self,abs_zero]
    exact hv.2.2.1)
  obtain ⟨s,hs,_,he⟩ := state_at ha ht hl hc
  refine ⟨s,hs,he.trans ?_⟩
  change d*(t/d)+(x-t) = x
  rw [mul_div_cancel₀ _ hd.ne']
  ring

theorem state_outer (ha : available W D.L) (ht : W.covers T) (hv : D.valid) :
    ∃ s, D.allowed s ∧ s.ω = D.Ω ∧ signal T s = D.range T :=
  state_at ha ht (abs_of_nonneg hv.1).le (abs_of_nonneg hv.2.2.1).le

theorem offset_bounds (hs : D.allowed s)
    (hj : |j| ≤ D.I) : |s.ω+j| ≤ D.Ω+D.I :=
  (abs_add_le _ _).trans (add_le_add hs.1 hj)

end Fusion.Geometry.Pilot
