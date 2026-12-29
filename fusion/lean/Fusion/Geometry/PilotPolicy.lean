module

public import Fusion.Geometry.ProductionCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

theorem trim_command (hd : 0 < b) (hi : 0 ≤ u) (hx : |x| ≤ b*u+z)
    (hy : |x-y| ≤ z) : |x+b*(-Geometry.trim u (y/b))| ≤ z := by
  have hh : |x/b| ≤ u+z/b := by
    rw [abs_div,abs_of_pos hd]
    exact (div_le_div_of_nonneg_right hx hd.le).trans_eq (by field_simp)
  have he : |x/b-y/b| ≤ z/b := by
    rw [←sub_div,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right hy hd.le
  have hf := (le_div_iff₀' hd).mp (trim_margin hi hh he)
  rw [←abs_of_pos hd,←abs_mul] at hf
  simp only [abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne'] at hf
  simpa only [mul_neg,sub_eq_add_neg] using hf

variable (a : Station W T D β C h)

include a

theorem Station.known_rule (hs : D.allowed s) :
    D.upper T β (3*C) s (D.known T s) (D.informed T) := by
  have hd := a.response_pos
  have hc := signal_bound a.cover.1 hd hs
  have hu : D.range T-response T*D.I ≤ D.informed T := le_max_right _ _
  have hx : |signal T s| ≤ response T*D.I+D.informed T := by linarith only [hu,hc]
  have hy : |signal T s-signal T s| ≤ D.informed T := by
    rw [sub_self,abs_zero]
    exact le_max_left _ _
  apply a.guarantee hs
  · rw [Limits.known,abs_neg]
    exact trim_range a.allowed.2.1 _
  exact (trim_command hd a.allowed.2.1 hx hy).trans (le_add_of_nonneg_right a.charge_pos.le)

theorem Station.voltage_rule (hs : D.allowed s) :
    D.upper T β (3*C) s (-Geometry.trim D.I s.ω) (D.voltage T) := by
  have hd := a.response_pos
  let v := max 0 (response T*(D.Ω-D.I))
  have hu : response T*(D.Ω-D.I) ≤ v := le_max_right _ _
  have hr : |response T*s.ω| ≤ response T*D.I+v := by
    rw [abs_mul,abs_of_pos hd]
    linarith only [hu,mul_le_mul_of_nonneg_left hs.1 hd.le]
  have hx := trim_command (y := response T*s.ω) hd a.allowed.2.1 hr
    (by rw [sub_self,abs_zero]; exact le_max_left _ _)
  rw [mul_div_cancel_left₀ _ hd.ne'] at hx
  refine a.guarantee hs (by rw [abs_neg]; exact trim_range a.allowed.2.1 _) ?_
  rw [show signal T s+response T*(-Geometry.trim D.I s.ω) =
    share T s.φ+(response T*s.ω+response T*(-Geometry.trim D.I s.ω)) by unfold signal; ring]
  exact ((abs_add_le _ _).trans (add_le_add (share_bound a.cover.1 hs.2) hx)).trans
    (le_add_of_nonneg_right a.charge_pos.le)

theorem Station.blind_rule (hs : D.allowed s) :
    D.upper T β (3*C) s 0 (D.range T) := by
  refine a.guarantee hs (by rw [abs_zero]; exact a.allowed.2.1) ?_
  rw [mul_zero,add_zero]
  exact (signal_bound a.cover.1 a.response_pos hs).trans (le_add_of_nonneg_right a.charge_pos.le)

theorem Station.pilot_rule (hs : D.allowed s) {y : Tests} (hy : D.pilot T β η s y) :
    D.upper T β (3*C) s (D.command T β η y) (D.cost T η) := by
  have hd := a.response_pos
  have hc := signal_bound a.cover.1 hd hs
  have hu : D.range T-response T*D.I ≤ D.informed T := le_max_right _ _
  have hv : D.informed T ≤ D.cost T η := le_max_left _ _
  have hm : min (D.range T) η ≤ D.cost T η := le_max_right _ _
  unfold Limits.command
  split_ifs with h
  · rw [min_eq_left h] at hm
    refine a.guarantee hs (by rw [abs_zero]; exact a.allowed.2.1) ?_
    rw [mul_zero,add_zero]
    exact (hc.trans hm).trans (le_add_of_nonneg_right a.charge_pos.le)
  rw [min_eq_right (not_le.mp h).le] at hm
  have hz : |(0:ℝ)| ≤ D.I := by rw [abs_zero]; exact a.allowed.2.1
  obtain ⟨_,F,hf,hq⟩ := hy 0 hz
  have hb := a.reading_price hs hz hf
  rw [mul_zero,add_zero,abs_sub_comm] at hb
  have he : |β*(reading T β s F-base T β)-β*(y 0-base T β)| ≤ η := by
    rw [←mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos a.drive,abs_sub_comm]
    exact (le_div_iff₀' a.drive).mp hq
  have hy' := (abs_sub_le _ _ _).trans (add_le_add hb he)
  have hx : |signal T s| ≤ response T*D.I+(D.cost T η+C/β) :=
    by linarith only [hu,hv,hc,a.charge_pos]
  exact a.guarantee hs (by rw [abs_neg]; exact trim_range a.allowed.2.1 _)
    (trim_command hd a.allowed.2.1 hx (hy'.trans (by linarith only [hm])))

theorem Station.policies : D.policies T β (3*C) η :=
  fun _ hs => ⟨a.blind_rule hs,a.voltage_rule hs,a.known_rule hs,fun _ hy => a.pilot_rule hs hy⟩

end Fusion.Geometry.Pilot
