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

theorem extreme_sign (hu : 0 ≤ u) (x : ℝ) :
    ∃ z, |z| = u ∧ |z+x| = u+|x| := by
  rcases le_total 0 x with h|h
  · exact ⟨u,abs_of_nonneg hu,by rw [abs_of_nonneg (add_nonneg hu h),abs_of_nonneg h]⟩
  exact ⟨-u,by rw [abs_neg,abs_of_nonneg hu],by
    rw [abs_of_nonpos (add_nonpos (neg_nonpos.mpr hu) h),abs_of_nonpos h]
    ring⟩

variable (a : Station W T D β C h)

include a

theorem Station.nonneg : 0 ≤ D.range T :=
  add_nonneg (mul_nonneg a.response_pos.le a.allowed.1) a.allowed.2.2.1

theorem Station.radius (hu : 0 ≤ u) (hr : u ≤ D.range T) (j : ℝ) :
    ∃ s, D.allowed s ∧ |signal T s| = u ∧ u ≤ |signal T s+response T*j| := by
  obtain ⟨z,hz,he⟩ := extreme_sign hu (response T*j)
  obtain ⟨s,hs,h⟩ := signal_range a.grades a.cover a.allowed a.response_pos (hz.le.trans hr)
  exact ⟨s,hs,by rw [h,hz],by rw [h,he]; exact le_add_of_nonneg_right (abs_nonneg _)⟩

theorem Station.blind_conflict (hj : |j| ≤ D.I) :
    ∃ s, D.allowed s ∧ D.lower T β (3*C) s j (D.range T) := by
  obtain ⟨s,hs,_,he⟩ := a.radius a.nonneg le_rfl j
  exact ⟨s,hs,a.conflict hs hj ((sub_le_self _ a.charge_pos.le).trans he)⟩

theorem Station.voltage_conflict (hj : |j| ≤ D.I) :
    ∃ s, D.allowed s ∧ s.ω = D.Ω ∧ D.lower T β (3*C) s j (D.voltage T) := by
  obtain ⟨z,hz,he⟩ := extreme_sign a.allowed.2.2.1 (response T*(D.Ω+j))
  obtain ⟨s,hs,hw,hg⟩ := state_at a.grades a.cover (abs_of_nonneg a.allowed.1).le hz.le
  refine ⟨s,hs,hw,a.conflict hs hj ?_⟩
  rw [hg,show response T*D.Ω+z+response T*j = z+response T*(D.Ω+j) by ring,he]
  refine (sub_le_self _ a.charge_pos.le).trans (add_le_add le_rfl ?_)
  refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hj).1]) a.response_pos.le

theorem Station.saturation (hs : signal T s = D.range T) (hj : |j| ≤ D.I) :
    D.informed T ≤ |signal T s+response T*j| := by
  rw [hs]
  refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hj).1 a.response_pos.le]

theorem Station.informed_conflict :
    ∃ s, D.allowed s ∧ ∀ j, |j| ≤ D.I → D.lower T β (3*C) s j (D.informed T) := by
  obtain ⟨s,hs,_,hx⟩ := state_outer a.grades a.cover a.allowed
  exact ⟨s,hs,fun _ hj => a.conflict hs hj
    ((sub_le_self _ a.charge_pos.le).trans (a.saturation hx hj))⟩

def shared (T : Rig) (β : ℝ) : Tests :=
  fun j => Set.projIcc (0:ℝ) 1 zero_le_one (center T β j)

theorem Station.shared_pilot (hs : D.allowed s) (hx : |signal T s|+C/β ≤ η) :
    D.pilot T β η s (shared T β) := by
  intro j hj
  obtain ⟨F,hF⟩ := a.steady s j
  have he := a.reading_price hs hj hF
  have hr := a.reading_range hs hF
  have hu := Set.abs_projIcc_sub_projIcc (c := center T β j) (d := reading T β s F)
    (show (0:ℝ) ≤ 1 from zero_le_one)
  rw [Set.projIcc_of_mem zero_le_one hr] at hu
  refine ⟨(Set.projIcc (0:ℝ) 1 zero_le_one _).property,F,hF,hu.trans ?_⟩
  have hb := a.drive
  rw [abs_sub_comm,le_div_iff₀' hb,←abs_of_pos hb,←abs_mul]
  simp only [abs_of_pos hb]
  rw [Strip.center,mul_sub,mul_add,mul_div_cancel₀ _ hb.ne']
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp he).1,neg_le_abs (signal T s),hx],
    by linarith only [(abs_le.mp he).2,le_abs_self (signal T s),hx]⟩

theorem Station.pilot_conflict (hη : 0 ≤ η) :
    ∃ y, ∀ j, |j| ≤ D.I → ∃ s, D.allowed s ∧ D.pilot T β η s y ∧
      D.lower T β (3*C) s j (D.cost T η) := by
  have ha := a.charge_pos
  rcases le_total (D.cost T η-C/β) (D.informed T) with hl|hl
  · obtain ⟨s,hs,_,hx⟩ := state_outer a.grades a.cover a.allowed
    obtain ⟨y,hy⟩ := a.pilot_exists hs hη
    exact ⟨y,fun _ hj => ⟨s,hs,hy,a.conflict hs hj (hl.trans (a.saturation hx hj))⟩⟩
  have hm : D.cost T η = min (D.range T) η := max_eq_right (by
    rcases le_total (D.informed T) (min (D.range T) η) with h|h
    · exact h
    rw [Limits.cost,max_eq_left h] at hl
    linarith only [ha,hl])
  have hr : D.cost T η ≤ D.range T := hm.le.trans (min_le_left _ _)
  have he : D.cost T η ≤ η := hm.le.trans (min_le_right _ _)
  have hp := (show 0 ≤ D.informed T from le_max_left _ _).trans hl
  refine ⟨shared T β,?_⟩
  intro j hj
  obtain ⟨s,hs,hh,h⟩ := a.radius hp ((sub_le_self _ ha.le).trans hr) j
  exact ⟨s,hs,a.shared_pilot hs (by rw [hh,sub_add_cancel]; exact he),a.conflict hs hj h⟩

theorem Station.conflicts (hη : 0 ≤ η) : D.conflicts T β (3*C) η :=
  ⟨fun _ => a.blind_conflict,⟨D.Ω,fun _ => a.voltage_conflict⟩,a.informed_conflict,
    a.pilot_conflict hη⟩

end Fusion.Geometry.Pilot
