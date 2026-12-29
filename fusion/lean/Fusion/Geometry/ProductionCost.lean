module

public import Fusion.Geometry.PilotMeter

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

variable (a : Station W T D β C h)

include a

theorem Station.charge_pos : 0 < C/β := div_pos a.positive a.drive

theorem Station.wall_charge (hs : D.allowed s) (hj : |j| ≤ D.I)
    (hp : D.deploy T β s j p) :
    0 ≤ β*(1-load p.F.plus) ∧ β*(1-load p.F.plus) ≤ C/β := by
  have hc := (a.account _ _ (offset_bounds hs hj) hp.1).1
  have hb := a.drive
  exact ⟨mul_nonneg hb.le (sub_nonneg.mpr (captured (p.F.moving_total hp.1))),
    (mul_le_mul_of_nonneg_left hc hb.le).trans_eq (by field_simp)⟩

theorem Station.protected (hs : D.allowed s) (hj : |j| ≤ D.I)
    (hp : D.deploy T β s j p) : D.protectedAt T β h (2*C) s j p := by
  have ha := a.honest hs hp
  have ht := finite_budget a.cover.1 a.drive.le hp.1 ha
  obtain ⟨_,hl,hh,_⟩ := a.account _ _ (offset_bounds hs hj) hp.1
  have hq := a.production_charge hs hp
  have hu := a.reading_price hs hj hp.1
  have hr : |β*(right p.μ p.r - reading T β s p.F)| ≤ D.u := by
    rw [abs_mul,abs_of_pos a.drive]
    exact (le_div_iff₀' a.drive).mp hq
  have h₁ : |β*(right p.μ p.r-base T β)-(signal T s+response T*j)| ≤ D.u+C/β := by
    rw [show β*(right p.μ p.r-base T β)-(signal T s+response T*j) =
      β*(right p.μ p.r - reading T β s p.F)+
      (β*(reading T β s p.F-base T β)-(signal T s+response T*j)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hr hu)
  have he := ht.2.2.1
  have hw := a.wall_charge hs hj hp
  refine ⟨ht,hl,hh _ _ ha,?_,?_⟩
  · exact h₁.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (by linarith only [a.positive] : C ≤ 2*C) a.drive.le))
  rw [mul_div_assoc]
  have hm := congrArg (fun x => β*x) he
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).2,hw.2,hm],
    by linarith only [(abs_le.mp h₁).1,hw.1,hm,a.charge_pos]⟩

theorem Station.uniform (hη : 0 ≤ η) : D.uniform T β h (3*C) η := by
  have hh : 2*C/β ≤ 3*C/β := div_le_div_of_nonneg_right
    (by linarith only [a.positive]) a.drive.le
  refine ⟨a.response_pos,fun _ => signal_range a.grades a.cover a.allowed a.response_pos,?_⟩
  intro s hs
  refine ⟨a.grade hs,(a.grade hs).plate a.cover.1,a.pilot_exists hs hη,?_⟩
  intro j hj
  refine ⟨a.exact_trial hs j,?_,?_⟩
  · intro p hp
    obtain ⟨ht,hl,hg,hr,he⟩ := a.protected hs hj hp
    exact ⟨ht,hl,hg,hr.trans (add_le_add le_rfl hh),he.trans (add_le_add le_rfl hh)⟩
  intro F hf
  exact (a.reading_price hs hj hf).trans (div_le_div_of_nonneg_right
    (by linarith only [a.positive]) a.drive.le)

theorem Station.guarantee (hs : D.allowed s) (hj : |j| ≤ D.I)
    (hx : |signal T s+response T*j| ≤ x+C/β) : D.upper T β (3*C) s j x := by
  refine ⟨hj,?_⟩
  intro p hp
  obtain ⟨_,_,_,hr,hl⟩ := a.protected hs hj hp
  rw [excess,mul_max_of_nonneg _ _ a.drive.le,max_le_iff,mul_div_assoc]
  rw [mul_div_assoc] at hr hl
  exact ⟨by linarith only [(abs_le.mp hr).2,(abs_le.mp hx).2],
    by linarith only [(abs_le.mp hl).2,(abs_le.mp hx).1]⟩

theorem Station.adverse (hs : D.allowed s) (hj : |j| ≤ D.I) (hx : |x| ≤ D.u) :
    ∃ p, D.deploy T β s j p ∧ exact T p ∧
      |β*(right p.μ p.r - base T β)-(signal T s+response T*j+x)| ≤ C/β := by
  obtain ⟨ψ,hψ,hq⟩ := a.grades _ _ hx
  obtain ⟨p,hp,he,hg⟩ := a.offset_record hs j hψ
  have hh := (a.account _ _ (offset_bounds hs hj) hp.1).2.2.2 _ _ le_rfl (added hs.2 hψ)
  refine ⟨p,hp,he,?_⟩
  rw [hg,show signal T s+response T*j+x = response T*(s.ω+j)+share T (s.φ+ψ) by
    rw [share_add T hs.2.1.continuous hψ.1.continuous,hq T a.cover,signal]
    ring]
  exact hh

theorem Station.conflict (hs : D.allowed s) (hj : |j| ≤ D.I)
    (hx : x-C/β ≤ |signal T s+response T*j|) : D.lower T β (3*C) s j x := by
  have hu := a.allowed.2.2.2
  rcases le_total 0 (signal T s+response T*j) with hv|hv
  · obtain ⟨p,hp,he,hr⟩ := a.adverse hs hj (abs_of_nonneg hu).le
    refine ⟨p,hp,he,?_⟩
    rw [abs_of_nonneg hv] at hx
    rw [excess,mul_max_of_nonneg _ _ a.drive.le,mul_div_assoc]
    exact le_max_of_le_left (by linarith only [(abs_le.mp hr).1,hx,a.charge_pos])
  obtain ⟨p,hp,he,hr⟩ := a.adverse hs hj (x := -D.u) (by rw [abs_neg,abs_of_nonneg hu])
  refine ⟨p,hp,he,?_⟩
  have hg := (a.protected hs hj hp).1.2.2.1
  have hm := congrArg (fun z => β*z) hg
  rw [abs_of_nonpos hv] at hx
  rw [excess,mul_max_of_nonneg _ _ a.drive.le,mul_div_assoc]
  exact le_max_of_le_right (by linarith only [(abs_le.mp hr).2,hx,(a.wall_charge hs hj hp).2,hm])

end Fusion.Geometry.Pilot
