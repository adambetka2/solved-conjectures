module

public import Fusion.Geometry.OpticalRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

theorem position (O : Optic) : O.station.state O.station.M (19*O.H.R/40) 0 :=
  ⟨(abs_of_nonneg O.station.nonneg).le,by
    change |19*O.H.R/40| ≤ O.H.R/2
    have := O.H.span
    rw [abs_of_pos (by positivity)]
    linarith,by simpa using O.station.tangent⟩

theorem reach (hj : j ∈ Icc O.lo O.hi) : |O.current j| ≤ O.station.I := by
  change |(21*O.H.R/80-j)/2| ≤ O.H.R/8
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  rw [abs_le]
  constructor <;> linarith only [hj.1,hj.2,O.H.span]

theorem assembled (hj : j ∈ Icc O.lo O.hi) : ∃ c, O.matched j c :=
  Hardware.bent_cell O.bend_fit O.position (reach hj)

theorem ready (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c) : (O.rig j c).ready :=
  ⟨O.bend_fit,O.platform,O.margin.1,rfl,O.bend,rfl,O.position,reach hj,hc⟩

theorem geometry (hc : O.matched j c) :
    c.R = O.H.R ∧ c.Q = O.H.R ∧ c.a = layer O.H.a₀ (1/4) ∧ c.b = O.b ∧
    c.w = O.w ∧ c.m = 1/4 ∧ c.d = (3*O.H.R/4+j)/2 ∧ c.c = (3*O.H.R/4-j)/2 := by
  obtain ⟨ha,hx,hy,_,hb,hw,hd,hc,hm⟩ := hc
  refine ⟨hx,hy,ha,hb,hw,hm,?_,?_⟩
  · rw [hd,Section.demand,current]
    simp only [station]
    ring
  rw [hc,current]
  simp only [station]
  ring

theorem base_pad (hc : O.matched j c) (hj : j ∈ Icc O.lo O.hi) :
    c.insidePad O.k (O.H.R/16) := by
  intro x hx
  have hh : O.device.distortion O.H.K = O.H.R/3750 := by
    change (1/(50*O.H.R))^2*(O.H.R+O.H.R)^3/12 = O.H.R/3750
    have := O.H.span
    field_simp
    ring
  have hs := Hardware.input_bend hc O.bend hx
  rw [hh] at hs
  obtain ⟨hr,hq,_,hb,hw,hm,hd,hc⟩ := geometry hc
  rw [hw,hb] at hx
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  have he : c.sourceY x = c.c-1/4*(x-c.d) := by rw [Cell.sourceY,hm]
  dsimp only [bentX,bentY]
  rw [hr,hq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [O.H.span,O.narrow,hj.1,hj.2,he,hd,hc,
    (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem covered (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c) (hΩ : 0 ≤ Ω) :
    (O.box Ω hΩ).contains c O.k (O.drive j).θ := by
  obtain ⟨hr,hq,ha,_⟩ := geometry hc
  refine ⟨hr,hq,ha.trans_le O.size.1,Rig.admissible (ready hj hc),?_,base_pad hc hj⟩
  change O.H.θ ≤ 1/(40*O.H.R^2)
  have := O.H.span
  rw [le_div_iff₀ (by positivity)]
  linarith only [O.size.2]

theorem model (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c) : ∃ A, O.mounted c A := by
  have ha : admissible c O.k (O.drive j).θ := Rig.admissible (ready hj hc)
  have hm := (geometry hc).2.2.2.2.2.1
  exact ⟨⟨c,O.k,by rw [hm]; norm_num,by rw [hm]; norm_num,ha.1,ha.2.1⟩,rfl,rfl⟩

theorem inverse_slope (hc : O.matched j c) : recovery (O.rig j c) = 1/O.H.R := by
  obtain ⟨hr,hq,_⟩ := geometry hc
  change max (1/(c.R*O.device.lowerSlope O.station O.H.K 8)) (1/c.Q) = 1/O.H.R
  rw [hr,hq,max_eq_right_iff]
  exact one_div_le_one_div_of_le O.H.span (le_mul_of_one_le_right O.H.span.le O.margin.2.1)

end Fusion.Geometry.Optic
