module

public import Fusion.Geometry.PlateEstimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}

structure centered (O : Optic) (j : ℝ) (c : Cell) : Prop where
  matchCell : O.matched j c
  wet : O.b ≤ O.w
  small : |j-O.focus| ≤ O.w/16

theorem narrow_grade (O : Optic) : O.w ≤ O.H.R/128 := by
  linarith only [O.narrow,O.arm]

theorem pose_budget (h : 1024*O.H.R*r ≤ O.w^2) : r ≤ O.w/16 := by
  apply (mul_le_mul_iff_right₀ O.H.span).mp
  linarith only [h,mul_le_mul_of_nonneg_right O.narrow_grade O.smear,
    mul_nonneg O.H.span.le O.smear]

theorem near_range (h : |j-O.focus| ≤ O.w/16) : j ∈ Icc O.lo O.hi := by
  rw [lo,hi]
  constructor <;> linarith only [O.focus_span.1,O.focus_span.2,O.narrow_grade,O.H.span,
    (abs_le.mp h).1,(abs_le.mp h).2]

theorem band_width (h : 1024*O.H.R*r ≤ O.w^2) (hj : j ∈ O.band r) :
    |j-O.focus| ≤ O.w/16 :=
  le_trans (abs_le.mpr ⟨by linarith only [hj.1],by linarith only [hj.2]⟩ :
    |j-O.focus| ≤ r) (pose_budget h)

theorem centered.mem (p : O.centered j c) : j ∈ Icc O.lo O.hi := near_range p.small

theorem centered.width (p : O.centered j c) : 0 < O.w := O.arm.trans_le p.wet

theorem centered.jitter (p : O.centered j c) : c.w = O.w := (geometry p.matchCell).2.2.2.2.1

theorem centered.angle (p : O.centered j c) : c.m = 1/4 := (geometry p.matchCell).2.2.2.2.2.1

theorem centered.tilt (p : O.centered j c) : 0 < c.m := by rw [p.angle]; norm_num

theorem centered.shallow (p : O.centered j c) : c.m ≤ 1 := by rw [p.angle]; norm_num

theorem centered.launch (p : O.centered j c) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Strip.launch (O.box Ω hΩ) (1/4) c O.k (O.drive j).θ := by
  refine ⟨covered p.mem p.matchCell hΩ,p.angle.ge,p.shallow,?_⟩
  rw [p.jitter,(geometry p.matchCell).2.2.2.1]
  exact p.wet

theorem same_cell {c' : Cell} (hc : O.matched j c) (hc' : O.matched j c') : c' = c := by
  obtain ⟨ha,hx,hy,hp,hb,hw,hd,hc,hm⟩ := hc
  obtain ⟨ha',hx',hy',hp',hb',hw',hd',hc',hm'⟩ := hc'
  cases c
  cases c'
  congr 1 <;> simp only at * <;> grind

theorem inlet_match (hc : O.matched j c) (x : ℝ) :
    sampleLabel c O.k (c.d+x) = O.inlet j x := by
  obtain ⟨_,_,_,_,_,hm,hd,he⟩ := geometry hc
  rw [sample_product,Cell.sourceY,hm,hd,he,inlet]
  ring_nf

theorem inlet_raw (hc : O.matched j c) (x : ℝ) :
    sampleLabel c O.k x = O.inlet j (x-c.d) := by
  simpa only [add_sub_cancel] using inlet_match hc (x-c.d)

theorem crest_at (O : Optic) (j : ℝ) :
    IsGreatest (O.inlet j '' Icc (-O.W) O.W) (O.crest j) := by
  obtain ⟨c,hc⟩ := assembled O.focus_mem
  obtain ⟨A,hm⟩ := model O.focus_mem hc
  obtain ⟨hw,_,hn,hp⟩ := pitch_data hc hm
  obtain ⟨_,_,_,_,_,hq,_⟩ := geometry hc
  have he : O.inlet j = A.mark j := by
    funext x
    rw [inlet,Mount.mark,Mount.arc,hn,hp,hm.2,hm.1,hq]
    ring_nf
  unfold crest
  rw [he,← hw]
  exact A.at_top j

end Fusion.Geometry.Optic
