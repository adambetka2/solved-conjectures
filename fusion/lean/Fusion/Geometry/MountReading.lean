module

public import Fusion.Geometry.ReadbackRig
public import Fusion.Geometry.MountedFeed

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

theorem pitch_data (hc : O.matched j c) (hm : O.mounted c A) :
    A.W = O.W ∧ A.L = O.L ∧ A.n = 5/4 ∧ A.P = 3*O.H.R/4 := by
  obtain ⟨_,_,_,hb,hw,hc',hd,he⟩ := geometry hc
  have hh : A.W = O.W := by rw [Mount.W,hm.1,hb,hw,W]
  have hn : A.n = 5/4 := by rw [Mount.n,hm.1,hc']; norm_num
  refine ⟨hh,by rw [Mount.L,hn,hh,L]; ring,hn,?_⟩
  have h := O.H.span
  rw [Mount.P,hm.1,hd,he,show (3*O.H.R/4+j)/2+(3*O.H.R/4-j)/2 = 3*O.H.R/4 by ring,
    abs_of_pos (by positivity)]

theorem pivot_rate (hc : O.matched j c) (hm : O.mounted c A) : A.rate O.focus 0 = 0 := by
  obtain ⟨_,_,hn,hp⟩ := pitch_data hc hm
  obtain ⟨_,_,_,_,_,hq,_⟩ := geometry hc
  rw [Mount.rate,hn,hp,hm.1,hm.2,hq,focus,mul_zero,add_zero,mul_zero,add_zero,
    show 2*O.k*(3*O.H.R/4) = 3*O.k*O.H.R/2 by ring]
  have := O.bend.1
  field_simp
  ring

theorem pivot_radius (hc : O.matched j c) (hm : O.mounted c A) :
    |A.secant-O.focus| ≤ 3*O.W/5 := by
  obtain ⟨hw,hl,_,_⟩ := pitch_data hc hm
  obtain ⟨_,_,_,_,_,hq,_⟩ := geometry hc
  have he := A.curve O.focus 0 A.W
  have hg := A.curve O.focus 0 (-A.W)
  rw [pivot_rate hc hm,hm.1,hq] at he hg
  rw [← mul_le_mul_iff_right₀ A.span_pos,← abs_of_pos A.span_pos,← abs_mul,← Mount.chord,
    abs_of_pos A.span_pos,abs_le,hl,L,← hw]
  constructor <;> linarith only [he.1,he.2,hg.1,hg.2]

theorem pivot_interval (hc : O.matched j c) (hm : O.mounted c A) :
    A.secant ∈ Icc (7*O.H.R/16) (15*O.H.R/32) := by
  have hh := abs_le.mp (pivot_radius hc hm)
  have hw : O.W ≤ O.H.R/128 := O.narrow
  constructor <;> linarith only [O.focus_span.1,O.focus_span.2,hh.1,hh.2,hw,O.H.span]

theorem correspondence {c' : Cell} {u : ℝ} (hc : O.matched j c) (hm : O.mounted c A)
    (hv : O.matched u c') (x : ℝ) :
    sampleLabel c' O.k (c'.d+x) = A.mark u x := by
  obtain ⟨_,_,_,_,_,_,hd,he⟩ := geometry hc
  have hi : O.matched j A.c := hm.1.symm ▸ hc
  have hp : 0 ≤ (1:ℝ)*(A.c.d+A.c.c) := by
    rw [hm.1,hd,he]; linarith only [O.H.span]
  have hh := (A.physical_match _ _ _ _ _ _ _ _ hi hv abs_one hp).2.2 x
  rw [hm.1,hm.2,hd,he,one_mul,one_mul,current,current,
    show (3*O.H.R/4+j)/2-(3*O.H.R/4-j)/2-2*((21*O.H.R/80-u)/2-(21*O.H.R/80-j)/2) = u
      by ring] at hh
  exact hh

theorem charts (hc : O.matched j c) (hm : O.mounted c A) (hu : u ∈ Icc O.lo O.hi)
    (t h : ℝ) :
    (∀ c', O.matched u c' → feed c' O.k t h) ↔ ∀ x ∈ A.raw, |A.mark u x-t| ≤ h := by
  obtain ⟨hw,_⟩ := pitch_data hc hm
  constructor
  · intro hg x hx
    obtain ⟨c',hv⟩ := assembled hu
    obtain ⟨_,_,_,hb,ht,_⟩ := geometry hv
    rw [← correspondence hc hm hv]
    apply hg c' hv
    rw [add_sub_cancel_left,ht,hb,← W,← hw]
    exact abs_le.mpr hx
  intro hg c' hv x hx
  obtain ⟨_,_,_,hb,ht,_⟩ := geometry hv
  rw [ht,hb,← W,← hw] at hx
  have he := correspondence hc hm hv (x-c'.d)
  rw [add_sub_cancel] at he
  rw [he]
  exact hg _ (abs_le.mp hx)

theorem covered_range (hj : J ∈ O.commands r) : Mount.settings J r ⊆ Icc O.lo O.hi :=
  Icc_subset_Icc (by linarith only [hj.1]) (by linarith only [hj.2])

theorem calibrated_widths (hc : O.matched j c) (hm : O.mounted c A)
    (hr : 0 ≤ r) (hj : J ∈ O.commands r) (h : ℝ) :
    (O.recentered r J h ↔ A.readWidth r J ≤ 2*h) ∧
    (O.constantCenter r J h ↔ A.fixedWidth r J ≤ 2*h) := by
  rw [← A.reading hr,← A.shared hr]
  constructor
  · unfold recentered Mount.readCover
    exact forall_congr' fun u => forall_congr' fun hu =>
      exists_congr fun t => charts hc hm (covered_range hj hu) t h
  unfold constantCenter Mount.fixedCover
  exact exists_congr fun t => forall_congr' fun u => forall_congr' fun hu =>
    charts hc hm (covered_range hj hu) t h

end Fusion.Geometry.Optic
