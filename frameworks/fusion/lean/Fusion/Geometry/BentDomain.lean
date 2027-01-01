module

public import Fusion.Geometry.BentMatch
public import Fusion.Geometry.BentSlices
public import Fusion.Transport.CurvedPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {K k A Z u ρ h l x : ℝ} {S : Section} {D : Hardware} {c : Cell}

theorem narrow_fit (hb : D.bendFits S K) {a : ℝ} (ha : 0 < a) :
    (D.narrow a ha).bendFits S K := hb

theorem bend_sizing (hc : D.bendMatch S A Z u c) :
    c.R = D.P.R ∧ c.Q = D.C.Q ∧ c.m = S.M ∧ c.w = D.P.w ∧ c.b = D.P.b ∧ c.p = D.P.p :=
  ⟨hc.2.1,hc.2.2.1,hc.2.2.2.2.2.2.2.2,hc.2.2.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.1⟩

theorem bend_ceiling (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K) :
    k * (D.P.R + D.C.Q) ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_right hk.2 (add_nonneg D.P.span.le D.depth.le)).trans hb.2.2.1

theorem input_bend (hc : D.bendMatch S A Z u c) (hk : k ∈ Ioc 0 K)
    (hx : |x - c.d| ≤ c.w + c.b) :
    |bend k x (c.sourceY x)| ≤ D.distortion K := by
  apply bend_bound hk
  rw [← hc.2.1, ← hc.2.2.1]
  exact Source.chart_range hx

theorem admissible_bend (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (hs : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c) :
    Island.admissible c k (D.coefficient S) := by
  refine ⟨hk.1,by rw [hc.2.1,hc.2.2.1]; exact bend_ceiling hb hk,(D.coefficient_pos S).le,?_⟩
  intro t ht
  obtain ⟨hx,hy,_⟩ := input_bound hc hs hu ht
  have he := input_bend hc hk ht
  rw [hc.2.1,hc.2.2.1]
  exact ⟨(abs_add_le _ _).trans ((add_le_add hx he).trans hb.2.2.2.1),
    (abs_add_le _ _).trans ((add_le_add hy he).trans hb.2.2.2.2)⟩

theorem raw_input (hc : D.bendMatch S A Z u c) (k ξ : ℝ) :
    let B := Magnet.mk k S.M A Z u
    B.X₀ ξ S.L = c.d + ξ ∧ B.Y₀ ξ S.L = c.sourceY (c.d + ξ) := by
  obtain ⟨_,_,_,_,_,_,hd,he,hm⟩ := hc
  simp only [Magnet.X₀, Magnet.Y₀, coordinate, stable, Cell.sourceY, hm,he,hd,Section.demand]
  constructor <;> ring

theorem curve_exists (B : Limits) (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (hs : S.state S.M A Z) (hu : |u| ≤ S.I) :
    ∃ c F d, D.curveTrial S B k A Z u c F d := by
  obtain ⟨c,hc⟩ := bent_cell hb hs hu
  obtain ⟨F,hf⟩ := Island.curved_exists (admissible_bend hb hk hs hu hc)
  obtain ⟨d,hd,_⟩ := B.worst_left (load_nonneg F.plus) (load_nonneg F.minus)
    F.escape_nonneg (F.curved_total hf)
  exact ⟨c,F,d,hc,hf,hd⟩

theorem bent_charges (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (hs : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c)
    (hw : D.bendBand S ρ h l) : c.curvedLabels k ρ + c.curvedCorners k ρ ≤ 4 * h := by
  obtain ⟨hr,hq,hm,hv,hb',hp⟩ := bend_sizing hc
  have ha := admissible_bend hb hk hs hu hc
  have hw' : labelWidth c h l := by
    rw [labelWidth,hv,hb',hp]
    exact hw.2.2.2.1
  have h₁ := Source.label_cover (hm ▸ hb.1) (hm ▸ S.small) hk.1 ha.2.1 hw.1.1 hw.2.1 hw.2.2.1 hw'
    (by rw [hm]; exact hw.2.2.2.2.1)
  have h₂ := Source.corner_cover (hm ▸ hb.1) (hm ▸ S.small) hk.1 ha.2.1 ha.2.2.2 hw.1.1 hw.2.1
    hw.2.2.1 hw' (by rw [hq]; exact hw.2.2.2.2.2)
  linarith only [h₁,h₂]

theorem bend_tracks (hb : D.bendFits S K) (hw : D.bendBand S ρ h l) :
    D.curveTracks S K (D.bendError S ρ h) := by
  intro k hk A Z u hs hu c hc F hf σ hσ
  have ha := admissible_bend hb hk hs hu hc
  refine (F.curve_estimate ha le_rfl hf hw.1.1 hσ).trans ?_
  rw [hc.1,hc.2.1,hc.2.2.1]
  exact add_le_add (bent_charges hb hk hs hu hc hw) le_rfl

end Fusion.Geometry.Hardware
