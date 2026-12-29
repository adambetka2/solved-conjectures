module

public import Fusion.Transport.ModeSelection
public import Fusion.Transport.WaveCone

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

def tolerance (B : FlightBox) (m₀ C u d : ℝ) :=
  min 1 (d*u/(2*slopeCost B m₀ C*(1+B.K)))

theorem tolerance_range (B : FlightBox) (hm : 0 < m₀) (hc : 0 < C) (hu : 0 < u) (hd : 0 < d) :
    0 < tolerance B m₀ C u d ∧ tolerance B m₀ C u d ≤ 1 ∧
    tolerance B m₀ C u d*(2*slopeCost B m₀ C*(1+B.K)) ≤ d*u := by
  have hh := B.layer
  have ht := slopeCost_pos B hm hc
  exact ⟨by unfold tolerance; positivity,min_le_left _ _,
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)⟩

def close (B : FlightBox) (δ q r b : ℝ) : Prop :=
  q ∈ Icc 0 δ ∧ |r| ≤ δ ∧ |b| ≤ B.K*δ

theorem close.fits (h : close B δ q r b) (hb : B.contains S k θ) (ht : δ ≤ 1) :
    (θ,q,r,b) ∈ slopeSettings B ∧ dist ((θ,q,r,b) : Setting) (θ,0,0,0) ≤ (1+B.K)*δ := by
  have hk := B.layer
  have hn := h.1.1.trans h.1.2
  have hs : δ ≤ (1+B.K)*δ := le_mul_of_one_le_left hn (by linarith)
  have he : B.K*δ ≤ (1+B.K)*δ := mul_le_mul_of_nonneg_right (by linarith) hn
  refine ⟨⟨⟨hb.2.2.2.1.2.2.1,hb.2.2.2.2.1⟩,⟨h.1.1,h.1.2.trans ht⟩,
    abs_le.mp (h.2.1.trans ht),
    abs_le.mp (h.2.2.trans (mul_le_of_le_one_right hk.le ht))⟩,?_⟩
  simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_le_iff]
  exact ⟨hn.trans hs,⟨(abs_of_nonneg h.1.1).le.trans (h.1.2.trans hs),
    h.2.1.trans hs,h.2.2.trans he⟩⟩

theorem close_actual (hb : B.contains S k θ) (hβ : 1 ≤ β) (hp : 0 < p)
    (ht : δ ≤ 1) (ha : S.a*√β*p ≤ δ*β) (hr : |r| ≤ δ) :
    close B δ (S.a^2*p^2/β) r (S.a^2*p/β) := by
  have hu := zero_lt_one.trans_le hβ
  have hs := S.layer
  obtain ⟨hl,_,hh⟩ := Wave.scales hb hβ hp ht ha
  refine ⟨⟨hl,?_⟩,hr,hh⟩
  have he := pow_le_pow_left₀ (by positivity) ha 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hu.le,mul_pow] at he
  rw [div_le_iff₀ hu]
  have hn := (abs_nonneg _).trans hr
  apply le_of_mul_le_mul_left _ hu
  linarith only [he,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hn ht) (sq_nonneg β)]


theorem tuned.positive (h : tuned B S k z (u^2) d P p) (hu : 0 < u) (hp : 0 < P) : 0 < p :=
  lt_of_lt_of_le (by positivity) h.1

theorem ModeControl.window (h : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hc : 0 < C) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d)
    (hp : 0 < P) (ht : tuned B S k z (u^2) d P p)
    (hl : close B (tolerance B m₀ C u d) q r b) :
    d/2*fold S.w P ≤ sensitivity B S k z p (θ,q,r,b) ∧
    sensitivity B S k z p (θ,q,r,b) ≤ slopeCost B m₀ C/u*fold S.w P := by
  let L := slopeCost B m₀ C
  have ha : 0 < L := slopeCost_pos B h.track.tilt hc
  have he := ht.positive hu hp
  have hm := fold_ratio h.track.aperture hp ⟨hu.le,hu'⟩ ht.1
  have hw := fold_pos S.w P
  have hx := fold_pos S.w p
  obtain ⟨_,hδ,hy⟩ := tolerance_range B h.track.tilt hc hu hd
  obtain ⟨hi,hj⟩ := hl.fits hb hδ
  have hs : L*dist ((θ,q,r,b) : Setting) (θ,0,0,0) ≤ d/2*u := by
    have hh := mul_le_mul_of_nonneg_left hj ha.le
    change tolerance B m₀ C u d*(2*L*(1+B.K)) ≤ d*u at hy
    linarith only [hh,hy]
  have hz := h.difference hi (setting_zero hb) he z
  rw [sensitivity_base] at hz
  have hg : |sensitivity B S k z p (θ,q,r,b)-coefficient B S k z p| ≤ d/2*fold S.w P :=
    hz.trans ((mul_le_mul_of_nonneg_right hs hx.le).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by positivity)))
  refine ⟨by linarith only [ht.2.2,(abs_le.mp hg).1],?_⟩
  refine ((le_abs_self _).trans (h.bound hi he z)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_left hm (slopeCost_pos B h.track.tilt hc).le]

theorem tuned.scales (ht : tuned B S k z (u^2) d P p) (hu : 0 < u) (hp : 0 < P)
    (ha : S.a*√β*P ≤ δ*β) (hw : |P*ω| ≤ δ*β) :
    S.a*√β*p ≤ δ*β ∧ |p*ω| ≤ δ*β := by
  have hs := S.layer
  refine ⟨(mul_le_mul_of_nonneg_left ht.2.1 (by positivity)).trans ha,?_⟩
  rw [abs_mul,abs_of_pos (ht.positive hu hp)]
  rw [abs_mul,abs_of_pos hp] at hw
  exact (mul_le_mul_of_nonneg_right ht.2.1 (abs_nonneg _)).trans hw

end Angular

end Fusion.Transport
