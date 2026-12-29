module

public import Fusion.Geometry.ScanRisk
public import Fusion.Geometry.FramePolicy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}
    {b b₀ N ε₀ I : ℝ} {n : ℕ}

def ceilingFactor (N D : ℝ) : ℝ := 1+2*D*(2+N)

def ceilingLevel (N D : ℝ) : ℝ := 1/(2*D*(2+N))

theorem ceiling_valid (hN : 0 ≤ N) (hD : 1 ≤ D) :
    1 ≤ ceilingFactor N D ∧ 0 < ceilingLevel N D := by
  have hd := zero_lt_one.trans_le hD
  exact ⟨le_add_of_nonneg_right (by positivity),by unfold ceilingLevel; positivity⟩

theorem error_limit (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀) :
    E.error ≤ (2+N)*E.ε := by
  have hb := hd.fast
  have hh := hn.2.2.2.2
  rw [Experiment.error,← le_sub_iff_add_le',div_le_iff₀ hb]
  linarith only [(div_le_iff₀ hb).mp hh.1,hh.2.2]

theorem error_small (hd : E.valid B) (hn : narrow B c k E N (ceilingLevel N D) b₀)
    (hN : 0 ≤ N) (hD : 1 ≤ D) : D*E.error ≤ 1/2 := by
  have hh := zero_lt_one.trans_le hD
  have hi := hn.2.2.2.2.2.1
  rw [ceilingLevel,le_div_iff₀ (by positivity)] at hi
  linarith only [mul_le_mul_of_nonneg_left (error_limit hd hn) hh.le,hi]

theorem price_pos (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀) : 0 < price c E := by
  have hb := hd.fast
  have ha := c.layer
  have he := (one_div_pos.mpr hb).trans_le hn.2.2.2.2.1
  have hρ := hd.2.2.2.2.2.1
  have hζ := hd.2.2.2.2.2.2.2
  unfold price
  positivity

theorem stopping (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀) :
    ∃ n, sufficient c E n := by
  have hp := price_pos hd hn
  have ho := hd.2.1
  obtain ⟨n,hg⟩ := exists_pow_lt_of_lt_one (show 0 < price c E/(E.Ω+1) by positivity)
    (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨n,(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ (1/2:ℝ)^n)).trans ((lt_div_iff₀ (by positivity)).mp hg).le⟩

theorem scale_eq (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀) :
    E.scale c.a = c.a*√E.β := by
  have hi := mul_le_mul_of_nonneg_left hn.2.2.1 hd.fast.le
  apply max_eq_left
  refine hi.trans_eq ?_
  have hq := sqrt_pos.mpr hd.fast
  rw [← mul_div_assoc,div_eq_iff hq.ne',mul_assoc,← sq,sq_sqrt hd.fast.le,mul_comm]

theorem ceiling_floor (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀)
    (hN : 0 ≤ N) (hD : 1 ≤ D) :
    E.floor c.a D ≤ D*(2+N)*price c E := by
  have hb := hd.fast
  have ha := c.layer
  have hρ := hd.2.2.2.2.2.1
  have hζ := hd.2.2.2.2.2.2.2
  rw [Experiment.floor,scale_eq hd hn,price,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hD)
  linarith only [mul_le_mul_of_nonneg_right (error_limit hd hn) (by positivity : 0 ≤ c.a*√E.β),
    mul_nonneg (by positivity : 0 ≤ 1+N) (add_nonneg (mul_nonneg hb.le hρ) hζ)]

theorem radius_limit (hd : E.valid B) (hn : narrow B c k E N ε₀ b₀)
    (hN : 0 ≤ N) (hD : 1 ≤ D) (he : D*E.error ≤ 1/2) (hs : sufficient c E n) :
    E.radius c.a D n ≤ min E.Ω (ceilingFactor N D*price c E) := by
  have hh := hd.2.2.2.2.1
  have hu := hd.2.2.2.2.2.2.1
  have hb := hd.fast
  have hi : 0 ≤ D*E.error := mul_nonneg (zero_le_one.trans hD)
    (by unfold Experiment.error; positivity)
  have hz := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi he n) hd.2.1).trans hs
  unfold Experiment.radius ceilingFactor
  exact min_le_min le_rfl (by linarith only [hz,ceiling_floor hd hn hN hD])

theorem achieves_cap (hd : E.valid B) (hn : narrow B T.c T.E.B.k E N ε₀ b₀)
    (hN : 0 ≤ N) (hD : 1 ≤ D) (he : D*E.error ≤ 1/2)
    (ha : attainable T E δ D) (hI : 0 ≤ I) :
    achieves T E δ D I (cap E I (ceilingFactor N D*price T.c E)) := by
  intro n hs ω q hw hq
  have hh := ((ha ω hw).2 q n hq).2.2.2 I hI
  rw [estimate_eq] at hh
  exact ⟨hh.1,hh.2.trans (max_le_max le_rfl (radius_limit hd hn hN hD he hs))⟩

theorem prefix_complete (hd : E.valid B) (hq : complete T E ω A) (δ D : ℝ) (i : ℕ) :
    recorded T E δ D ω (visit T E δ D A) i := by
  rw [recorded,play]
  refine hq _ _ abs_one ?_
  rw [abs_neg,← play,← estimate_eq]
  exact Experiment.center_range hd _ _ _ _ _ _ _

theorem prefix_action (hd : E.valid B) (hI : 0 ≤ I) (hs : sufficient T.c E n)
    (hh : achieves T E δ D I u) (hu : 0 ≤ u) : u ∈ feasible T E I := by
  let act (A : Schedule) := -trim I (estimate T E δ D (visit T E δ D A) n)
  refine ⟨hu,act,fun _ => ?_,?_⟩
  · unfold act
    rw [abs_neg]
    exact trim_range hI _
  intro A ω hw hq
  exact (hh n hs ω (visit T E δ D A) hw (fun i _ => prefix_complete hd hq δ D i)).2

end Fusion.Geometry.Imaging
