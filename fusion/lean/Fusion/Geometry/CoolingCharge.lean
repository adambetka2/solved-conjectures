module

public import Fusion.Geometry.CoolingScales

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {g : ℝ → ℝ}
    {m₀ β ω ε t t₀ t₁ r u x z s h d C L U : ℝ}

def allowance (B : FlightBox) := biasFactor B+magnify B/(B.R*B.Q)

def fee (B : FlightBox) (K : ℝ) := K*(magnify B)^2/(B.R*B.Q)

def charge (B : FlightBox) (m₀ : ℝ) :=
  max (allowance B) (max (fee B (peakFactor m₀)) (max (fee B (64*(1/m₀))) (fee B 129)))

theorem charge_pos (B : FlightBox) (m₀ : ℝ) : 0 < charge B m₀ := by
  have hh := B.span
  have hi := B.depth
  have hc := zero_lt_one.trans_le (enlarge B)
  have he := biasFactor_pos B
  exact lt_of_lt_of_le (by unfold allowance; positivity : 0 < allowance B) (le_max_left _ _)

theorem heating.correction (a : heating B m₀ T β ω ε F μ g) (hu : allowance B ≤ U) :
    magnify B*(|ω|/β)/(T.c.R*T.c.Q)+thermalError T.c F T.E.B.k β ω ε (biasFactor B) ≤
      thermalError T.c F T.E.B.k β ω ε U := by
  have hb := zero_lt_one.trans_le a.fast
  have hh := B.span
  have hi := B.depth
  have hc := zero_lt_one.trans_le (enlarge B)
  let N := |ω|+T.E.B.k^2*T.c.a^2
  have hv : |ω| ≤ N := le_add_of_nonneg_right (by positivity)
  have hw : 0 ≤ N := (abs_nonneg _).trans hv
  have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hw) hb.le
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (div_pos hc (mul_pos hh hi)).le) hb.le
  rw [a.inlet.area,show magnify B*(|ω|/β)/(B.R*B.Q) = magnify B/(B.R*B.Q)*|ω|/β by ring]
  unfold thermalError
  unfold allowance at h₁
  rw [add_mul,add_div] at h₁
  unfold N at h₁ h₂
  linarith only [h₁,h₂]

theorem heating.error_le (a : heating B m₀ T β ω ε F μ g) :
    thermalError T.c F T.E.B.k β ω ε (biasFactor B) ≤
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  have hp := area_pos T.c
  have hb := zero_lt_one.trans_le a.fast
  have hc := zero_lt_one.trans_le (enlarge B)
  exact (le_add_of_nonneg_left (by positivity)).trans (a.correction (le_max_left _ _))

theorem heating.cap {K : ℝ} (a : heating B m₀ T β ω ε F μ g) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) (hk : fee B K ≤ charge B m₀) (hx : 0 ≤ x)
    (hy : let δ := magnify B*(T.c.a/√β)
          δ*envelope T.c T.E.B.k (cut T.c t) δ ≤ K*(magnify B)^2*x) :
    ambient T.c T.E.B.k t-temperature μ g t ≤
      charge B m₀*x+thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  let d := resolution B T.c β ω
  let H := envelope T.c T.E.B.k (cut T.c t) d
  let E := thermalError T.c F T.E.B.k β ω ε (biasFactor B)
  have hu : ambient T.c T.E.B.k t-temperature μ g t ≤ d*H/(T.c.R*T.c.Q)+E :=
    (a.sandwich hc ht).2
  refine hu.trans ?_
  have hp := area_pos T.c
  rcases le_total (|ω|/β) (T.c.a/√β) with h|h
  · have he : d*H ≤ K*(magnify B)^2*x := by
      unfold H d resolution
      rw [max_eq_left h]
      exact hy
    refine add_le_add ((div_le_div_of_nonneg_right he hp.le).trans ?_) a.error_le
    rw [a.inlet.area,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hk hx
  have hd : 0 < d := (resolution_range a.inlet.1 a.speed a.moving.2.2.1).1
  have hi : d*H ≤ magnify B*(|ω|/β) := by
    refine (mul_le_of_le_one_right hd.le (envelope_range _ _ _ _).2).trans_eq ?_
    unfold d resolution
    rw [max_eq_right h]
  exact ((add_le_add (div_le_div_of_nonneg_right hi hp.le) le_rfl).trans
    (a.correction (le_max_left _ _))).trans
      (le_add_of_nonneg_left (mul_nonneg (charge_pos _ _).le hx))

theorem heating.peak_cap (a : heating B m₀ T β ω ε F μ g) (hc : gains B C)
    (ht : hottest (ambient T.c T.E.B.k) t₀) :
    ambient T.c T.E.B.k t₀-temperature μ g t₀ ≤ charge B m₀*peakScale T.c T.E.B.k (T.c.a/√β)+
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  have he : fee B (peakFactor m₀) ≤ charge B m₀ :=
    (le_max_left _ _).trans (le_max_right _ _)
  apply a.cap hc ht.1 he (peak_nonneg _ _ a.scale.le)
  intro δ
  have hd : 0 < δ := mul_pos (zero_lt_one.trans_le (enlarge B)) a.scale
  have hv : 0 < peakFactor m₀ := by have := a.positive; unfold peakFactor; positivity
  exact (a.inlet.peak_envelope a.positive ht hd).trans
    ((mul_le_mul_of_nonneg_left (scale_upper (enlarge B) a.scale a.inlet.spread_pos.le)
      hv.le).trans_eq (by unfold peakScale; ring))

theorem heating.fold_cap (a : heating B m₀ T β ω ε F μ g) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    ambient T.c T.E.B.k t-temperature μ g t ≤ charge B m₀*foldScale T.c (T.c.a/√β)+
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  have he : fee B (64*(1/m₀)) ≤ charge B m₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have := a.scale
  have := a.inlet.width
  have := a.positive
  apply a.cap hc ht he (by unfold foldScale; positivity)
  intro δ
  have hd : 0 < δ := mul_pos (zero_lt_one.trans_le (enlarge B)) a.scale
  exact (a.inlet.broad a.positive _ hd).trans
    ((mul_le_mul_of_nonneg_left (scale_fold (enlarge B) a.scale a.inlet.width)
      (by positivity : 0 ≤ 64*(1/m₀))).trans_eq (by ring))

theorem heating.straight_cap (a : heating B m₀ T β ω ε F μ g) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : 0 < u)
    (hx : ∀ x, |x-T.c.d| ≤ T.c.w+T.c.b → u ≤ |deriv (sampleLabel T.c T.E.B.k) x|) :
    ambient T.c T.E.B.k t-temperature μ g t ≤ charge B m₀*(T.c.a/√β)^2/(T.c.a/√β+u*T.c.w)+
      thermalError T.c F T.E.B.k β ω ε (charge B m₀) := by
  have he : fee B 129 ≤ charge B m₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have := a.scale
  have := a.inlet.width
  rw [mul_div_assoc (charge B m₀)]
  apply a.cap hc ht he (by positivity)
  intro δ
  have hd : 0 < δ := mul_pos (zero_lt_one.trans_le (enlarge B)) a.scale
  exact (a.inlet.regular_bound hu hx _ hd).trans
    ((mul_le_mul_of_nonneg_left (scale_upper (enlarge B) a.scale (mul_pos hu a.inlet.width).le)
      (by norm_num : (0:ℝ) ≤ 129)).trans_eq (by ring))

end Fusion.Geometry.Strip
