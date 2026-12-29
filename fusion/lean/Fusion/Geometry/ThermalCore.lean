module

public import Fusion.Geometry.ThermalBand

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

theorem arms_minimum {f : ℝ → ℝ} {a L : ℝ} (hf : Continuous f)
    (ht : 0 ≤ t) (ha : t ≤ a) (hm : ∀ x, |x-c.d| ≤ c.w+c.b*a^c.p → L ≤ f x) :
    L ≤ arms c f t := by
  have hw := c.thickness
  have hb := c.width.le
  have he (u : ℝ) (hu : |u-c.d| ≤ c.b*t^c.p) : 2*L ≤ jitter f c.w u := by
    have hc : Continuous (fun v => f (u+c.w*v)) :=
      hf.comp (continuous_const.add (continuous_const.mul continuous_id))
    have hi : (∫ _ in (-1:ℝ)..1, L) ≤ jitter f c.w u := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hc.intervalIntegrable _ _) fun v hv => hm _ ?_
      have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ha c.p) hb
      rw [abs_le] at hu ⊢
      constructor
      · linarith only [hu.1,hx,mul_le_mul_of_nonneg_left hv.1 hw]
      · linarith only [hu.2,hx,mul_le_mul_of_nonneg_left hv.2 hw]
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    linarith only [hi]
  have hp := mul_nonneg hb (pow_nonneg ht c.p)
  unfold arms
  linarith only [he (c.d+c.b*t^c.p) (by rw [add_sub_cancel_left,abs_of_nonneg hp]),
    he (c.d-c.b*t^c.p) (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hp])]

theorem retained_gain {f : ℝ → ℝ} (hf : Continuous f) (hh : 0 < h)
    (h₁ : ∀ x, |x-c.d| ≤ rangeRadius c (margin B/4) → margin B*h ≤ f x)
    (h₂ : ∀ x, |x-c.d| ≤ c.w+c.b → -h ≤ f x) :
    margin B*h/2 ≤ c.incident f := by
  let q := 1-margin B/4
  have hm := margin_range B
  have hp : 0 ≤ q := by unfold q; linarith
  have hu : q ≤ 1 := by unfold q; linarith
  have hc := arms_continuous c hf
  have hv := intervalIntegral.integral_mono_on (μ := volume) hp intervalIntegrable_const
    (hc.intervalIntegrable _ _) fun t ht => arms_minimum hf ht.1 ht.2 h₁
  have hz : (∫ _ in q..1, -h) ≤ ∫ t in q..1, arms c f t := by
    refine intervalIntegral.integral_mono_on hu intervalIntegrable_const
      (hc.intervalIntegrable _ _) fun t ht => arms_minimum hf (hp.trans ht.1) ht.2 ?_
    simpa using h₂
  rw [incident_arms _ hf,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 q) (hc.intervalIntegrable q 1)]
  refine le_trans ?_ (add_le_add hv hz)
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  unfold q
  linarith only [mul_le_mul_of_nonneg_right (show margin B ≤ 1 by linarith)
    (mul_pos hm.1 hh).le]

theorem launch.profitable (a : launch B m₀ c k θ) (ht : hottest (ambient c k) t₀)
    (hh : 0 < h) (t u : ℝ) (hd : |u-t| = h)
    (hf : ∀ x, |x-c.d| ≤ rangeRadius c (margin B/4) →
      margin B*h ≤ green u (address c k x)-green t (address c k x)) :
    margin B*h/2 ≤ ambient c k t₀-ambient c k t := by
  refine le_trans ?_ (sub_le_sub (a.all_max ht u) le_rfl)
  rw [inlet_value,inlet_value,← c.incident_sub (inlet_cont _ _ _) (inlet_cont _ _ _)]
  refine retained_gain ((inlet_cont _ _ _).sub (inlet_cont _ _ _)) hh hf fun x hx => ?_
  have hi := (abs_le.mp (green_displacement (a.address_mem hx) u t)).1
  rwa [hd] at hi

theorem missing_band (c : Cell) (k t b : ℝ) (hr : 0 < r)
    (hn : ∀ x, |x-c.d| ≤ b → r/8 < |sampleLabel c k x-cut c t|) :
    (∀ x, |x-c.d| ≤ b → sampleLabel c k x ≤ cut c t-r/8) ∨
    (∀ x, |x-c.d| ≤ b → cut c t+r/8 ≤ sampleLabel c k x) := by
  by_contra! h
  obtain ⟨⟨x,hx,h₁⟩,y,hy,h₂⟩ := h
  have ha : x ∈ Icc (c.d-b) (c.d+b) := by rw [abs_le] at hx; exact ⟨by linarith,by linarith⟩
  have hb : y ∈ Icc (c.d-b) (c.d+b) := by rw [abs_le] at hy; exact ⟨by linarith,by linarith⟩
  have hu : cut c t ≤ sampleLabel c k x := by
    rcases lt_abs.mp (hn x hx) with h|h <;> linarith
  have hv : sampleLabel c k y ≤ cut c t := by
    rcases lt_abs.mp (hn y hy) with h|h <;> linarith
  obtain ⟨z,hz,he⟩ := isPreconnected_Icc.intermediate_value hb ha
    (label_continuous c k).continuousOn (show cut c t ∈ Icc _ _ from ⟨hv,hu⟩)
  have := hn z (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  rw [he,sub_self,abs_zero] at this
  linarith

theorem launch.vacancy (a : launch B m₀ c k θ) (ht : hottest (ambient c k) t₀)
    (hr : 0 < r) (hn : ∀ x, |x-c.d| ≤ rangeRadius c (margin B/4) →
      r/8 < |sampleLabel c k x-cut c t|) :
    margin B/(32*(B.R*B.Q))*r ≤ ambient c k t₀-ambient c k t := by
  let d := r/(16*(c.R*c.Q))
  have hp := area_pos c
  have hd : 0 < d := by unfold d; positivity
  have he : d*(16*(c.R*c.Q)) = r := div_mul_cancel₀ _ (by positivity)
  have hh : margin B/(32*(B.R*B.Q))*r = margin B*d/2 := by rw [← a.area]; unfold d; ring
  have hm := margin_range B
  have hu := (range_width c (τ := margin B/4) (by linarith) (by linarith)).2
  rw [hh]
  rcases missing_band c k t _ hr hn with hl|hl
  · apply a.profitable ht hd t (t-d) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hd])
    intro x hx
    have hi := hl x hx
    rw [← cut_address c k x] at hi
    have hz : address c k x ≤ t-d := by
      apply (mul_le_mul_iff_right₀ hp).mp
      unfold cut at hi
      linarith only [hi,he]
    have h₁ := (a.grade (hx.trans hu)).1
    unfold green
    rw [min_eq_right hz,min_eq_right (hz.trans (sub_le_self t hd.le))]
    linarith only [mul_le_mul_of_nonneg_right (show margin B ≤ address c k x by linarith) hd.le]
  · apply a.profitable ht hd t (t+d) (by rw [add_sub_cancel_left,abs_of_pos hd])
    intro x hx
    have hi := hl x hx
    rw [← cut_address c k x] at hi
    have hz : t+d ≤ address c k x := by
      apply (mul_le_mul_iff_right₀ hp).mp
      unfold cut at hi
      linarith only [hi,he]
    have h₁ := (a.grade (hx.trans hu)).2
    unfold green
    rw [min_eq_left hz,min_eq_left ((le_add_of_nonneg_right hd.le).trans hz)]
    linarith only [mul_le_mul_of_nonneg_right h₁ hd.le]

def bandFactor (B : FlightBox) := min (margin B/(32*(B.R*B.Q))) (margin B/4/640)

theorem bandFactor_pos (B : FlightBox) : 0 < bandFactor B := by
  have := B.span
  have := B.depth
  have := (margin_range B).1
  unfold bandFactor
  positivity

theorem launch.deficit (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t₀) (t : ℝ) (hr : 0 < r) :
    bandFactor B*peakScale c k r ≤ ambient c k t₀-ambient c k t+r*bandMass c k t r := by
  have hp := peak_nonneg c k hr.le
  have h₁ := margin_range B
  by_cases he : ∃ z, |z-c.d| ≤ rangeRadius c (margin B/4) ∧ |sampleLabel c k z-cut c t| ≤ r/8
  · obtain ⟨z,hz,hh⟩ := he
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans
      ((a.band_gain hm (by linarith) (by linarith) hz hr hh).trans
        (le_add_of_nonneg_left (sub_nonneg.mpr (a.all_max ht t))))
  push Not at he
  have hs := a.spread_pos
  have hu : peakScale c k r ≤ r := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_pos hr hs])
  exact (mul_le_mul (min_le_left _ _) hu hp ((bandFactor_pos B).le.trans
    (min_le_left _ _))).trans ((a.vacancy ht hr he).trans
      (le_add_of_nonneg_right (mul_nonneg hr.le (label_mass c k t r))))

end Fusion.Geometry.Strip
