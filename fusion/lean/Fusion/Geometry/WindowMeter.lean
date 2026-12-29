module

public import Fusion.Geometry.WindowSignal
public import Fusion.Geometry.ThermalShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

theorem drive_center (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hu : |u| ≤ 1) {w : Flow T.c} (hs : shot T β u w p) :
    |β*(part (T.c.R*T.c.Q) p.F.labelMoment-datum T)-response T*u| ≤
      response T*(|u|/8+1/50) := by
  have ha := Rig.admissible ht.1
  have h := signal_window ha ht.2.1 hβ hu hs.1 hs.2.1 (cuts_feed ht β u)
  have he := div_le_div_of_nonneg_right h
    (by have := T.c.span; have := T.c.depth; positivity : 0 ≤ 2*(T.c.R*T.c.Q))
  rw [receiver_input,← abs_of_pos (show 0 < 2*(T.c.R*T.c.Q) from
    mul_pos (by norm_num) (mul_pos T.c.span T.c.depth))] at he
  rw [← abs_div,abs_of_pos (show 0 < 2*(T.c.R*T.c.Q) from
    mul_pos (by norm_num) (mul_pos T.c.span T.c.depth))] at he
  unfold datum part response
  convert he using 1
  · congr 1
    ring
  ring

theorem meter_bounds {a b s q t d : ℝ} (hβ : β ∈ Icc (40:ℝ) 50)
    (hl : 1-q ≤ 1/1000000)
    (ha : |a-s| ≤ (β/10000)/β*q+(1-q))
    (hb : |b-(1-s)| ≤ (β/10000)/β*q+(1-q))
    (hc : |β*(s-t)-d*u| ≤ d*(|u|/8+1/50)) :
    |β*(a-t)-d*u| ≤ d*(|u|/8+1/50)+1/180 ∧
    |β*(b-1+t)+d*u| ≤ d*(|u|/8+1/50)+1/180 := by
  have hβ' : 0 < β := by linarith only [hβ.1]
  have hh : β*((β/10000)/β*q+(1-q)) ≤ 1/180 := by
    rw [show (β/10000)/β=1/10000 by field_simp]
    linarith only [hβ.2,mul_le_mul_of_nonneg_left hl hβ'.le]
  have ha' := (mul_le_mul_of_nonneg_left ha hβ'.le).trans hh
  have hb' := (mul_le_mul_of_nonneg_left hb hβ'.le).trans hh
  rw [← abs_of_pos hβ',← abs_mul] at ha' hb'
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [abs_le.mp ha',abs_le.mp hb',abs_le.mp hc]

theorem hot_bound (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (hu : |u| ≤ 1) (hv : (field β u).fits k θ v)
    (hf : F.movingSteady k θ v) (hs : |u| ≤ 3/16) :
    advective c k (field β u).net * F.weighted ≤ 1/450 := by
  have ht := (window_time ha hr hβ hu hv hf).1
  have hp := c.span
  have hn := (field_valid hβ u).nonneg
  have he : (field β u).net+4*k^2*c.a^2 ≤ 21/100 := by
    change |u|+1/64+4*k^2*c.a^2 ≤ 21/100
    linarith only [hs,Cell.reversal_alpha ha hr]
  have hw : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  rw [advective,abs_of_nonneg hn,hr.1,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he hw,ht,sq_nonneg c.R]

theorem temperature_window (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hu : |u| ≤ 1) {w : Flow T.c} (hs : shot T β u w p) (hl : 1-load p.F.plus ≤ 1/1000000)
    {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    0 ≤ temperature p.μ p.r t ∧ temperature p.μ p.r t ≤ load p.F.plus/4 ∧
    (|u| ≤ 3/16 → temperature p.μ p.r t ≤ ambient T.c T.E.B.k t+1/400) := by
  obtain ⟨hv,hf,hr⟩ := hs
  obtain ⟨hp,hq,hh⟩ := thermal_power (p.F.moving_total hf) hr h
  refine ⟨hp,hq,?_⟩
  intro hu'
  have ha := Rig.admissible ht.1
  have hd := field_valid hβ u
  have hv' : Island.transverse w |(field β u).net| := by
    rw [abs_of_nonneg hd.nonneg]
    exact hv.transverse ha hd
  have hh' := (thermal_shift ha hv' hf h).1.trans (hot_bound ha ht.2.1 hβ hu hv hf hu')
  have hb : 0 < β := by linarith only [hβ.1]
  rw [show (β/10000)/β=1/10000 by field_simp] at hh
  linarith only [hh',(abs_le.mp hh).2,hl]

theorem record_bounds (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50)
    (hu : |u| ≤ 1) {w : Flow T.c} (hs : shot T β u w p) :
    bounds T β u p := by
  have hh := (capture_window (Rig.admissible ht.1) ht.2.1 hβ hu hs.1 hs.2.1 (cuts_feed ht β u)).1
  obtain ⟨hl,hr,he,hp,ha,hb⟩ := end_powers hs.2.1 hs.2.2
  obtain ⟨h₁,h₂⟩ := meter_bounds hβ hh ha hb (drive_center ht hβ hu hs)
  exact ⟨sub_nonneg.mpr hp,hh,hl,hr,he,h₁,h₂,fun _ h => temperature_window ht hβ hu hs hh h⟩

theorem nominal_shot (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50) (u : ℝ) :
    ∃ p, shot T β u (T.drift 1 β u) p ∧ T.exactFace 1 p.F p.μ ∧ p.r = resistor T := by
  have hb : 0 < β := by linarith only [hβ.1]
  obtain ⟨F,P,hf,hp⟩ := Rig.physical_record ht.1 abs_one hb.le u
  have hx := hp.2.2.1
  have hh := ((reception T ht.1).2 F β (β/10000) hb (by positivity)).2.1 _ hx
  have he : (field β u).fits T.E.B.k T.E.θ (T.drift 1 β u) := by
    rw [(Rig.electric_swirl ht.1 abs_one β u).1]
    exact (field_valid hβ u).nominal _ _ _
  exact ⟨⟨F,P.up,resistor T⟩,⟨he,hf,hh⟩,hx,rfl⟩

theorem shot_exists (ht : eligible T) (hβ : β ∈ Icc (40:ℝ) 50) {w : Flow T.c}
    (hv : (field β u).fits T.E.B.k T.E.θ w) (hc : Continuous w) : ∃ p, shot T β u w p := by
  have hb : 0 < β := by linarith only [hβ.1]
  have ha := Rig.admissible ht.1
  obtain ⟨F,hf⟩ := moving_exists ha (hv.speed ha (field_valid hβ u)) hc
  obtain ⟨⟨μ,hm⟩,h,_⟩ := (reception T ht.1).2 F β (β/10000) hb (by positivity)
  exact ⟨⟨F,μ,resistor T⟩,hv,hf,h μ hm⟩

end Fusion.Geometry.Deployment
