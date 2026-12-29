module

public import Fusion.Geometry.PilotGrade

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

variable {c : Cell} {k θ ω A : ℝ} {v : Flow c}

def tariff (B : FlightBox) (u L : ℝ) : ℝ :=
  (driftCost B+B.K^2/(2*(B.R*B.Q))^2)*(u*L)

theorem composition_rate (hc : ContDiff ℝ 2 φ) (A z : ℝ) :
    deriv (φ ∘ part A) z = deriv φ (part A z) * (1/(2*A)) :=
  ((hc.differentiable (by decide) _).hasDerivAt.comp z (part_rate A z)).deriv

theorem shape_rates (he : shape b L φ) (ha : 0 < A) (hz : |z| ≤ A) :
    |deriv (φ ∘ part A) z| ≤ (b*L)/(2*A) ∧
    |deriv (deriv (φ ∘ part A)) z| ≤ (b*L)/(2*A)^2 := by
  obtain ⟨_,hh,hk⟩ := he.2.2.2 _ (part_range ha hz)
  have hc : ContDiff ℝ 1 (deriv φ) := he.1.deriv'
  have ha' : 0 < 2*A := by positivity
  have hd := ((((hc.differentiable (by decide) _).hasDerivAt.comp z (part_rate A z)).mul_const
    (1/(2*A))).deriv)
  rw [funext (composition_rate he.1 A)]
  change |_ * _| ≤ _ ∧ |deriv (fun x => ((deriv φ) ∘ part A) x * (1/(2*A))) z| ≤ _
  rw [hd,abs_mul,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*A))]
  constructor
  · simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ 1/(2*A))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ 1/(2*A))) (by positivity : 0 ≤ 1/(2*A))).trans_eq (by ring)

theorem shape_test (he : shape b L φ) (A : ℝ) : ContDiff ℝ 2 (φ ∘ part A) :=
  he.1.comp (by unfold part; fun_prop)

theorem bias_flow {B : FlightBox} (hb : B.contains c k θ) (hw : |ω| ≤ B.Ω)
    (hv : Island.transverse v |ω|) (he : shape b L φ) (hl : 0 ≤ L) (hu : b ≤ u) (z : Rect c) :
    |moving k θ v (carried (φ ∘ part (c.R*c.Q))) z| ≤
      tariff B u L*(z.1.val^2+z.2.val^2) := by
  let A := c.R*c.Q
  let n := Geometry.normSq k z.1 z.2
  let s := z.1.val^2+z.2.val^2
  have hh := hb.2.2.2.1
  have hn : 0 ≤ n := norm_nonnegative (metric_range hh.1.le hh.2.1 hh.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  have hp := mul_pos c.span c.depth
  obtain ⟨h₁,h₂⟩ := shape_rates he hp (z := z.1.val*z.2.val)
    (by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
        (abs_nonneg _) c.span.le)
  have hc := (abs_nonneg _).trans (he.2.2.2 0 (left_mem_Icc.mpr zero_le_one)).1
  have hx : advective c k ω + c.a^2/(2*A)^2 ≤ driftCost B+B.K^2/(2*(B.R*B.Q))^2 := by
    refine add_le_add (advective_le hb hw) ?_
    rw [←hb.1,←hb.2.1]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ c.layer.le hb.2.2.1 2) (sq_nonneg _)
  have ha : 0 ≤ s := by unfold s; positivity
  rw [carried_run _ _ _ (shape_test he _)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg c.a) hn)]
  have hm := mul_le_mul (current_abs k hv z) h₁ (abs_nonneg _) (by positivity)
  have ho := mul_le_mul (mul_le_mul_of_nonneg_left (norm_range k z.1 z.2).2 (sq_nonneg c.a))
    h₂ (abs_nonneg _) (by positivity)
  have hd : 0 ≤ driftCost B+B.K^2/(2*(B.R*B.Q))^2 :=
    add_nonneg (drift_nonneg B) (by positivity)
  refine (add_le_add hm ho).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul hx (mul_le_mul_of_nonneg_right hu hl)
      (mul_nonneg hc hl) hd) ha))
  unfold A advective
  exact le_of_eq (by ring)

theorem bias_shift {B : FlightBox} (hb : B.contains T.c T.E.B.k T.E.θ)
    (ht : T.ready) (hβ : 0 ≤ β) (hw : |ω| ≤ B.Ω) (hf : T.runs 1 β ω F)
    (he : shape b L φ) (hl : 0 ≤ L) (hu : b ≤ u) :
    |Strip.observed F φ - share T φ| ≤ tariff B u L*F.weighted := by
  let f := φ ∘ part (T.c.R*T.c.Q)
  have hv := swirl_transverse (Rig.admissible ht) abs_one β (le_refl |ω|)
  have hh := (Rig.turning ht abs_one hβ hw hf).2.2.2
  obtain ⟨hi,hg⟩ := hh (carried f) (carried_smooth (shape_test he _))
  have hm := integral_mono hi.abs (F.weighted_integrable.const_mul _)
    (bias_flow hb hw hv he hl hu)
  rw [integral_const_mul] at hm
  change |F.output (carried f) - bentInput T.c T.E.B.k (fun x y => carried f (x,y))| ≤ _
  rw [hg,add_sub_cancel_left]
  exact abs_integral_le_integral_abs.trans hm

theorem shift_price {B : FlightBox} (hb : B.contains T.c T.E.B.k T.E.θ)
    (ht : T.ready) (hβ : 0 ≤ β) (hw : |ω| ≤ B.Ω) (hf : T.runs 1 β ω F)
    (he : shape b L φ) (hl : 0 ≤ L) (hu : b ≤ u) :
    |Transport.trace F.plus (fun z => φ (part T.c.Q z)) - share T φ| ≤
      u*(1-load F.plus)+tariff B u L*F.weighted := by
  have hh := F.moving_total hf
  exact (abs_sub_le _ _ _).trans (add_le_add
    (missed_cost F hh (fun x hx => (he.2.2.2 x hx).1.trans hu))
    (bias_shift hb ht hβ hw hf he hl hu))

end Fusion.Geometry.Pilot
