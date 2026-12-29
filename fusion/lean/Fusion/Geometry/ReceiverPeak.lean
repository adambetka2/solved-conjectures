module

public import Fusion.Geometry.GreenHinge
public import Fusion.Geometry.HingeRadius
public import Fusion.Geometry.PooledPower
public import Fusion.Transport.InteriorHeat
public import Fusion.Transport.HingeGain

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {g : ℝ → ℝ}
    {m₀ β ω ε t t₀ t₁ r u x z s h d C L U : ℝ}

structure heating (B : FlightBox) (m₀ : ℝ) (T : Rig) (β ω ε : ℝ) (F : Flux T.c)
    (μ : Landing T.c) (g : ℝ → ℝ) : Prop where
  inlet : launch B m₀ T.c T.E.B.k T.E.θ
  positive : 0 < m₀
  speed : onset B ≤ β
  moving : F.turns T.E.B.k T.E.θ 1 β ω B.Ω
  meter : calibrated T β (β*ε) F μ g

theorem heating.fast (a : heating B m₀ T β ω ε F μ g) : 1 ≤ β :=
  (onset_one B).trans a.speed

theorem heating.scale (a : heating B m₀ T β ω ε F μ g) : 0 < T.c.a/√β :=
  div_pos T.c.layer (sqrt_pos.mpr (zero_lt_one.trans_le a.fast))

theorem heating.top (a : heating B m₀ T β ω ε F μ g) : ∃ t, hottest (temperature μ g) t := by
  let f (t : ℝ) (z : Segment T.c.Q × ℝ) := green t (g z.2)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Integrable (f t) (μ : Measure (Segment T.c.Q × ℝ)) :=
    meter_integral μ a.meter.2.1 (green_continuous t) (M := 1/4)
      (fun x hx => (abs_of_nonneg (green_range ht hx).1).le.trans (green_range ht hx).2)
  have hi : LipschitzOnWith 1 (temperature μ g) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,temperature,temperature,
      deposit,deposit,← integral_sub (he x hx) (he y hy),← Real.norm_eq_abs]
    have hm : load μ ≤ 1 := (collected a.meter.1).2.le.trans
      (captured (F.moving_total a.moving.2.2.2))
    refine le_trans ?_ (mul_le_of_le_one_right (abs_nonneg (x-y)) hm)
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact green_displacement (a.meter.2.1.2.2 z.2) x y
  obtain ⟨t,ht,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hi.continuousOn
  exact ⟨t,ht,hh⟩

def gains (B : FlightBox) (C : ℝ) :=
  ∀ (T : Rig) (β ω : ℝ) (F : Flux T.c), B.contains T.c T.E.B.k T.E.θ → 1 ≤ β →
    F.turns T.E.B.k T.E.θ 1 β ω B.Ω →
    ∀ t, let r := C*(T.c.a/√β)
         r/48*bandMass T.c T.E.B.k t r ≤
           F.hingeShift T.E.B.k (cut T.c t)+F.hingeCost T.E.B.k |ω|

theorem positive_gain (B : FlightBox) : ∃ C : ℝ, 0 < C ∧ gains B C := by
  obtain ⟨C,hC,h⟩ := hinge_gain _ _ _ _ _ B.span B.depth B.drive B.layer B.pad
  refine ⟨C,hC,?_⟩
  intro T β ω F hb hd hf t
  have ha := hb.2.2.2.1
  have hv := Island.limited.increase (swirl_limited ha abs_one hf.2.1 ω)
    (add_le_add le_rfl hf.2.2.1)
  have he := h T.c F T.E.B.k T.E.θ β |ω| _ hb.1 hb.2.1 hb.2.2.1 ha hb.2.2.2.2.2
    hd hv (swirl_transverse ha abs_one β le_rfl) hf.2.2.2
  rw [mul_div_assoc] at he
  exact he.1 (cut T.c t)

theorem heating.sandwich (a : heating B m₀ T β ω ε F μ g) (hc : gains B C)
    (ht : t ∈ Icc (0:ℝ) 1) :
    let c := T.c
    let k := T.E.B.k
    let r := C*(c.a/√β)
    let d := resolution B c β ω
    let E := thermalError c F k β ω ε (biasFactor B)
    let D := ambient c k t-temperature μ g t
    r*bandMass c k t r/(96*(c.R*c.Q)) ≤ D+E ∧
    D ≤ d*envelope c k (cut c t) d/(c.R*c.Q)+E := by
  intro c k r d E D
  have hp := area_pos c
  have hβ := zero_lt_one.trans_le a.fast
  have hf := a.moving
  have ha := a.inlet.1
  have hx := ha.2.2.2.1
  have hg := hc T β ω F ha a.fast hf t
  change r/48*bandMass c k t r ≤ F.hingeShift k (cut c t)+F.hingeCost k |ω| at hg
  have hd := resolution_range ha a.speed hf.2.2.1
  have he := (hinge_bounds c F k T.E.θ B.Θ |ω| c.a 1 β ω d hx ha.2.2.2.2.1 le_rfl
    ⟨abs_one,hf.2.1,le_rfl,hf.2.2.2⟩ hd.1 hd.2 (resolution_scale ha a.speed hf.2.2.1)
    (cut c t)).2.2.2.1
  have hh := abs_le.mp (hinge_drift hf.2.2.2 (swirl_transverse hx abs_one β (le_refl |ω|)) ht)
  let e := ε*load F.plus+(1-load F.plus)/4
  have hi := (thermal_power (F.moving_total hf.2.2.2) a.meter ht).2.2
  rw [mul_div_cancel_left₀ _ hβ.ne'] at hi
  have hz : |temperature μ g t-observed F (green t)| ≤ e := hi
  have hm : F.hingeCost k |ω| ≤ (E-e)*(c.R*c.Q) := by
    apply (div_le_iff₀ hp).mp
    unfold E thermalError e
    rw [add_sub_cancel_left]
    exact drift_charge ha a.speed hf
  unfold D
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hg,hh.1,hm,mul_le_mul_of_nonneg_right (abs_le.mp hz).2 hp.le]
  · rw [← sub_le_iff_le_add,le_div_iff₀ hp]
    linarith only [he,hh.2,hm,mul_le_mul_of_nonneg_right (abs_le.mp hz).1 hp.le]

end Fusion.Geometry.Strip
