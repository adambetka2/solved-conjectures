module

public import Fusion.Geometry.SignalAction
public import Fusion.Transport.StreamScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test} {p : ℝ → ℝ}

theorem inverse_speed (ha : Island.admissible c k θ) (z : Rect c) :
    Island.gain k θ z.1 z.2 * smoothWeight k θ z.1 z.2 = 1 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  rw [weight_actual ha.1.le ha.2.1 hx hy,Island.gain,strength,lineWeight]
  field_simp

theorem signal_rate (ha : Island.admissible c k θ) (hp : ContDiff ℝ 2 p)
    (β ω : ℝ) (z : Rect c) :
    moving k θ (swirl c k θ 1 β ω) (Island.carried p) z =
      ω*density k θ (electricPart p (k,θ)) z+c.a^2*density k θ (thermalPart p (k,θ)) z := by
  rw [carried_run _ _ _ hp]
  have hc : current k (swirl c k θ 1 β ω) z =
      ω*Island.gain k θ z.1 z.2*(z.1.val^2+z.2.val^2) -
        2*k^2*c.a^2*(z.1.val+z.2.val)^2 := by
    have hh := swirl_across k θ 1 β ω z
    rw [across,one_mul] at hh
    rw [current,hh]
  dsimp only [density,point,electricPart,thermalPart]
  rw [hc,← mul_assoc (Island.gain _ _ _ _) (smoothWeight _ _ _ _),inverse_speed ha z]
  ring

theorem signal_balance (hb : B.contains c k θ) (ht : F.turns k θ 1 β ω B.Ω)
    (hp : ContDiff ℝ 4 p) :
    signal F k p =
      ω*bulk F k θ (electricPart p (k,θ)) + c.a^2*bulk F k θ (thermalPart p (k,θ)) := by
  have ha := hb.2.2.2.1
  have hp' : ContDiff ℝ 2 p := hp.of_le (by decide)
  have he := (ht.2.2.2 _ (carried_smooth hp')).2
  have h₁ := (density_int ha (slice_test (electric_smooth hp) (k,θ)).continuous F).const_mul ω
  have h₂ := (density_int ha (slice_test (thermal_smooth hp) (k,θ)).continuous F).const_mul (c.a^2)
  simp_rw [signal_rate ha hp'] at he
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul] at he
  exact sub_eq_iff_eq_add'.mpr he

theorem signal_error (hb : B.contains c k θ) (ht : F.turns k θ 1 β ω B.Ω) (hp : ContDiff ℝ 4 p)
    {C D : ℝ}
    (he : β*|β*bulk F k θ (electricPart p (k,θ))-action c k (electricPart p (k,θ))| ≤ C)
    (hf : β*|β*bulk F k θ (thermalPart p (k,θ))-action c k (thermalPart p (k,θ))| ≤ D) :
    β*|β*signal F k p-(ω*sensitivity c k p+c.a^2*bias c k θ p)| ≤ B.Ω*C+B.K^2*D := by
  rw [signal_balance hb ht hp,← electric_action hb,← thermal_action hb]
  let a := β*bulk F k θ (electricPart p (k,θ))-action c k (electricPart p (k,θ))
  let b := β*bulk F k θ (thermalPart p (k,θ))-action c k (thermalPart p (k,θ))
  have hβ := ht.2.1
  have hω := B.drive
  have hh : β*|ω*a+c.a^2*b| ≤ B.Ω*C+B.K^2*D := by
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le ..) hβ) ?_
    rw [mul_add,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg c.a),mul_left_comm β,mul_left_comm β (c.a^2)]
    exact add_le_add (mul_le_mul ht.2.2.1 he (mul_nonneg hβ (abs_nonneg _)) hω)
      (mul_le_mul (pow_le_pow_left₀ c.layer.le hb.2.2.1 2) hf
        (mul_nonneg hβ (abs_nonneg _)) (sq_nonneg _))
  apply le_trans (le_of_eq _) hh
  unfold a b
  congr 2
  ring

end Fusion.Geometry.Flight
