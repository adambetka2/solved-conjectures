module

public import Fusion.Transport.AxisDifference

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ Θ β r : ℝ} {n : ℕ}

namespace Axis

theorem depth_times (S : Cell) (ha : S.a ≤ S.R) : (S.N+S.M)*S.a^2 ≤ (S.R+S.Q)*S.R := by
  have he := angle_small S.layer S.Q
  rw [abs_of_pos S.depth, ← Cell.M, abs_of_pos S.M_pos, le_div_iff₀ S.layer] at he
  have hu : (S.N+S.M)*S.a ≤ S.R+S.Q := by linarith only [he,angle_span S]
  rw [sq,← mul_assoc]
  exact mul_le_mul hu ha S.layer.le (add_pos S.span S.depth).le

theorem surcharge_raw (hh : 0 ≤ Θ) (ha : S.a ≤ S.R) :
    surcharge S Θ * (2*S.a^2*reserve S.R S.Q Θ/S.R^2) ≤
    2*Θ*S.factor Θ^2*(S.R+S.Q)*reserve S.R S.Q Θ/S.R := by
  have hp := S.span
  have hb : 0 ≤ reserve S.R S.Q Θ := by unfold reserve; positivity
  unfold surcharge
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (depth_times S ha)
    (show 0 ≤ 2*Θ*S.factor Θ^2*reserve S.R S.Q Θ by positivity)]

theorem escape_moment (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hm : S.m = 0) (hc : S.c = 0) (ha : S.a ≤ S.R) :
    S.N^2 - S.momentX ≤ escapeCost S.R S.Q Θ +
      F.escape * (S.N^2 + S.M^2 + surcharge S Θ*S.Q^2) := by
  have hu := delta_output hθ ht hk hv hs hm hc
  have he := square_sides hθ ht hk hv hs hm hc
  have hr := raw_sides hθ ht hk hv hs hm hc
  have hh := hθ.trans ht
  have hp := (mul_le_mul_of_nonneg_left hr (surcharge_nonneg S hh)).trans (surcharge_raw hh ha)
  have hl := (Flux.outX_bound (f := fun t => angle S.a t^2) (C := S.N^2) hs rfl
    (by rw [angle_neg,neg_sq]; rfl) (fun _ => sq_nonneg _) (fun t h => by
      simpa only [sq_abs,Cell.N] using pow_le_pow_left₀ (abs_nonneg _) (angle_bound S.layer h) 2)).1
  rw [out_expand F (fun t => angle S.a t^2) (by rw [angle_neg,neg_sq]),
    out_expand F (fun t => t^2) (by rw [neg_sq]),← Cell.M] at hu
  change _ ≤ (4*Θ*reserve S.R S.Q Θ + 2*reserve S.R S.Q Θ/S.R^2 +
    2*Θ*S.factor Θ^2*(S.R+S.Q)*reserve S.R S.Q Θ/S.R) + _
  linarith only [hl,he,hp,hu]

theorem escape_scale (S : Cell) (hh : 0 ≤ Θ) (hn : 2 ≤ S.N) (hq : S.Q/S.R ≤ S.N) :
    S.N^2 + S.M^2 + surcharge S Θ*S.Q^2 ≤ escapeFactor S.R S.Q Θ*S.N^2 := by
  have hm := pow_le_pow_left₀ S.M_pos.le (depth_angle S hq) 2
  have he : S.N+S.M ≤ 3*S.N^2 := by nlinarith [depth_angle S hq]
  have hc := mul_le_mul_of_nonneg_left he
    (show 0 ≤ Θ*S.factor Θ^2*S.Q^2 by positivity)
  change _ ≤ (5+3*Θ*S.factor Θ^2*S.Q^2)*S.N^2
  unfold surcharge
  linarith only [hm,hc]

theorem escape_floor (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hn : 2 ≤ S.N) (hm : S.m = 0) (hc : S.c = 0)
    (hr : 0 < r) (hx : |S.d|+S.w+S.b+r ≤ S.R) (ha : S.a ≤ S.R)
    (hq : S.Q/S.R ≤ S.N) (he : 4*S.R*escapeCost S.R S.Q Θ ≤ S.N*r) :
    r/(4*S.R*escapeFactor S.R S.Q Θ*S.N) ≤ F.escape := by
  have hp := S.span
  have ht' := S.N_pos
  have hu := hθ.trans ht
  have hl := (square_gap S hr ha hx).trans ((escape_moment hθ ht hk hv hs hm hc ha).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (escape_scale S hu hn hq) F.escape_nonneg) _))
  have hd : 0 < escapeFactor S.R S.Q Θ := by unfold escapeFactor; positivity
  rw [div_le_iff₀ (by positivity)] at hl ⊢
  apply le_of_mul_le_mul_right _ ht'
  linarith only [he,hl]

end Axis

theorem escape_bounds : EscapeTarget := by
  intro S K F θ Θ β n hθ ht hk hv hs hw hn ha hm hc
  have hp := Axis.axis_total hw hm hc hθ
  refine ⟨hp,?_⟩
  intro r hr hx hl hq he
  refine ⟨Axis.escape_floor hθ ht hk hv hs hn hm hc hr hx hl hq he,?_⟩
  have hu := Axis.bound hθ ht hk hv hs hw hn ha (σ := 0) (Or.inr (Or.inr rfl))
  rw [hp, Flux.observed,ite_eq_left rfl] at hu
  have hh := Flux.balance hs
  unfold Flux.total at hh
  linarith only [hh,(abs_le.mp hu).1]

end Fusion.Transport
