module

public import Fusion.Transport.WaveOrigin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

theorem response_cap (hc : budgeted B q r b k θ C) (p t : ℝ)
    {x y : ℝ} (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q) :
    |response B q r b k θ p t (x,y)| ≤ 2*C := by
  obtain ⟨hl,hr⟩ := hc x y hx hy
  simp only [price,max_le_iff] at hl hr
  have he : |realPart B q r b (k,θ) (x,y)| ≤ C :=
    (Flight.budget_value B (first B (q,r,b)) ((k,θ),(x,y))).trans hl.1
  have hf : |imagPart B q r b (k,θ) (x,y)| ≤ C :=
    (Flight.budget_value B (second B (q,r,b)) ((k,θ),(x,y))).trans hr.1
  rw [show response B q r b k θ p t (x,y) = realPart B q r b (k,θ) (x,y)*sin (p*(x*y-t))+
        imagPart B q r b (k,θ) (x,y)*cos (p*(x*y-t)) by
      simp only [response,realPart,imagPart,Pi.mul_apply,sin_add]
      ring,two_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans he)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hf)

theorem prediction_cap (hb : B.contains S k θ)
    (hc : budgeted B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ C) (t : ℝ) :
    |prediction S k θ β ω p t| ≤ 2*C := by
  let f := response B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ p t
  have hf := (response_smooth B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ p t).continuous
  have hi := hf.comp (S.bent_continuous k)
  have he (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
      |f (bentX k x (S.sourceY x),bentY k x (S.sourceY x))| ≤ 2*C := by
    obtain ⟨hl,hr⟩ := hb.2.2.2.1.2.2.2 x hx
    exact response_cap hc _ _ (hl.trans_eq hb.1) (hr.trans_eq hb.2.1)
  rw [← wave_input hb,abs_le]
  exact ⟨S.incident_floor hi (fun x hx => (abs_le.mp (he x hx)).1),
    (S.incident_compare hi continuous_const (fun x hx => (abs_le.mp (he x hx)).2)).trans_eq
      (S.incident_const _)⟩

theorem wave_cap (hf : F.movingSteady k θ v) (p t : ℝ) : |F.wave p t| ≤ 1 := by
  have hc := (carried_smooth (sine_smooth p t)).continuous
  have hh (x y : ℝ) : |carried (sine p t) (x,y)| ≤ 1 := abs_sin_le_one _
  have hl := F.output_compare continuous_const hc (fun x y _ _ => (abs_le.mp (hh x y)).1)
  have hr := F.output_compare hc continuous_const (fun x y _ _ => (abs_le.mp (hh x y)).2)
  rw [F.moving_const hf] at hl hr
  exact abs_le.mpr ⟨hl,hr⟩

theorem outlet (hb : B.contains S k θ) (hf : F.movingSteady k θ v)
    (hC : 0 < C) (hc : budgeted B q r b k θ C) (p t : ℝ) :
    |F.wave p t-F.output (response B q r b k θ p t)| ≤ (1+2*C)*(1-F.leader 1) := by
  let u := carried (sine p t)
  let v' := response B q r b k θ p t
  let f := u+(-1:ℝ) • v'
  have hu := (carried_smooth (sine_smooth p t)).continuous
  have hv := response_smooth B q r b k θ p t
  have he : F.output f = F.wave p t-F.output v' := by
    unfold f
    rw [F.output_add hu (cmp_scale hv (-1)).continuous,F.output_scale]
    change F.wave p t+(-1)*F.output v' = _
    ring
  have hz (x : ℝ) (hx : |x| = S.R) (y : ℝ) (hy : |y| ≤ S.Q) : |f (x,y)| ≤ 0 := by
    simp [f,u,v',carried,sine,response,angleShift,magnitude,integral,
      Flight.primitive_end (hx.trans hb.1) (hy.trans_eq hb.2.1)]
  have hw (x y : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) : |f (x,y)| ≤ 1+2*C := by
    have hh := response_cap hc p t (hx.trans_eq hb.1) (hy.trans_eq hb.2.1)
    rw [show f (x,y) = u (x,y)-v' (x,y) by simp [f,sub_eq_add_neg]]
    exact (abs_sub ..).trans (add_le_add (abs_sin_le_one _) hh)
  have hl := trace_bound F.plus (f := fun y => f (S.R,y)) (hz _ (abs_of_pos S.span))
  have hr := trace_bound F.minus (f := fun y => f (-S.R,y))
    (hz _ (by rw [abs_neg,abs_of_pos S.span]))
  have hi := trace_bound F.high (f := fun x => f (x,S.Q))
    (fun x hx => hw x _ hx (abs_of_pos S.depth).le)
  have hd := trace_bound F.low (f := fun x => f (x,-S.Q))
    (fun x hx => hw x _ hx (by rw [abs_neg,abs_of_pos S.depth]))
  simp only [abs_le,zero_mul] at hl hr hi hd
  have ht := Flux.moving_total hf
  rw [← he,Flux.output,abs_le]
  simp only [Flux.leader,ite_true]
  rw [Flux.total,Flux.escape] at ht
  have h₀ : 0 ≤ (1+2*C)*load F.minus := mul_nonneg (by positivity) (load_nonneg _)
  constructor <;> linarith only [hl,hr,hi,hd,h₀,congrArg (fun x => (1+2*C)*x) ht]

end Wave

end Fusion.Transport
