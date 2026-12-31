module

public import Fusion.Geometry.FlightCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

theorem slow_zero (hb : B.contains c k θ) (hu : ContDiff ℝ 2 u) (v : Flow c) (z : Rect c)
    (hz : z.1.val*z.2.val < B.l^2/4) :
    moving k θ v (primitive B u) z = 0 := by
  have hh (t : ℝ) : IsLocalMin (t • primitive B u) (point z) := by
    have hc : Continuous (fun p : ℝ × ℝ => p.1*p.2) := continuous_fst.mul continuous_snd
    have he : (point z).1*(point z).2 < B.l^2/4 := hz
    filter_upwards [(hc.continuousAt (x := point z)).eventually (gt_mem_nhds he)] with p hp
    simp only [Pi.smul_apply,primitive,window_shut he.le,window_shut (le_of_lt hp),zero_mul,le_refl]
  have h (t : ℝ) := moving_floor hb.2.2.2.1 v (cmp_scale (primitive_test B hu) t) z (hh t)
  simp_rw [moving_scale k θ _ (primitive_test B hu)] at h
  linarith only [h (-1),h 1]

variable {C : ℝ}

theorem slow_bound (hb : B.contains c k θ) (hw : |ω| ≤ B.Ω)
    (hp : ContDiff ℝ 2 (Function.uncurry P)) (hC : 0 < C)
    (hc : ∀ z ∈ domain B.R B.Q B.Θ, budget B (fun p => primitive B (P p)) z ≤ C)
    (z : Rect c) :
    |moving k θ (swirl c k θ 1 0 ω) (primitive B (P (k,θ))) z| ≤
      C/(B.l^2/2)*(z.1.val^2+z.2.val^2) := by
  have := B.pad
  rcases lt_or_ge (z.1.val*z.2.val) (B.l^2/4) with h|h
  · rw [slow_zero hb (slice_test hp _) _ z h,abs_zero]
    positivity
  have hz := domain_mem hb (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have he := budget_slow (P := fun p => primitive B (P p)) hb hw (primitive_test B (slice_test hp _)) z
  refine (he.trans (hc _ hz)).trans ?_
  have h₀ : B.l^2/2 ≤ z.1.val^2+z.2.val^2 := by linarith only [h,sq_nonneg (z.1.val-z.2.val)]
  exact le_trans (div_mul_cancel₀ _ (by positivity : B.l^2/2 ≠ 0)).ge
    (mul_le_mul_of_nonneg_left h₀ (by positivity))

theorem outlet_loss (hb : B.contains c k θ) (ht : F.total = 1) (hC : 0 < C)
    (hc : ∀ z ∈ domain B.R B.Q B.Θ, budget B (fun p => primitive B (P p)) z ≤ C) :
    |F.output (primitive B (P (k,θ)))| ≤ C*(1-F.leader 1) := by
  let f := primitive B (P (k,θ))
  have hz (x : ℝ) (hx : |x| = c.R) (y : ℝ) (hy : |y| ≤ c.Q) : |f (x,y)| ≤ 0 := by
    rw [show f (x,y) = 0 from primitive_end (hx.trans hb.1) (hy.trans_eq hb.2.1) _,abs_zero]
  have hv (x y : ℝ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) : |f (x,y)| ≤ C :=
    (budget_value B (fun p => primitive B (P p)) ((k,θ),(x,y))).trans
      (hc _ (domain_mem hb hx hy))
  have hp := trace_bound F.plus (f := fun y => f (c.R,y)) (hz _ (abs_of_pos c.span))
  have hn := trace_bound F.minus (f := fun y => f (-c.R,y))
    (hz _ (by rw [abs_neg,abs_of_pos c.span]))
  have hu := trace_bound F.high (f := fun x => f (x,c.Q))
    (fun x hx => hv x _ hx (abs_of_pos c.depth).le)
  have hd := trace_bound F.low (f := fun x => f (x,-c.Q))
    (fun x hx => hv x _ hx (by rw [abs_neg,abs_of_pos c.depth]))
  simp only [abs_le,zero_mul] at hp hn hu hd
  simp only [Flux.leader,ite_true]
  rw [← ht,Flux.total,Flux.escape]
  change |F.output f| ≤ _
  rw [Flux.output,abs_le]
  constructor <;> linarith only [hp,hn,hu,hd,mul_nonneg hC.le (load_nonneg F.minus)]

end Fusion.Geometry.Flight
