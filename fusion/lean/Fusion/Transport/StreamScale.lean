module

public import Fusion.Transport.Hinge
public import Fusion.Transport.DriftSpread

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ K d : ℝ} {f : ℝ → ℝ} {v : Flow S}

def streamNoise (R Q Ω K : ℝ) : ℝ := K^2+Ω*(R^2+Q^2)

def streamPrice (R Q Ω K : ℝ) : ℝ :=
  streamCost R Q K*(R^2+Q^2)^2+200*(R^2+Q^2)*streamNoise R Q Ω K

def streamLimit (R Q Θ Ω K : ℝ) : ℝ := streamPrice R Q Ω K / gainFloor R Q Θ

theorem limit_pos {R Q : ℝ} (hr : 0 < R) (ht : 0 ≤ Θ) (ho : 0 ≤ Ω) (K : ℝ) :
    0 < streamLimit R Q Θ Ω K := by
  have hh := gain_floor_pos R Q ht
  unfold streamLimit streamPrice streamCost streamNoise
  positivity

theorem scale_of_limit {R Q : ℝ} (ht : 0 ≤ Θ) (ho : 0 ≤ Ω)
    (hd : 0 < d) (hs : d ≤ R^2+Q^2) (hb : streamLimit R Q Θ Ω K ≤ β*d^2) :
    hingeScale R Q Θ Ω K β d := by
  have he := (div_le_iff₀ (gain_floor_pos R Q ht)).mp hb
  have hu : 0 ≤ streamCost R Q K := by unfold streamCost; positivity
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hs 2) hu)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs ho))
      (by positivity))).trans (he.trans_eq (by ring))

structure Rapid (S : Cell) (k θ Θ Ω K β d : ℝ) : Prop where
  valid : admissible S k θ
  ceiling : θ ≤ Θ
  speed : 0 ≤ Ω
  layer : S.a ≤ K
  width : 0 < d
  span : d ≤ S.diameterSq
  charge : hingeScale S.R S.Q Θ Ω K β d

namespace Rapid

variable (p : Rapid S k θ Θ Ω K β d)
include p

theorem cost :
    streamCost S.R S.Q K*d^2+200*S.diameterSq*(K^2+Ω*d) ≤
      β*gainFloor S.R S.Q Θ*d^2 := p.charge

theorem price : 0 ≤ K^2+Ω*d := by
  have ho := p.speed
  have hd := p.width
  positivity

theorem estimate :
    streamCost S.R S.Q K+18*S.diameterSq*(K^2+Ω*d)/d^2 ≤
      β*gainFloor S.R S.Q Θ := by
  have hd := p.width
  have hu := mul_nonneg (size_pos S).le p.price
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hu,p.cost]

theorem margin :
    2*S.diameterSq*(84*(K^2+Ω*d)/d^2) ≤ β*gainFloor S.R S.Q Θ := by
  have hd := p.width
  have hu := mul_nonneg (size_pos S).le p.price
  have he : 0 ≤ streamCost S.R S.Q K*d^2 := by unfold streamCost; positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hu,p.cost,he]

theorem flow_width (hv : transverse v Ω) (z : Rect S) :
    |current k v z| * d ≤ (K^2+Ω*d)*(z.1.val^2+z.2.val^2) := by
  have hd := p.width
  have ho := p.speed
  have he := mul_le_mul_of_nonneg_right (current_abs k hv z) hd.le
  have hc : (Ω+4*(k^2*S.a^2))*d ≤ K^2+Ω*d := by
    linarith only [mul_le_mul_of_nonneg_right (size_small p.valid) (sq_nonneg S.a),
      mul_le_mul_of_nonneg_left p.span (by positivity : 0 ≤ k^2*S.a^2),
      pow_le_pow_left₀ S.layer.le p.layer 2]
  exact he.trans ((mul_right_comm _ _ _).le.trans
    (mul_le_mul_of_nonneg_right hc (by positivity)))

end Rapid

theorem carried_run (k θ : ℝ) (v : Flow S) (hf : ContDiff ℝ 2 f) (z : Rect S) :
    moving k θ v (carried f) z = current k v z*deriv f (z.1.val*z.2.val)+
      S.a^2*Geometry.normSq k z.1 z.2*deriv (deriv f) (z.1.val*z.2.val) := by
  have hc : marked (fun _ => 1) f = carried f := by funext x; simp [marked,carried]
  have hs : slopeCost k (fun _ => 1) z.1 z.2 = -(2*k^2*(z.1.val+z.2.val)^2) := by
    have hd (i : ℝ) : diagonal z.1 z.2 i (fun _ => 1) = fun _ => 1 := rfl
    simp [slopeCost,hd]
  rw [← hc,moving_mark k θ v contDiff_const hf,moving_const,hs,current,across]
  ring

theorem Rapid.diffusive (p : Rapid S k θ Θ Ω K β d) (z : Rect S) :
    |S.a^2*Geometry.normSq k z.1 z.2| ≤ (K^2+Ω*d)*(z.1.val^2+z.2.val^2) := by
  have hn := norm_nonnegative (metric_range p.valid.1.le p.valid.2.1 p.valid.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  have ho := p.speed
  have hd := p.width
  have he : S.a^2 ≤ (K^2+Ω*d) :=
    (pow_le_pow_left₀ S.layer.le p.layer 2).trans (le_add_of_nonneg_right (by positivity))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul he (norm_range k z.1 z.2).2 hn p.price

theorem Rapid.carried_rate (p : Rapid S k θ Θ Ω K β d) (hv : transverse v Ω)
    (hf : ContDiff ℝ 2 f) (z : Rect S) {W : ℝ}
    (h₁ : |deriv f (z.1.val*z.2.val)| ≤ 8*W/d)
    (h₂ : |deriv (deriv f) (z.1.val*z.2.val)| ≤ 76*W/d^2) :
    |moving k θ v (carried f) z| ≤ (84*(K^2+Ω*d)/d^2)*((z.1.val^2+z.2.val^2)*W) := by
  have hd := p.width
  have hh := p.price
  rw [carried_run _ _ _ hf]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul ((le_div_iff₀ hd).mpr (p.flow_width hv z)) h₁ (abs_nonneg _)
    (by positivity)) (mul_le_mul (p.diffusive z) h₂ (abs_nonneg _) (by positivity))).trans_eq ?_
  field_simp
  ring

theorem Rapid.mark_rate (p : Rapid S k θ Θ Ω K β d) (hv : transverse v Ω)
    (he : |e| = 1) (t : ℝ) (z : Rect S) :
    |moving k θ v (marked (stream S e) (kernel t d)) z -
      moving k θ v (stream S e) z*kernel t d (z.1.val*z.2.val)| ≤
      (18*S.diameterSq*(K^2+Ω*d)/d^2)*density t d z := by
  let X := z.1.val^2+z.2.val^2
  let W := kernel t d (z.1.val*z.2.val)
  let N := (K^2+Ω*d)
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hd := p.width
  have hh := size_pos S
  have ho := p.speed
  have hn : 0 ≤ N := p.price
  have hw : 0 ≤ W := (kernel_pos _ _ _).le
  have hu : 0 ≤ X := by unfold X; positivity
  have hl : S.a^2 ≤ N :=
    (pow_le_pow_left₀ S.layer.le p.layer 2).trans (le_add_of_nonneg_right (by positivity))
  have hr : Ω*d ≤ N := le_add_of_nonneg_left (sq_nonneg K)
  have hc : |stream S e (z.1,z.2)| ≤ 2*S.diameterSq := by
    rw [abs_of_nonneg (stream_range he hx hy).1]
    exact (stream_range he hx hy).2
  have h₁ : |S.a^2*slopeCost k (stream S e) z.1 z.2+stream S e (z.1,z.2)*across v z| ≤ (4*N+2*S.diameterSq*Ω)*X := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul]
    have h₁' : |slopeCost k (stream S e) z.1 z.2| ≤ 4*X := stream_slope p.valid he hx hy
    refine (add_le_add (mul_le_mul hl h₁' (abs_nonneg _) hn)
      (mul_le_mul hc (hv.2 z) (abs_nonneg _) (by positivity))).trans ?_
    change N*(4*X)+2*S.diameterSq*(Ω*X) ≤ _
    exact (by ring : N*(4*X)+2*S.diameterSq*(Ω*X) = (4*N+2*S.diameterSq*Ω)*X).le
  have h₂ : |S.a^2*Geometry.normSq k z.1 z.2*stream S e (z.1,z.2)| ≤ N*X*(2*S.diameterSq) := by
    rw [abs_mul]
    exact mul_le_mul (p.diffusive z) hc (abs_nonneg _) (by positivity)
  have hc' : moving k θ v (marked (stream S e) (kernel t d)) z -
      moving k θ v (stream S e) z*kernel t d (z.1.val*z.2.val) =
      (S.a^2*slopeCost k (stream S e) z.1 z.2+stream S e (z.1,z.2)*across v z)*
        deriv (kernel t d) (z.1.val*z.2.val) +
      (S.a^2*Geometry.normSq k z.1 z.2*stream S e (z.1,z.2))*
        deriv (deriv (kernel t d)) (z.1.val*z.2.val) := by
    rw [moving_mark k θ v (stream_regular S e) (kernel_smooth _ _)]
    ring
  obtain ⟨hl',hu'⟩ := kernel_rates hd t (z.1.val*z.2.val)
  rw [hc']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul h₁ hl' (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ hu' (abs_nonneg _) (by positivity))).trans ?_
  change (4*N+2*S.diameterSq*Ω)*X*(W/d)+N*X*(2*S.diameterSq)*(6*W/d^2) ≤ 18*S.diameterSq*N/d^2*(X*W)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p.span (by positivity : 0 ≤ N*X*W),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ S.diameterSq*X*W)]

end Island

end Fusion.Transport
