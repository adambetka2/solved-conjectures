module

public import Fusion.Geometry.ExitStability

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def allowance (B : FlightBox) : ℝ := 1+(B.R^2+B.Q^2)/gainFloor B.R B.Q B.Θ

def weight (B : FlightBox) (c : Cell) (β : ℝ) : ℝ :=
  β*gainFloor B.R B.Q B.Θ*c.a^2

theorem allowance_one (B : FlightBox) : 1 ≤ allowance B :=
  le_add_of_nonneg_right (div_nonneg (by positivity) (gain_floor_pos _ _ B.guide).le)

theorem weight_pos (B : FlightBox) (c : Cell) (hb : 0 < β) : 0 < weight B c β :=
  mul_pos (mul_pos hb (gain_floor_pos _ _ B.guide)) (sq_pos_of_pos c.layer)

theorem ratio_nonneg (c : Cell) (β ω ω' : ℝ) : 0 ≤ ratio c β ω ω' :=
  div_nonneg (abs_nonneg _) (mul_nonneg c.layer.le (sqrt_nonneg _))

structure Pair (B : FlightBox) {c : Cell} (F G : Flux c) (k θ e β ω ω' C : ℝ) : Prop where
  left : F.turns k θ e β ω B.Ω
  right : G.turns k θ e β ω' B.Ω
  aligned : F.aligned G
  charge : ∀ f : Marks c, exp (F.score f-C) ≤ G.score f.exponential
  gap : F.distance G^2 ≤ 2*C
  cost : weight B c β*(2*C) ≤ (B.R^2+B.Q^2)* |ω-ω'|^2

theorem pair_exists (hc : B.contains c k θ) (ht : F.turns k θ e β ω B.Ω)
    (hb : rapidFloor B.R B.Q B.Θ B.K ≤ β) (hw : |ω'| ≤ B.Ω) :
    ∃ (G : Flux c) (C : ℝ), Pair B F G k θ e β ω ω' C := by
  have ha := hc.2.2.2.1
  obtain ⟨hi,hp⟩ := gap_int F (β-β) (ω-ω')
  obtain ⟨G,hg,hd,hr,he⟩ := variation_bounds c k θ (β+|ω'|) _ _ F _ ha
    (swirl_continuous ha _ _ _) (swirl_limited ha ht.1 ht.2.1 ω') ht.2.2.2 hi
    (swirl_price ha ht.1 β β ω ω')
  refine ⟨G,_,ht,⟨ht.1,ht.2.1,hw,hg⟩,hr,he,hd,?_⟩
  have h₁ := rapid_weight ha hc.2.2.2.2.1 hc.2.2.1 ht (by rw [hc.1,hc.2.1]; exact hb)
  change β*F.weighted ≤ 2*c.diameterSq/gainFloor c.R c.Q B.Θ at h₁
  rw [Cell.diameterSq,hc.1,hc.2.1,le_div_iff₀ (gain_floor_pos _ _ B.guide)] at h₁
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,div_mul_eq_mul_div,
    eq_div_iff (sq_pos_of_pos c.layer).ne'] at hp
  rw [sq_abs,weight,sub_self]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (ω-ω')),
    congrArg (β*gainFloor B.R B.Q B.Θ * ·) hp]

variable (hp : Pair B F G k θ e β ω ω' C)

include hp in
theorem Pair.distance (hb : 0 < β) :
    β*gainFloor B.R B.Q B.Θ*c.a^2*F.distance G^2 ≤ (B.R^2+B.Q^2)* |ω-ω'|^2 :=
  (mul_le_mul_of_nonneg_left hp.gap (weight_pos B c hb).le).trans hp.cost

include hp in
theorem Pair.nonneg : 0 ≤ C := by linarith only [sq_nonneg (F.distance G),hp.gap]

include hp in
theorem Pair.small (hb : 0 < β) :
    min 1 C ≤ allowance B*(min 1 (ratio c β ω ω'))^2 := by
  rcases le_total 1 (ratio c β ω ω') with hr | hr
  · rw [min_eq_left hr,one_pow,mul_one]
    exact (min_le_left _ _).trans (allowance_one B)
  rw [min_eq_right hr]
  have hw := weight_pos B c hb
  have ha := c.layer
  have hg := gain_floor_pos B.R B.Q B.guide
  have hi : weight B c β*((B.R^2+B.Q^2)/gainFloor B.R B.Q B.Θ * (ratio c β ω ω')^2) =
      (B.R^2+B.Q^2)* |ω-ω'|^2 := by
    unfold weight ratio
    rw [div_pow,mul_pow c.a,sq_sqrt hb.le]
    field_simp
  have hn := le_of_mul_le_mul_left (hp.cost.trans_eq hi.symm) hw
  unfold allowance
  rw [add_mul,one_mul]
  linarith only [hn,sq_nonneg (ratio c β ω ω'),min_le_right (1:ℝ) C,hp.nonneg]

end Fusion.Geometry.Beam
