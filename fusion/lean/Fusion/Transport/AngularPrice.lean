module

public import Fusion.Transport.AngularFilter

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

def edgeCost (s₀ : ℝ) := 1+2/s₀

def centerCost (B : FlightBox) (m₀ s₀ : ℝ) := π/m₀+4*B.R/s₀^2

def unitCost (B : FlightBox) (m₀ s₀ : ℝ) :=
  1+edgeCost s₀+4*centerCost B m₀ s₀+edgeCost s₀*B.R

theorem edge_cost_pos (hs : 0 < s₀) : 0 < edgeCost s₀ := by unfold edgeCost; positivity

theorem center_cost_pos (B : FlightBox) (hm : 0 < m₀) (hs : 0 < s₀) :
    0 < centerCost B m₀ s₀ := by
  have := B.span
  unfold centerCost
  positivity

theorem unit_cost_one (B : FlightBox) (hm : 0 < m₀) (hs : 0 < s₀) :
    1 ≤ unitCost B m₀ s₀ := by
  have he := edge_cost_pos hs
  have hc := center_cost_pos B hm hs
  have hr := B.span
  unfold unitCost
  linarith only [he,hc,mul_pos he hr]

theorem Track.fold_price (h : Track B S k e r m₀ s₀) (hp : 0 < p) :
    ∃ U : ℝ → ℝ, Tariff S (track B S k e r) p (√p) (edgeCost s₀) (centerCost B m₀ s₀) U := by
  let q := track B S k e r
  let U := fun x => -arctan (√p*deriv q x)/m₀
  have hq : ContDiff ℝ 1 (deriv q) := deriv_smooth (track_smooth B S k e r)
  have hc : ContDiff ℝ 1 U :=
    (contDiff_arctan.comp (contDiff_const.mul hq)).neg.div_const m₀
  have hm := h.tilt
  have hs := h.level
  refine ⟨U,hp,sqrt_pos_of_pos hp,(edge_cost_pos hs).le,(center_cost_pos B hm hs).le,hc,?_⟩
  intro x hx
  have hh : HasDerivAt U
      (-(1/(1+(√p*deriv q x)^2)*(√p*deriv (deriv q) x))/m₀) x :=
    (((Real.hasDerivAt_arctan _).comp x
      (((hq.differentiable one_ne_zero x).hasDerivAt).const_mul (√p))).neg.div_const m₀)
  obtain ⟨hl,hu⟩ := Real.arctan_mem_Ioo (√p*deriv q x)
  refine ⟨?_,?_,?_⟩
  · have hb := B.span
    unfold U centerCost
    rw [abs_div,abs_of_pos hm,abs_neg]
    refine le_add_of_le_of_nonneg (div_le_div_of_nonneg_right ?_ hm.le) (by positivity)
    rw [abs_le]
    constructor <;> linarith only [hl,hu,Real.pi_pos]
  · have hz : deriv (deriv q) x ≤ -m₀ := (h.shape x hx).1.2
    rw [hh.deriv,mul_pow,sq_sqrt hp.le,central]
    change √p*(1/(1+p*deriv q x^2)) ≤ _
    rw [le_div_iff₀ hm]
    have he := mul_le_mul_of_nonneg_left hz (show 0 ≤ √p/(1+p*deriv q x^2) by positivity)
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  · change √p*|edge p (deriv q x)| ≤ _
    rw [edge,abs_div,abs_of_pos (by positivity : 0 < 1+p*deriv q x^2),← mul_div_assoc]
    refine le_trans ?_ (show 1 ≤ edgeCost s₀ from le_add_of_nonneg_right (by positivity))
    rw [div_le_one (by positivity)]
    have he := sq_nonneg (√p*|deriv q x|-1)
    rw [sub_sq,mul_pow,sq_sqrt hp.le,sq_abs] at he
    linarith only [he,mul_nonneg (sqrt_nonneg p) (abs_nonneg (deriv q x))]

theorem Track.straight_price (h : Track B S k e r m₀ s₀) (hp : 0 < p) (hs : separated S k s₀) :
    ∃ U : ℝ → ℝ, Tariff S (track B S k e r) p p (edgeCost s₀) (centerCost B m₀ s₀) U := by
  have hv := h.level
  have hm := h.tilt
  refine ⟨fun x => 4*x/s₀^2,hp,hp,(edge_cost_pos hv).le,(center_cost_pos B hm hv).le,
    (contDiff_const.mul contDiff_id).div_const _,?_⟩
  intro x hx
  let d := deriv (track B S k e r) x
  have hi : s₀/2 ≤ |d| := (h.shape x hx).2 hs
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi 2) hp.le
  rw [sq_abs] at ha
  have ht := mul_le_mul_of_nonneg_left hi (mul_nonneg hp.le (abs_nonneg d))
  rw [mul_assoc p |d| |d|,← sq,sq_abs] at ht
  refine ⟨?_,?_,?_⟩
  · have hn := (S.in_cell (Source.inside_iff.mp hx)).1.trans_eq h.span
    rw [abs_div,abs_of_pos (sq_pos_of_pos hv),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (sq_nonneg _))
  · have hu := (((hasDerivAt_id' x).const_mul 4).div_const (s₀^2)).deriv
    rw [hu]
    change p*central p d ≤ _
    rw [central,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ha]
  · change p*|edge p d| ≤ _
    rw [edge,abs_div,abs_of_pos (by positivity : 0 < 1+p*d^2),← mul_div_assoc]
    refine le_add_of_nonneg_of_le (by norm_num) ?_
    rw [div_le_div_iff₀ (by positivity) hv]
    linarith only [ht]

end Angular

end Fusion.Transport
