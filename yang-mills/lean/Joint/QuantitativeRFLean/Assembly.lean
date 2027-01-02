import Duality
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF.Assembly

theorem pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x u v : H) (hu : ⟪x,u⟫=‖u‖^2) (hv : ⟪x,v⟫=‖v‖^2)
    {ρ : ℝ} (hr : 0 ≤ ρ) (angle : ⟪u,v⟫ ≤ ρ*‖u‖*‖v‖) :
    (1-ρ)*‖x‖^2 ≤ ‖x-u‖^2 + ‖x-v‖^2 := by
  have he : ‖u+v‖^2 ≤ (1+ρ)*(‖u‖^2+‖v‖^2) := by
    rw [norm_add_sq_real]
    linarith only [angle,mul_nonneg hr (sq_nonneg (‖u‖-‖v‖))]
  have hh : (‖u‖^2+‖v‖^2)^2 ≤ ‖x‖^2*((1+ρ)*(‖u‖^2+‖v‖^2)) := by
    have hc := real_inner_le_norm x (u+v)
    rw [inner_add_right,hu,hv] at hc
    have h1 := pow_le_pow_left₀ (by positivity) hc 2
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have hs : ‖u‖^2+‖v‖^2 ≤ (1+ρ)*‖x‖^2 := by
    rcases (show 0 ≤ ‖u‖^2+‖v‖^2 by positivity).eq_or_lt with h|h
    · rw [← h]; positivity
    · apply le_of_mul_le_mul_right _ h
      linarith only [hh]
  rw [norm_sub_sq_real,norm_sub_sq_real,hu,hv]
  linarith only [hs]

theorem merge {ρ η ξ G V D a : ℝ}
    (hg : 0 ≤ G) (he : 0 ≤ η)
    (pairBound : (1-ρ)*V ≤ a)
    (children : G*a ≤ (1+η)*D+G*ξ*V) :
    G*((1-ρ-ξ)/(1+η))*V ≤ D := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1+η by positivity)
  have heq : G*((1-ρ-ξ)/(1+η))*V*(1+η) = G*((1-ρ-ξ)*V) := by
    have : 0 < 1+η := by positivity
    field_simp
  rw [heq]
  linarith only [children,mul_le_mul_of_nonneg_left pairBound hg]

theorem iterate (G r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (step : ∀ i, G i * r i ≤ G (i+1)) (n : ℕ) :
    G 0 * (∏ i ∈ range n, r i) ≤ G n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (hr n)).trans (step n)

variable {I J : Type*} [Fintype I] [Fintype J]

theorem overlap (w : I → J → ℝ) (d : J → ℝ) {L : ℝ}
    (hd : ∀ j, 0 ≤ d j) (h : ∀ j, ∑ i, w i j ≤ L) :
    ∑ i, ∑ j, w i j*d j ≤ L*∑ j, d j := by
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j _ => by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h j) (hd j)

theorem synthesis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : I → H) (a : I → I → ℝ) (d : I → ℝ) {C : ℝ}
    (nonneg : ∀ i j, 0 ≤ a i j) (sym : ∀ i j, a i j = a j i)
    (bound : ∀ i j, ⟪v i,v j⟫ ≤ a i j*d i*d j)
    (row : ∀ i, ∑ j, a i j ≤ C) :
    ‖∑ i, v i‖^2 ≤ C*∑ i, (d i)^2 := by
  have hi (i j) : ⟪v i,v j⟫ ≤ a i j*(d i)^2/2+a j i*(d j)^2/2 := by
    rw [sym j i]
    linarith only [bound i j,mul_nonneg (nonneg i j) (sq_nonneg (d i-d j))]
  let f := fun i j => a i j*(d i)^2/2
  have half : ∑ i, ∑ j, f i j ≤ C*(∑ i, (d i)^2)/2 := by
    rw [mul_sum,sum_div]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← sum_div,← sum_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (row i)
      (sq_nonneg _)) (by norm_num)
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hi i j) ?_
  change ∑ i, ∑ j, (f i j+f j i) ≤ _
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  linarith only [half]

#print axioms QRF.Assembly.pair
#print axioms QRF.Assembly.merge
#print axioms QRF.Assembly.iterate
#print axioms QRF.Assembly.overlap
#print axioms QRF.Assembly.synthesis
end QRF.Assembly
