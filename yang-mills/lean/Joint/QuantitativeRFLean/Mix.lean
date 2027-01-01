import Sweep
import Assembly

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Baths
variable (A : Baths I H)

def Conditional (c : I → I → ℝ) :=
  ∀ i j, i ≠ j → ∀ x : H, ∃ z : H, A.Q i z = A.Q i x ∧ A.Q j z = A.Q j x ∧
    ‖A.P i (A.P j z)‖ ≤ c i j * ‖A.P j z‖

theorem ptest (i : I) (x : H) : ⟪x,A.P i x⟫ = ‖A.P i x‖^2 := by
  have he := A.split i x
  conv_lhs => rw [P,inner_sub_right,A.test,real_inner_self_eq_norm_sq]
  linarith

theorem res (i : I) (x : H) : x - A.P i x = A.Q i x := by simp [P]

theorem local_coercivity {i j : I} {z : H} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖A.P i (A.P j z)‖ ≤ r * ‖A.P j z‖) :
    (1-r)*‖z‖^2 ≤ ‖A.Q i z‖^2+‖A.Q j z‖^2 := by
  have h1 : ⟪A.P i z,A.P j z⟫ ≤ r*‖A.P i z‖*‖A.P j z‖ := by
    have hh := (real_inner_le_norm (A.P i z) (A.P i (A.P j z))).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    rw [← A.move,show A.P i (A.P i z) = A.P i z by
      conv_lhs => rw [P,A.reset,sub_zero]] at hh
    linarith only [hh]
  simpa only [A.res] using Assembly.pair z _ _ (A.ptest i z) (A.ptest j z) hr h1

theorem pair_of_conditional {c : I → I → ℝ} (hc : A.Conditional c) (hn : ∀ i j, 0 ≤ c i j)
    (hu : ∀ i j, c i j ≤ 1) (i j : I) (x : H) :
    -(c i j)*(‖A.Q i x‖^2+‖A.Q j x‖^2)/2 ≤ ⟪A.Q i x,A.Q j x⟫ := by
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq]
    have := hn i i
    nlinarith [mul_nonneg this (sq_nonneg ‖A.Q i x‖)]
  obtain ⟨z,hi,hj,h⟩ := hc i j hij x
  have hp := A.local_coercivity (hn _ _) h
  have hh := sq_nonneg ‖(1-c i j) • z - (A.Q i z + A.Q j z)‖
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    norm_add_sq_real,real_inner_smul_left,inner_add_right,A.test,A.test] at hh
  rw [← hi,← hj]
  linarith only [hh,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr (hu i j))]

theorem complementary {i j : I} {z : H} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖A.P i (A.P j z)‖ ≤ r * ‖A.P j z‖) :
    ‖A.Q j (A.Q i (A.P j z))‖ ≤ r * ‖A.Q i (A.P j z)‖ := by
  let u := A.P j z
  let v := A.P i u
  change ‖v‖ ≤ r * ‖u‖ at h
  have hu : A.Q j u = 0 := A.reset j z
  have ht : A.P j u = u := by rw [P,hu,sub_zero]
  have he : A.Q j (A.Q i u) = -A.Q j v := by
    rw [← A.res i,map_sub,hu,zero_sub]
  change ‖A.Q j (A.Q i u)‖ ≤ _
  rw [he,norm_neg]
  by_cases hz : u = 0
  · have hv : v = 0 := by simp [v,hz,P]
    rw [hv,map_zero,norm_zero]
    positivity
  have hf : ‖v‖^2 ≤ ‖u‖*‖A.P j v‖ := by
    have hh := real_inner_le_norm u (A.P j v)
    rwa [← A.move,ht,show ⟪u,v⟫ = ‖v‖^2 from A.ptest i u] at hh
  have hx := pow_le_pow_left₀ (sq_nonneg _) hf 2
  rw [mul_pow] at hx
  have hi : ‖v‖^2 + ‖A.Q i u‖^2 = ‖u‖^2 := A.split i u
  have hj := A.split j v
  have hb : (‖u‖^2)*(‖A.Q j v‖^2) ≤ (‖v‖^2)*(‖A.Q i u‖^2) := by
    linarith only [hx,congrArg (fun t => ‖u‖^2*t) hj,congrArg (fun t => ‖v‖^2*t) hi]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at h2
  have h3 : ‖A.Q j v‖^2 ≤ (r*‖A.Q i u‖)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
    rw [mul_pow]
    linarith only [hb,mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖A.Q i u‖)]
  change ‖A.Q j v‖ ≤ r*‖A.Q i u‖
  nlinarith only [h3,mul_nonneg hr (norm_nonneg (A.Q i u))]

def Mix (c : I → I → ℝ) :=
  ∀ i j, i ≠ j → ∀ x : H,
    ‖A.Q j (A.Q i (A.P j x))‖ ≤ c i j * ‖A.Q i (A.P j x)‖

theorem conditional_mix {c : I → I → ℝ} (hc : A.Conditional c)
    (hn : ∀ i j, 0 ≤ c i j) : A.Mix c := by
  intro i j hij x
  obtain ⟨z,hi,hj,h⟩ := hc i j hij x
  have he : A.Q i (A.P j x) = A.Q i (A.P j z) := by
    rw [P,P,map_sub,map_sub,hj,hi]
  rw [he]
  exact A.complementary (hn i j) h

theorem residual_pair {c : I → I → ℝ} (hc : A.Mix c) (hn : ∀ i j, 0 ≤ c i j)
    (i j : I) (x : H) :
    -(c i j)*‖A.Q i x‖*‖A.Q j x‖ ≤ ⟪A.Q i x,A.Q j x⟫ := by
  have hp := hn i j
  by_cases hij : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq]
    linarith only [mul_nonneg hp (sq_nonneg ‖A.Q i x‖),sq_nonneg ‖A.Q i x‖]
  let u := A.Q i x
  let v := A.Q j x
  let b := A.Q i v
  let w := A.Q i (A.P j x)
  have he : w = u-b := by unfold w u b v; rw [P,map_sub]
  have hw : ‖w‖ ≤ ‖u‖+‖b‖ := by rw [he]; exact norm_sub_le _ _
  have hid : ⟪u,b⟫ = ⟪u,v⟫ := by
    unfold u b
    rw [← A.adj,A.idem]
  have hf : ⟪A.Q j w,v⟫ = ⟪u,v⟫-‖b‖^2 := by
    have hh : ⟪A.Q j w,v⟫ = ⟪w,v⟫ := by unfold v; rw [A.form]
    rw [hh,he,inner_sub_left,real_inner_comm v b]
    unfold b
    rw [A.test]
  change -(c i j)*‖u‖*‖v‖ ≤ ⟪u,v⟫
  rcases le_total ‖b‖ (c i j*‖v‖) with h|h
  · have hh := (abs_le.mp (abs_real_inner_le_norm u b)).1
    rw [hid] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h (norm_nonneg u)]
  · have ht := (abs_le.mp (abs_real_inner_le_norm (A.Q j w) v)).1
    rw [hf] at ht
    have hh : ‖A.Q j w‖ ≤ c i j*(‖u‖+‖b‖) :=
      (hc i j hij x).trans (mul_le_mul_of_nonneg_left hw hp)
    linarith only [ht,mul_le_mul_of_nonneg_right hh (norm_nonneg v),
      mul_le_mul_of_nonneg_right h (norm_nonneg b)]

theorem pair_bound {c : I → I → ℝ} (hc : A.Mix c) (hn : ∀ i j, 0 ≤ c i j)
    (_hu : ∀ i j, c i j ≤ 1) (i j : I) (x : H) :
    -(c i j)*(‖A.Q i x‖^2+‖A.Q j x‖^2)/2 ≤ ⟪A.Q i x,A.Q j x⟫ := by
  linarith only [A.residual_pair hc hn i j x,
    mul_nonneg (hn i j) (sq_nonneg (‖A.Q i x‖-‖A.Q j x‖))]

theorem mixed_influence {c : I → I → ℝ} (hc : A.Mix c)
    (hn : ∀ i j, 0 ≤ c i j) : A.Influence c := by
  intro i j x
  by_cases hij : i = j
  · subst j
    rw [A.reset,norm_zero]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (hn i i) (norm_nonneg _))
  let w := A.Q i (A.P j x)
  change ‖w‖ ≤ _
  by_cases hw : w = 0
  · rw [hw,norm_zero]
    exact add_nonneg (norm_nonneg _) (mul_nonneg (hn _ _) (norm_nonneg _))
  have hid : ⟪w,A.Q i x⟫ = ‖w‖^2 + ⟪A.Q j w,A.Q j x⟫ := by
    rw [A.form j]
    have hx : ⟪w,A.Q i x⟫ = ⟪w,x⟫ := by
      rw [← A.adj,show A.Q i w = w from A.idem _ _]
    rw [hx,← show ⟪A.P j x,w⟫ = ‖w‖^2 from A.test _ _,real_inner_comm w (A.P j x),
      P,inner_sub_right,sub_add_cancel]
  have h1 := real_inner_le_norm w (A.Q i x)
  have h2 := (abs_real_inner_le_norm (A.Q j w) (A.Q j x)).trans
    (mul_le_mul_of_nonneg_right (hc i j hij x) (norm_nonneg _))
  change |⟪A.Q j w,A.Q j x⟫| ≤ c i j * ‖w‖ * ‖A.Q j x‖ at h2
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  linarith only [hid,h1,(abs_le.mp h2).1]

variable [Fintype I]

theorem weak_interaction [CompleteSpace H] (center : A.Centered)
    {c : I → I → ℝ} (hc : A.Mix c) (hn : ∀ i j, 0 ≤ c i j)
    (hu : ∀ i j, c i j ≤ 1) (hs : ∀ i j, c i j = c j i)
    {d : ℝ} (hd : d < 1) (row : ∀ i, ∑ j, c i j ≤ d) : A.Gap (1-d) := by
  classical
  apply A.coerce center (sub_pos.mpr hd)
  intro x
  let f := fun i j => c i j*‖A.Q i x‖^2
  have hr : ∑ i, ∑ j, f i j ≤ d*A.energy x := by
    unfold f energy
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  have he (i j) : (if i=j then ‖A.Q i x‖^2 else 0) - (f i j+f j i)/2 ≤
      ⟪A.Q i x,A.Q j x⟫ := by
    unfold f
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
      have := hn i i
      exact sub_le_self _ (by positivity)
    rw [ite_eq_right h,hs j i]
    linarith only [A.pair_bound hc hn hu i j x]
  rw [A.square]
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j)
  simp_rw [sum_sub_distrib,← sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => f j i)]
  simp only [sum_ite_eq,mem_univ,ite_true]
  unfold energy at *
  linarith only [hr]

end Baths
end QRF

#print axioms QRF.Baths.ptest
#print axioms QRF.Baths.res
#print axioms QRF.Baths.local_coercivity
#print axioms QRF.Baths.pair_of_conditional
#print axioms QRF.Baths.complementary
#print axioms QRF.Baths.conditional_mix
#print axioms QRF.Baths.residual_pair
#print axioms QRF.Baths.pair_bound
#print axioms QRF.Baths.mixed_influence
#print axioms QRF.Baths.weak_interaction
