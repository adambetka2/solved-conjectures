module

public import Fusion.Geometry.PlateCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}

theorem plate_step (hj : j ∈ Icc O.lo O.hi) (hx : x ∈ O.extent) (hy : y ∈ O.extent)
    (hxy : x ≤ y) :
    O.H.R*(y-x) ≤ O.plate j y-O.plate j x ∧ O.plate j y-O.plate j x ≤ 5*O.H.R*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hs
  · simp
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (O.plate j) hs
    (O.plate_smooth j).continuous.continuousOn ((O.plate_smooth j).differentiable
      (by norm_num)).differentiableOn
  have h := plate_limits hj (show z ∈ O.extent from ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩)
  rw [he] at h
  exact ⟨(le_div_iff₀ (sub_pos.mpr hs)).mp h.1,(div_le_iff₀ (sub_pos.mpr hs)).mp h.2⟩

theorem plate_strict (hj : j ∈ Icc O.lo O.hi) : StrictMonoOn (O.plate j) O.extent := by
  intro x hx y hy hs
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos O.H.span (sub_pos.mpr hs))
    (plate_step hj hx hy hs.le).1)

theorem plate_dist (hj : j ∈ Icc O.lo O.hi) (hx : x ∈ O.extent) (hy : y ∈ O.extent) :
    |x-y| ≤ |O.plate j x-O.plate j y|/O.H.R := by
  rw [le_div_iff₀ O.H.span,mul_comm]
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (O.plate j x)]
    exact (plate_step hj hx hy h).1.trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (plate_step hj hy hx h).1.trans (le_abs_self _)

theorem plate_rest (O : Optic) (j x y : ℝ) :
    |O.plate j y-O.plate j x-deriv (O.plate j) x*(y-x)| ≤ (y-x)^2 := by
  by_cases h : x = y
  · simp [h]
  have hc := O.plate_smooth j
  obtain ⟨z,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) h
    (by norm_num; exact hc.contDiffOn : ContDiffOn ℝ ((1:ℕ)+1) (O.plate j) (uIcc x y))
  have hf : ContDiffAt ℝ (↑(1:ℕ)) (O.plate j) x := (hc.of_le (by norm_num)).contDiffAt
  rw [taylorWithinEval_succ,taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h) hf left_mem_uIcc,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one,(O.plate_second j z).deriv] at he
  norm_num [smul_eq_mul,Nat.factorial] at he
  have hl := mul_le_mul_of_nonneg_right (neg_one_le_cos (2*O.k*O.plateSum z)) (sq_nonneg (y-x))
  have hu := mul_le_mul_of_nonneg_right (cos_le_one (2*O.k*O.plateSum z)) (sq_nonneg (y-x))
  rw [abs_le]
  constructor <;> linarith only [he,hl,hu,sq_nonneg (y-x)]

end Fusion.Geometry.Optic
