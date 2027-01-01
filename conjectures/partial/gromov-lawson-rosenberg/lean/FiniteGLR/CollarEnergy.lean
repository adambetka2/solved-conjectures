module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

def energy (k L : ℝ) (u : ℝ → ℝ) : ℝ :=
  4 * ∫ t in (0 : ℝ)..L, (deriv u t) ^ 2 + k ^ 2 * (u t) ^ 2

def values (k L a x : ℝ) (outerZero : Bool) : Set ℝ :=
  {z | ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ u 0 = x ∧ (outerZero → u L = 0) ∧
    z = energy k L u - a * x ^ 2}

def dirichletCost (k L : ℝ) : ℝ :=
  if k = 0 then 4 / L else 4 * k * coth (k * L)

def freeCost (k L : ℝ) : ℝ := 4 * k * tanh (k * L)

def SharpCosts : Prop :=
  ∀ k L a x : ℝ, 0 ≤ k → 0 < L →
    IsLeast (values k L a x true) ((dirichletCost k L - a) * x ^ 2) ∧
    IsLeast (values k L a x false) ((freeCost k L - a) * x ^ 2)

def TwistedThreshold : Prop :=
  ∀ k : ℝ, 0 ≤ k →
    ((∃ L : ℝ, 0 < L ∧ ∃ z ∈ values k L 2 1 true, z < 0) ↔ k < 1 / 2)

structure Extremal (k L x b : ℝ) (outerZero : Bool) (v w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 v
  slope : ∀ t, HasDerivAt v (w t) t
  ode : ∀ t, HasDerivAt w (k ^ 2 * v t) t
  left : v 0 = x
  right : outerZero → v L = 0
  neumann : outerZero = false → w L = 0
  flux : -4 * w 0 = b * x

variable {k L a x b : ℝ} {d : Bool} {v w : ℝ → ℝ}

theorem Extremal.remainder (h : Extremal k L x b d v w) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hu₀ : u 0 = x) (huL : d → u L = 0) :
    energy k L u - energy k L (u - v) = b * x ^ 2 := by
  let f := fun t => (deriv u t) ^ 2 + k ^ 2 * (u t) ^ 2
  let g := fun t => (deriv (u - v) t) ^ 2 + k ^ 2 * ((u - v) t) ^ 2
  have hc : Continuous f := (hu.continuous_deriv le_rfl |>.pow 2).add
    (continuous_const.mul (hu.continuous.pow 2))
  have hg : Continuous g := ((hu.sub h.smooth).continuous_deriv le_rfl |>.pow 2).add
    (continuous_const.mul ((hu.sub h.smooth).continuous.pow 2))
  let q := fun t => w t * (2 * u t - v t)
  have hq : ∀ t, HasDerivAt q (f t - g t) t := by
    intro t
    have hu' := (hu.differentiable one_ne_zero t).hasDerivAt
    have ht := (h.ode t).mul ((hu'.const_mul 2).sub (h.slope t))
    convert ht using 1
    change (deriv u t) ^ 2 + k ^ 2 * (u t) ^ 2 -
      ((deriv (u - v) t) ^ 2 + k ^ 2 * ((u - v) t) ^ 2) = _
    rw [deriv_sub (hu.differentiable one_ne_zero t) (h.slope t).differentiableAt,
      (h.slope t).deriv, Pi.sub_apply, Pi.sub_apply]
    ring
  have hL : q L = 0 := by
    cases d with
    | false => simp [q, h.neumann rfl]
    | true => simp [q, h.right rfl, huL rfl]
  have hi : (∫ t in (0 : ℝ)..L, f t) - ∫ t in (0 : ℝ)..L, g t = q L - q 0 := by
    rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hq t)
      ((hc.sub hg).intervalIntegrable _ _)
  unfold energy
  rw [← mul_sub, hi, hL]
  change 4 * (0 - w 0 * (2 * u 0 - v 0)) = _
  rw [hu₀, h.left]
  linear_combination x * h.flux

theorem Extremal.minimum (h : Extremal k L x b d v w) (hL : 0 < L) (a : ℝ) :
    IsLeast (values k L a x d) ((b - a) * x ^ 2) := by
  constructor
  · refine ⟨v,h.smooth,h.left,h.right,?_⟩
    have hv := h.remainder h.smooth h.left h.right
    rw [sub_self] at hv
    have hz : energy k L 0 = 0 := by simp [energy]
    rw [hz, sub_zero] at hv
    rw [hv, sub_mul]
  · rintro z ⟨u,hu,hu₀,huL,rfl⟩
    have hn : 0 ≤ energy k L (u - v) := by
      exact mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg hL.le fun t _ => by positivity)
    rw [sub_mul, ← h.remainder hu hu₀ huL]
    linarith

private theorem linear_profile (hL : 0 < L) (x : ℝ) :
    Extremal 0 L x (dirichletCost 0 L) true (fun t => (x / L) * (L - t))
      (fun _ => -(x / L)) where
  smooth := by fun_prop
  slope t := by
    simpa using (((hasDerivAt_id' t).const_sub L).const_mul (x / L))
  ode t := by simpa using hasDerivAt_const t (-(x / L))
  left := by simp [div_mul_cancel₀ _ hL.ne']
  right := fun _ => by simp
  neumann := by simp
  flux := by simp only [dirichletCost, ↓reduceIte]; ring

private theorem dirichlet_profile (hk : 0 < k) (hL : 0 < L) (x : ℝ) :
    Extremal k L x (dirichletCost k L) true
      (fun t => (x / sinh (k * L)) * sinh (k * (L - t)))
      (fun t => (x / sinh (k * L)) * (cosh (k * (L - t)) * -k)) where
  smooth := by fun_prop
  slope t := by
    simpa using (((((hasDerivAt_id' t).const_sub L).const_mul k).sinh).const_mul
      (x / sinh (k * L)))
  ode t := by
    convert (((((hasDerivAt_id' t).const_sub L).const_mul k).cosh).mul_const (-k)).const_mul
      (x / sinh (k * L)) using 1
    ring
  left := by
    simp [div_mul_cancel₀ _ (sinh_pos_iff.mpr (mul_pos hk hL)).ne']
  right := fun _ => by simp
  neumann := by simp
  flux := by
    simp only [dirichletCost, ite_eq_right hk.ne', coth_eq_cosh_div_sinh, sub_zero]
    ring

private theorem free_profile (k L x : ℝ) :
    Extremal k L x (freeCost k L) false
      (fun t => (x / cosh (k * L)) * cosh (k * (L - t)))
      (fun t => (x / cosh (k * L)) * (sinh (k * (L - t)) * -k)) where
  smooth := by fun_prop
  slope t := by
    simpa using (((((hasDerivAt_id' t).const_sub L).const_mul k).cosh).const_mul
      (x / cosh (k * L)))
  ode t := by
    convert (((((hasDerivAt_id' t).const_sub L).const_mul k).sinh).mul_const (-k)).const_mul
      (x / cosh (k * L)) using 1
    ring
  left := by simp [div_mul_cancel₀ _ (cosh_pos (k * L)).ne']
  right := by simp
  neumann := fun _ => by simp
  flux := by
    simp only [freeCost, tanh_eq_sinh_div_cosh, sub_zero]
    ring

theorem sharp_costs : SharpCosts := by
  intro k L a x hk hL
  refine ⟨?_,(free_profile k L x).minimum hL a⟩
  rcases hk.eq_or_lt with rfl | hk
  · exact (linear_profile hL x).minimum hL a
  · exact (dirichlet_profile hk hL x).minimum hL a

theorem negative_iff (hk : 0 ≤ k) (hL : 0 < L) (a : ℝ) :
    (∃ z ∈ values k L a 1 true, z < 0) ↔ dirichletCost k L < a := by
  have h := (sharp_costs k L a 1 hk hL).1
  rw [one_pow, mul_one] at h
  exact ⟨fun ⟨_, hz, hn⟩ => sub_neg.mp ((h.2 hz).trans_lt hn),
    fun hn => ⟨_,h.1,sub_neg.mpr hn⟩⟩

theorem untwisted_criterion (hL : 0 < L) (a : ℝ) :
    (∃ z ∈ values 0 L a 1 true, z < 0) ↔ 4 < a * L := by
  rw [negative_iff le_rfl hL, dirichletCost, ite_eq_left rfl, div_lt_iff₀ hL]

theorem twisted_criterion (hk : 0 < k) (hL : 0 < L) (a : ℝ) :
    (∃ z ∈ values k L a 1 true, z < 0) ↔ (a + 4 * k) < (a - 4 * k) * exp (2 * k * L) := by
  have hs := sinh_pos_iff.mpr (mul_pos hk hL)
  rw [negative_iff hk.le hL, dirichletCost, ite_eq_right hk.ne', coth_eq_cosh_div_sinh,
    ← mul_div_assoc, div_lt_iff₀ hs, sinh_eq, cosh_eq,
    show 2 * k * L = k * L + k * L by ring, exp_add]
  rw [← mul_lt_mul_iff_left₀ (exp_pos (k * L))]
  have hh : exp (-(k * L)) * exp (k * L) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  constructor <;> intro h
  · linarith only [h, congrArg (· * (a + 4 * k)) hh]
  · linarith only [h, congrArg (· * (a + 4 * k)) hh]

theorem half_lower_bound (hk : 1 / 2 ≤ k) (hL : 0 < L)
    {z : ℝ} (hz : z ∈ values k L 2 1 true) : 0 < z := by
  have hp : 0 < k := by linarith
  apply lt_of_lt_of_le _ ((sharp_costs k L 2 1 hp.le hL).1.2 hz)
  rw [one_pow, mul_one, sub_pos, dirichletCost, ite_eq_right hp.ne']
  nlinarith [coth_gt_one (mul_pos hp hL)]

theorem some_length_iff (hk : 0 ≤ k) (a : ℝ) :
    (∃ L : ℝ, 0 < L ∧ ∃ z ∈ values k L a 1 true, z < 0) ↔ 4 * k < a := by
  constructor
  · rintro ⟨L,hL,h⟩
    have hn := (negative_iff hk hL a).mp h
    rcases hk.eq_or_lt with rfl | hk
    · rw [dirichletCost, ite_eq_left rfl] at hn
      rw [mul_zero]
      exact lt_trans (by positivity) hn
    · rw [dirichletCost, ite_eq_right hk.ne'] at hn
      nlinarith [coth_gt_one (mul_pos hk hL)]
  · intro ht
    have ha : 0 < a := lt_of_le_of_lt (by positivity) ht
    rcases hk.eq_or_lt with rfl | hk
    · have hL : 0 < 4 / a + 1 := by positivity
      refine ⟨_,hL,(untwisted_criterion hL a).mpr ?_⟩
      rw [mul_add, mul_div_cancel₀ _ ha.ne', mul_one]
      exact lt_add_of_pos_right _ ha
    have hc : 0 < a - 4 * k := sub_pos.mpr ht
    let r := (a + 4 * k) / (a - 4 * k)
    have hr : 1 < r := (lt_div_iff₀ hc).mpr (by linarith)
    let L := r / (2 * k)
    have hL : 0 < L := div_pos (by linarith) (by positivity)
    refine ⟨L, hL, (twisted_criterion hk hL a).mpr ?_⟩
    rw [← div_lt_iff₀' hc, show 2 * k * L = r from mul_div_cancel₀ _ (by positivity)]
    exact lt_of_lt_of_le (lt_add_one r) (add_one_le_exp r)

theorem twisted_threshold : TwistedThreshold := by
  intro k hk
  rw [some_length_iff hk]
  constructor <;> intro h <;> linarith

theorem half_free_negative (hL : 0 < L) :
    ∃ z ∈ values (1 / 2) L 2 1 false, z < 0 := by
  refine ⟨_,(sharp_costs (1 / 2) L 2 1 (by norm_num) hL).2.1,?_⟩
  rw [one_pow, mul_one, sub_neg, freeCost]
  linarith [tanh_lt_one (1 / 2 * L)]

theorem order_three_test :
    ∃ L : ℝ, 0 < L ∧ ∃ z ∈ values (1 / 3) L 2 1 true, z < 0 :=
  (twisted_threshold _ (by norm_num)).mpr (by norm_num)

end FiniteGLR.Collar
end
