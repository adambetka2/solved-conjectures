module

public import WeakMitter.Adjoint
public import WeakMitter.Transverse

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set

theorem EulerWeight.scale_bound {g : Field n} {a : ℝ} {s : Block n} (hg : Smooth g)
    (hw : EulerWeight s a g) {d : ℕ} (hd : 1 ≤ d) (ha : a ≤ d) (x : Point n)
    {R : ℝ} (hr : 1 ≤ R) : |g (scale s R x)| ≤ |g x| * R^d := by
  let f := fun t => g (scale s t x)
  let H := fun t => (f t / t^d)^2
  let D := fun t => 2 * (f t / t^d) * ((a - d) * f t / (t * t^d))
  have he (t : ℝ) (ht : 0 < t) : HasDerivAt H (D t) t := by
    have hu := hw (scale s t x)
    rw [radial_scale] at hu
    have hp : t^(d-1) = t^d / t := by
      rw [eq_div_iff ht.ne', ← pow_succ, Nat.sub_add_cancel hd]
    have h₀ : HasDerivAt f (a * f t / t) t := by
      rw [show a * f t / t = dirDeriv (part s x) g (scale s t x) from
        (div_eq_iff ht.ne').mpr (by rw [mul_comm _ t]; exact hu.symm)]
      exact scale_derivative s hg x t
    have h₁ := (h₀.div ((hasDerivAt_id' t).pow d) (pow_ne_zero d ht.ne')).pow 2
    convert h₁ using 1
    unfold D
    simp only [Pi.pow_apply, hp]
    norm_num
    field_simp
    ring_nf
    simp
  have hh : H R ≤ H 1 := by
    rcases hr.eq_or_lt with h | h
    · rw [h]
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope H D h
      (fun t ht => (he t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => he t (zero_lt_one.trans ht.1))
    have ht₀ := zero_lt_one.trans ht.1
    have hD : D t ≤ 0 := by
      have hh : D t = (a - d) * (2 * (f t)^2 / (t * (t^d)^2)) := by
        unfold D
        ring
      rw [hh]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (by positivity)
    rw [ht', div_nonpos_iff] at hD
    rcases hD with hD | hD <;> linarith
  have hR : 0 < R := zero_lt_one.trans_le hr
  have h' := sq_le_sq.mp hh
  simp only [f, abs_div, scale_one, one_pow, div_one, abs_of_pos (pow_pos hR d)] at h'
  exact (div_le_iff₀ (pow_pos hR d)).mp h'

def Growth (s : Block n) (d : ℕ) (g : SmoothFn n) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (R : ℝ), 1 ≤ R → ∀ x : Point n, lengthSq x ≤ 4 →
    |g.val (scale s R x)| ≤ K * R^d

namespace Growth

variable {s : Block n} {d : ℕ} {u v : SmoothFn n}

theorem zero : Growth s d 0 := ⟨0, le_rfl, by intros; simp⟩

theorem of_weight {a : ℝ} (hu : EulerWeight s a u.val) (hd : 1 ≤ d)
    (ha : a ≤ d) : Growth s d u := by
  let T := {x : Point n | lengthSq x ≤ 4}
  have ht : IsCompact T := compact_of_length (isClosed_le sq_smooth.continuous continuous_const)
    4 (fun _ hx => hx)
  have he : (0 : Point n) ∈ T := by simp [T, lengthSq]
  have hg := mem_smoothFn.mp u.property
  obtain ⟨x, _, hm⟩ := ht.exists_isMaxOn ⟨_, he⟩ hg.continuous.abs.continuousOn
  refine ⟨|u.val x|, abs_nonneg _, ?_⟩
  intro R hr y hy
  exact (hu.scale_bound hg hd ha y hr).trans
    (mul_le_mul_of_nonneg_right (hm (show y ∈ T from hy))
      (pow_nonneg (zero_le_one.trans hr) d))

theorem add (hu : Growth s d u) (hv : Growth s d v) : Growth s d (u + v) := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨a + b, add_nonneg ha hb, fun R hr x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu R hr x hx) (hv R hr x hx))

theorem sub (hu : Growth s d u) (hv : Growth s d v) : Growth s d (u - v) := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  refine ⟨a + b, add_nonneg ha hb, fun R hr x hx => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu R hr x hx) (hv R hr x hx))

theorem cylinder (hu : Growth s d u) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (R : ℝ), 1 ≤ R → ∀ x, blockSq s x ≤ 3 * R^2 → blockSq sᶜ x ≤ 1 →
      |u.val x| ≤ K * R^d := by
  obtain ⟨K, hk, hu⟩ := hu
  refine ⟨K, hk, fun R hr x hx hz => ?_⟩
  have hR := zero_lt_one.trans_le hr
  have he : lengthSq (scale s R⁻¹ x) ≤ 4 := by
    have hs := block_other_scale sᶜ R⁻¹ x
    rw [compl_compl] at hs
    rw [← block_total s, block_scale, hs]
    have H := mul_le_mul_of_nonneg_left hx (sq_nonneg R⁻¹)
    have ht : (R⁻¹)^2 * (3 * R^2) = 3 := by field_simp
    linarith
  have H := hu R hr _ he
  rwa [scale_mul, mul_inv_cancel₀ hR.ne', scale_one] at H

end Growth

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem split_growth (T : R.Splitting) (F : Operator n →ₗ[ℝ] SmoothFn n)
    {d : ℕ} (hC : Growth s d (F T.C.val)) (hB : Growth s d (F T.B.val))
    (hQ : Growth s d (F T.Q.val)) (hF : Growth s d (F R.lower.val)) :
    Growth s d (F S.L) := by
  have he : S.L = T.C.val + T.B.val + T.Q.val - R.lower.val :=
    congrArg Subtype.val (eq_sub_of_add_eq T.split)
  rw [he, map_sub, map_add, map_add]
  exact ((hC.add hB).add hQ).sub hF

theorem weight_lower : ⁅R.H, R.lower⁆ = (-2 : ℝ) • R.lower := by
  rw [neg_smul]
  exact R.triple.lie_lie_smul_f ℝ

include R in
theorem adjusted_growth (hS : S.finite) : Growth s 2 (S.adjusted s S.L) := by
  obtain ⟨T⟩ := R.splitting hS
  refine R.split_growth T (S.adjusted s) ?_ ?_ ?_ ?_
  · exact Growth.of_weight (R.adjusted_weight T.hC.2) (by decide) (by norm_num)
  · exact Growth.of_weight (R.adjusted_weight T.hB.1.2) (by decide) (by norm_num)
  · exact Growth.of_weight (R.adjusted_weight T.hQ.2) (by decide) (by norm_num)
  · exact Growth.of_weight (R.adjusted_weight R.weight_lower) (by decide) (by norm_num)

include R in
theorem outward_growth (hS : S.finite) : Growth s 1 (S.outward s S.L) := by
  obtain ⟨T⟩ := R.splitting hS
  refine R.split_growth T (S.outward s) ?_ ?_ ?_ ?_
  · exact Growth.of_weight (R.outward_weight T.hC.2) (by decide) (by norm_num)
  · exact Growth.of_weight (R.outward_weight T.hB.1.2) (by decide) (by norm_num)
  · obtain ⟨_, hg, he⟩ := S.multiplier (R.highest_two hS T.hQ)
    rw [he, S.outward_mul]
    exact Growth.zero
  · exact Growth.of_weight (R.outward_weight R.weight_lower) (by decide) (by norm_num)

end Dilation

end WeakMitter
