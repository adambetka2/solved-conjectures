module

public import FiniteGLR.Cylinder

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

def pureWave (p : ℝ) (v : ℝ → ℝ) : Field := fun t θ => v t * wave p θ

variable {v : ℝ → ℝ} {k L : ℝ} {b : Bool}

theorem radial_wave (p : ℝ) (hv : ContDiff ℝ 1 v) (t θ : ℝ) :
    radial (pureWave p v) t θ = ↑(deriv v t) * wave p θ :=
  (((hv.differentiable one_ne_zero t).hasDerivAt.ofReal_comp).mul_const _).deriv

theorem angular_wave (p : ℝ) (v : ℝ → ℝ) (t θ : ℝ) :
    angular (pureWave p v) t θ = ↑(v t) * (↑p * Complex.I * wave p θ) :=
  ((wave_derivative p θ).const_mul _).deriv

theorem wave_smooth (p : ℝ) : ContDiff ℝ 1 (wave p) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun θ => (wave_derivative p θ).differentiableAt,?_⟩
  rw [show deriv (wave p) = fun θ => ↑p * Complex.I * wave p θ from
    funext fun θ => (wave_derivative p θ).deriv]
  exact continuous_const.mul (continuous_wave _)

theorem wave_section (p : ℝ) (hv : ContDiff ℝ 1 v) : Section (wave p turn) (pureWave p v) := by
  have hc := hv.continuous
  have hd := hv.continuous_deriv le_rfl
  constructor
  · simp only [Function.uncurry_def, pureWave]
    fun_prop
  · simp only [Function.uncurry_def, radial_wave p hv]
    fun_prop
  · simp only [Function.uncurry_def, angular_wave]
    fun_prop
  · exact fun θ => (Complex.ofRealCLM.contDiff.comp hv).mul contDiff_const
  · exact fun t => contDiff_const.mul (wave_smooth p)
  · intro t
    rw [pureWave, pureWave, wave_zero, mul_one, mul_comm]

theorem wave_mass (p : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    mass (pureWave p v t) = turn * (v t) ^ 2 := by
  simp [mass, pureWave, Complex.norm_real, intervalIntegral.integral_const]

theorem wave_normal (p L : ℝ) (hv : ContDiff ℝ 1 v) :
    normal L (pureWave p v) = energy |p| L v * turn := by
  have he (t : ℝ) : slice (pureWave p v) t =
      ((deriv v t) ^ 2 + |p| ^ 2 * (v t) ^ 2) * turn := by
    simp [slice, radial_wave p hv, angular_wave, Complex.norm_real, mul_pow,
      intervalIntegral.integral_const]
    ring
  change 4 * (∫ t in (0 : ℝ)..L, slice (pureWave p v) t) = _
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const, energy, mul_assoc]

theorem achieves (p a : ℝ) (b c : Bool) (hL : 0 < L)
    (hc : c → (∫ θ in (0 : ℝ)..turn, wave p θ) = 0) :
    (cost |p| L b - a) * turn ∈ cylinderValues (wave p turn) L a b c := by
  obtain ⟨v,hv,hv₀,hvb,he⟩ := (least_cost (abs_nonneg p) hL 1 b).1
  simp only [one_pow, mul_one, sub_zero] at he
  refine ⟨pureWave p v, wave_section p hv, ?_, ?_, ?_, ?_⟩
  · rw [wave_mass, hv₀, one_pow, mul_one]
  · intro h θ
    simp [pureWave, hvb h]
  · intro h
    simpa [pureWave, hv₀] using hc h
  · rw [wave_normal p L hv, wave_mass, hv₀, ← he]
    ring

theorem cylinder_costs : CylinderCosts := by
  intro q L a b hL
  constructor
  · have h := achieves (q + ↑(-round q)) a b false hL (by simp)
    rw [wave_shift, Int.cast_neg, ← sub_eq_add_neg] at h
    exact h
  · rintro _ ⟨u,hu,hm,hb,_,rfl⟩
    have h := hu.normal_lower (show 0 ≤ gap q from abs_nonneg _) hL hb fun m => Or.inl (gap_le q m)
    rw [hm] at h
    rw [sub_mul, hm]
    exact sub_le_sub h le_rfl

theorem projected_costs : ProjectedCosts := by
  intro L a b hL
  constructor
  · have h := achieves (1 : ℤ) a b true hL fun _ => wave_mean one_ne_zero
    rw [wave_int, Int.cast_one, abs_one] at h
    exact h
  · rintro _ ⟨u,hu,hm,hb,hc,rfl⟩
    have h := hu.projected_lower hL hb (hc rfl)
    rw [hm] at h
    rw [sub_mul, hm]
    exact sub_le_sub h le_rfl

theorem negative_wave_iff (q : ℝ) (hL : 0 < L) (a : ℝ) :
    (∃ z ∈ cylinderValues (wave q turn) L a true false, z < 0) ↔ dirichletCost (gap q) L < a := by
  have hh := cylinder_costs q L a true hL
  have he : (cost (gap q) L true - a) * turn < 0 ↔ dirichletCost (gap q) L < a := by
    rw [← zero_mul turn, mul_lt_mul_iff_left₀ turn_pos, sub_neg, cost, ite_eq_left rfl]
  exact ⟨fun ⟨_,hz,h⟩ => he.mp ((hh.2 hz).trans_lt h), fun h => ⟨_,hh.1,he.mpr h⟩⟩

theorem twist_criterion : TwistCriterion := by
  intro z hz
  obtain ⟨q,rfl⟩ := wave_full hz
  rw [← gap_lt, ← twisted_threshold _ (show 0 ≤ gap q from abs_nonneg _)]
  constructor <;> rintro ⟨L,hL,h⟩ <;> refine ⟨L,hL,?_⟩
  · exact (negative_iff (abs_nonneg _) hL 2).mpr ((negative_wave_iff q hL 2).mp h)
  · exact (negative_wave_iff q hL 2).mpr ((negative_iff (abs_nonneg _) hL 2).mp h)

theorem projected_positive (hL : 0 < L) {z : ℝ} (hz : z ∈ cylinderValues 1 L 2 true true) :
    2 * turn < z := by
  refine lt_of_lt_of_le ?_ ((projected_costs L 2 true hL).2 hz)
  apply (mul_lt_mul_iff_left₀ turn_pos).mpr
  rw [cost, ite_eq_left rfl, dirichletCost, ite_eq_right one_ne_zero, one_mul]
  linarith [coth_gt_one hL]

theorem half_free_cylinder (hL : 0 < L) :
    ∃ z ∈ cylinderValues (-1) L 2 false false, z < 0 := by
  have h := achieves (1 / 2) 2 false false hL (by simp)
  rw [wave_half, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  refine ⟨_,h,?_⟩
  rw [← zero_mul turn, mul_lt_mul_iff_left₀ turn_pos, sub_neg, cost, ite_eq_right (by decide), freeCost]
  linarith [tanh_lt_one (1 / 2 * L)]

end FiniteGLR.Collar
end
