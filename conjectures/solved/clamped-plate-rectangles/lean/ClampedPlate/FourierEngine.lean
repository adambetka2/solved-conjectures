module

public import ClampedPlate.Rescaling
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Complex
open scoped BigOperators Topology Real

namespace ClampedPlate

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def cubeFourierCoeff {d : ℕ} (u : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x : Fin d → ℝ,
    (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) * (u x : ℂ)

lemma norm_exp_neg_two_pi_I (k : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
      ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_prod_exp_neg_two_pi_I {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ => norm_exp_neg_two_pi_I (k i) (x i)

lemma continuous_prod_exp_neg_two_pi_I {d : ℕ} (k : Fin d → ℤ) :
    Continuous (fun x : Fin d → ℝ =>
      ∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) := by
  fun_prop

lemma integrable_fourier_integrand {d : ℕ} {Ω : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun Ω u) (k : Fin d → ℤ) :
    Integrable (fun x : Fin d → ℝ =>
      (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) * (u x : ℂ)) := by
  have hcont : Continuous (fun x : Fin d → ℝ =>
      (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) * (u x : ℂ)) :=
    (continuous_prod_exp_neg_two_pi_I k).mul (Complex.continuous_ofReal.comp hu.continuous)
  have hcs : HasCompactSupport (fun x : Fin d → ℝ =>
      (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) * (u x : ℂ)) := by
    have hcs_u : HasCompactSupport (fun x : Fin d → ℝ => (u x : ℂ)) :=
      hu.hasCompactSupport.comp_left Complex.ofReal_zero
    exact hcs_u.mul_left
  exact hcont.integrable_of_hasCompactSupport hcs

lemma hasDerivAt_exp_neg_two_pi_I (m : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ)))
      ((-2 * Real.pi * Complex.I * (m : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (s : ℂ))
      (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
  simpa [mul_comm] using hlin.cexp

lemma cubeFourierCoeff_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d) (k : Fin d → ℤ) :
    cubeFourierCoeff (partialDeriv j u) k =
      (2 * Real.pi * Complex.I * (k j : ℂ)) * cubeFourierCoeff u k := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
      unfold cubeFourierCoeff
      rw [integral_eq_integral_piFinSuccAbove j _ (integrable_fourier_integrand (hu.partialDeriv j) k),
        integral_eq_integral_piFinSuccAbove j _ (integrable_fourier_integrand hu k),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      let c_y : ℂ := ∏ r : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * (k (j.succAbove r) : ℂ) * (y r : ℂ))
      have hprod_split : ∀ t : ℝ,
          (∏ i : Fin (n + 1),
            Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) *
              (j.insertNth (α := fun _ => ℝ) t y i : ℂ))) =
          c_y * Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) := by
        intro t
        rw [Fin.prod_univ_succAbove _ j]
        simp [c_y, mul_comm]
      simp_rw [hprod_split, mul_assoc, integral_const_mul]
      have hslice_cs : ∀ {w : (Fin (n + 1) → ℝ) → ℝ}, IsTestFun (unitCube (n + 1)) w →
          HasCompactSupport (fun t : ℝ => (w (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) := by
        intro w hw
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) ?_
        intro t ht
        have hw0 : w (j.insertNth (α := fun _ => ℝ) t y) ≠ 0 := by
          intro h0; apply ht; simp [h0]
        have hmem := hw.tsupport_subset (subset_tsupport w hw0)
        rw [unitCube, mem_openBox_iff] at hmem
        have hj := hmem j
        simp only [Fin.insertNth_apply_same] at hj
        exact ⟨le_of_lt hj.1, le_of_lt hj.2⟩
      have hcont_line : Continuous (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
        rw [continuous_pi_iff]
        intro r
        by_cases hr : r = j
        · subst hr
          have : (fun t : ℝ => r.insertNth (α := fun _ => ℝ) t y r) = id := funext fun t => by simp
          rw [this]; exact continuous_id
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
          simpa using continuous_const
      have hcont_exp : Continuous (fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hint1 : Integrable (fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
            (partialDeriv j u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) :=
        (hcont_exp.mul (Complex.continuous_ofReal.comp ((hu.partialDeriv j).continuous.comp hcont_line))).integrable_of_hasCompactSupport
          (hslice_cs (hu.partialDeriv j)).mul_left
      have hint2 : Integrable (fun t : ℝ =>
          ((-2 * Real.pi * Complex.I * (k j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ))) *
            (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) :=
        ((continuous_const.mul hcont_exp).mul (Complex.continuous_ofReal.comp (hu.continuous.comp hcont_line))).integrable_of_hasCompactSupport
          (hslice_cs hu).mul_left
      have hint3 : Integrable (fun t : ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
            (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) :=
        (hcont_exp.mul (Complex.continuous_ofReal.comp (hu.continuous.comp hcont_line))).integrable_of_hasCompactSupport
          (hslice_cs hu).mul_left
      have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := fun t : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)))
        (u' := fun t : ℝ => (-2 * Real.pi * Complex.I * (k j : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)))
        (v := fun t : ℝ => (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ))
        (v' := fun t : ℝ => (partialDeriv j u (j.insertNth (α := fun _ => ℝ) t y) : ℂ))
        (fun t _ => hasDerivAt_exp_neg_two_pi_I (k j) t)
        (fun t _ => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_insertNth hu.differentiable j y t))
        hint1 hint2 hint3
      have harg : ∀ t : ℝ, -2 * ((Real.pi : ℂ) * (Complex.I * ((k j : ℂ) * (t : ℂ)))) =
          -2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (t : ℂ) := fun t => by ring
      simp_rw [harg]
      rw [hibp]
      have hpull : (∫ t : ℝ,
          (-2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
            (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) =
          (-2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) *
            ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
              (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ) := by
        have hpt : ∀ t : ℝ,
            (-2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
              (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ) =
            (-2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) *
              (Complex.exp (-2 * Real.pi * Complex.I * (k j : ℂ) * (t : ℂ)) *
                (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) := fun t => by ring
        simp_rw [hpt]
        exact integral_const_mul _ _
      rw [hpull]
      ring

lemma cubeFourierCoeff_secondPartial {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j ℓ : Fin d) (k : Fin d → ℤ) :
    cubeFourierCoeff (secondPartial j ℓ u) k =
      -(4 * Real.pi ^ 2 * (k j : ℂ) * (k ℓ : ℂ)) * cubeFourierCoeff u k := by
  change cubeFourierCoeff (partialDeriv j (partialDeriv ℓ u)) k = _
  rw [cubeFourierCoeff_partialDeriv (hu.partialDeriv ℓ) j k,
    cubeFourierCoeff_partialDeriv hu ℓ k]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ)) *
        ((2 * (Real.pi : ℂ) * Complex.I * (k ℓ : ℂ)) * cubeFourierCoeff u k)
      = (4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (k j : ℂ) * (k ℓ : ℂ)) * cubeFourierCoeff u k := by ring
    _ = -(4 * (Real.pi : ℂ) ^ 2 * (k j : ℂ) * (k ℓ : ℂ)) * cubeFourierCoeff u k := by rw [hI]; ring

def torusLift {d : ℕ} (u : (Fin d → ℝ) → ℝ) : UnitAddTorus (Fin d) → ℂ :=
  fun t => (u ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ)) t).val) : ℂ)

lemma torusLift_coe_apply {d : ℕ} (u : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, x i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) :
    torusLift u (fun i => (x i : UnitAddCircle)) = (u x : ℂ) := by
  simp only [torusLift, UnitAddTorus.coe_measurableEquivPiIoc_apply]
  congr 2
  ext i
  rw [AddCircle.equivIoc_coe_eq (hx i)]

lemma memLp_torusLift {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : IsTestFun (unitCube d) u) :
    MemLp (torusLift u) 2 (volume : Measure (UnitAddTorus (Fin d))) := by
  have hmeas : Measurable (torusLift u) :=
    (Complex.continuous_ofReal.comp hu.continuous).measurable.comp
      (measurable_subtypeVal.comp
        (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => -(1 / 2 : ℝ))).measurable)
  obtain ⟨C, hC⟩ := hu.continuous.bounded_above_of_compact_support hu.hasCompactSupport
  refine MemLp.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun t => ?_)
  simp only [torusLift, Complex.norm_real, Real.norm_eq_abs]
  exact hC _

lemma mFourierCoeff_torusLift_eq {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusLift u) k = cubeFourierCoeff u k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusLift u) k (fun _ => -(1 / 2 : ℝ))]
  let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
  have hS_meas : MeasurableSet S := by
    have : S = Set.univ.pi (fun _ : Fin d => Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
      ext x; simp [S]
    rw [this]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hcongr :
      ∫ x in S, UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) •
        torusLift u (fun i => (x i : UnitAddCircle)) =
      ∫ x in S,
        (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) * (u x : ℂ) := by
    refine setIntegral_congr_fun hS_meas fun x hx => ?_
    rw [torusLift_coe_apply u hx, smul_eq_mul]
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hcongr]
  unfold cubeFourierCoeff
  rw [← integral_indicator hS_meas]
  congr 1
  ext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx]
    have hnot : x ∉ unitCube d := by
      intro hmem
      apply hx
      intro i
      rw [unitCube, mem_openBox_iff] at hmem
      have hi := hmem i
      exact ⟨hi.1, by linarith [hi.2]⟩
    simp [hu.eq_zero_of_notMem hnot]

lemma hasSum_sq_cubeFourierCoeff {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) :
    HasSum (fun k : Fin d → ℤ => ‖cubeFourierCoeff u k‖ ^ 2) (∫ x : Fin d → ℝ, (u x) ^ 2) := by
  let fL2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := (memLp_torusLift hu).toLp (torusLift u)
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff fL2
  have hcoeff : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff fL2 k = cubeFourierCoeff u k := by
    intro k
    rw [← mFourierCoeff_torusLift_eq hu k]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_torusLift hu).coeFn_toLp] with t ht
    rw [ht]
  have hint : ∫ t : UnitAddTorus (Fin d), ‖fL2 t‖ ^ 2 = ∫ x : Fin d → ℝ, (u x) ^ 2 := by
    have h1 : ∫ t : UnitAddTorus (Fin d), ‖fL2 t‖ ^ 2 = ∫ t : UnitAddTorus (Fin d), ‖torusLift u t‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_torusLift hu).coeFn_toLp] with t ht
      rw [ht]
    rw [h1, UnitAddTorus.integral_preimage (fun t => ‖torusLift u t‖ ^ 2) (fun _ => -(1 / 2 : ℝ))]
    let S : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)}
    have hS_meas : MeasurableSet S := by
      have : S = Set.univ.pi (fun _ : Fin d => Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)) := by
        ext x; simp [S]
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have h2 : ∫ x in S, ‖torusLift u (fun i => (x i : UnitAddCircle))‖ ^ 2 =
        ∫ x in S, (u x) ^ 2 := by
      refine setIntegral_congr_fun hS_meas fun x hx => ?_
      rw [torusLift_coe_apply u hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2, ← integral_indicator hS_meas]
    congr 1
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hnot : x ∉ unitCube d := by
        intro hmem
        apply hx
        intro i
        rw [unitCube, mem_openBox_iff] at hmem
        have hi := hmem i
        exact ⟨hi.1, by linarith [hi.2]⟩
      simp [hu.eq_zero_of_notMem hnot]
  rw [hint] at hparseval
  exact hparseval.congr_fun fun k => by rw [hcoeff k]

lemma hasSum_sq_cubeFourierCoeff_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d) :
    HasSum (fun k : Fin d → ℤ => (4 * Real.pi ^ 2 * (k j : ℝ) ^ 2) * ‖cubeFourierCoeff u k‖ ^ 2)
      (∫ x : Fin d → ℝ, (partialDeriv j u x) ^ 2) := by
  have h := hasSum_sq_cubeFourierCoeff (hu.partialDeriv j)
  refine h.congr_fun fun k => ?_
  rw [cubeFourierCoeff_partialDeriv hu j k, norm_mul, mul_pow]
  congr 1
  have hnorm : ‖(2 : ℂ) * Real.pi * Complex.I * (k j : ℂ)‖ = 2 * Real.pi * |(k j : ℝ)| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  nlinarith [sq_abs (k j : ℝ)]

lemma hasSum_sq_cubeFourierCoeff_secondPartial {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j ℓ : Fin d) :
    HasSum (fun k : Fin d → ℤ =>
        (16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * (k ℓ : ℝ) ^ 2) * ‖cubeFourierCoeff u k‖ ^ 2)
      (∫ x : Fin d → ℝ, (secondPartial j ℓ u x) ^ 2) := by
  have h := hasSum_sq_cubeFourierCoeff (hu.secondPartial j ℓ)
  refine h.congr_fun fun k => ?_
  rw [cubeFourierCoeff_secondPartial hu j ℓ k, norm_mul, mul_pow]
  congr 1
  have hnorm : ‖-((4 : ℂ) * Real.pi ^ 2 * (k j : ℂ) * (k ℓ : ℂ))‖ =
      4 * Real.pi ^ 2 * |(k j : ℝ)| * |(k ℓ : ℝ)| := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have h1 : (|(k j : ℝ)|) ^ 2 = (k j : ℝ) ^ 2 := sq_abs _
  have h2 : (|(k ℓ : ℝ)|) ^ 2 = (k ℓ : ℝ) ^ 2 := sq_abs _
  symm
  calc (4 * Real.pi ^ 2 * |(k j : ℝ)| * |(k ℓ : ℝ)|) ^ 2
      = 16 * Real.pi ^ 4 * (|(k j : ℝ)|) ^ 2 * (|(k ℓ : ℝ)|) ^ 2 := by ring
    _ = 16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * (k ℓ : ℝ) ^ 2 := by rw [h1, h2]

lemma integral_comp_reflect_complex {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℂ) :
    ∫ x, f (reflectMap j x) = ∫ x, f x := by
  have hdiag : (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.mulVecLin (Matrix.diagonal fun i : Fin d => if i = j then (-1 : ℝ) else 1) := by
    ext x i
    by_cases h : i = j <;> simp [reflectMap_apply, h, Matrix.mulVec_diagonal]
  have hdet_val : LinearMap.det (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = -1 := by
    rw [hdiag, Matrix.det_mulVecLin, Matrix.det_diagonal]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdet_ne : LinearMap.det (reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
    rw [hdet_val]; norm_num
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin d → ℝ)) hdet_ne
  rw [hdet_val] at hmap
  simp only [inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  let hhomeo : Homeomorph (Fin d → ℝ) (Fin d → ℝ) :=
    { toFun := reflectMap j
      invFun := reflectMap j
      left_inv := reflectMap_invol j
      right_inv := reflectMap_invol j
      continuous_toFun := (reflectMap j).continuous
      continuous_invFun := (reflectMap j).continuous }
  have hemb : MeasurableEmbedding (⇑(reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) := by
    have hcoe : (⇑(reflectMap j : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) = ⇑hhomeo := funext fun _ => rfl
    rw [hcoe]
    exact hhomeo.measurableEmbedding
  have h1 := hemb.integral_map (μ := (volume : Measure (Fin d → ℝ))) (g := f)
  rw [hmap] at h1
  exact h1.symm

lemma integral_comp_perm_complex {d : ℕ} (σ : Equiv.Perm (Fin d)) (f : (Fin d → ℝ) → ℂ) :
    ∫ x, f (permMap σ x) = ∫ x, f x := by
  have hmp := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ) σ.symm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ) σ.symm : (Fin d → ℝ) → (Fin d → ℝ)) =
      permMap σ := by
    ext x i
    have h1 := MeasurableEquiv.piCongrLeft_apply_apply (e := σ.symm) (β := fun _ : Fin d => ℝ) x (σ i)
    simpa [permMap_apply] using h1
  have h1 := hmp.integral_comp' (g := f)
  rw [heq] at h1
  exact h1

lemma cubeFourierCoeff_reflect {d : ℕ} (j : Fin d) (u : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) :
    cubeFourierCoeff (reflectFun j u) k = cubeFourierCoeff u (Function.update k j (-k j)) := by
  unfold cubeFourierCoeff reflectFun
  rw [← integral_comp_reflect_complex j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [reflectMap_invol j x]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst hi
    simp only [reflectMap_apply, Function.update_self, ↓reduceIte]
    congr 1
    push_cast
    ring
  · simp [reflectMap_apply, hi]

lemma cubeFourierCoeff_even {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (heven : ∀ x, reflectFun j u x = u x) (k : Fin d → ℤ) :
    cubeFourierCoeff u (Function.update k j (-k j)) = cubeFourierCoeff u k := by
  rw [← cubeFourierCoeff_reflect j u k]
  have hfun : reflectFun j u = u := funext heven
  rw [hfun]

lemma cubeFourierCoeff_odd {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hodd : ∀ x, reflectFun j u x = -(u x)) (k : Fin d → ℤ) :
    cubeFourierCoeff u (Function.update k j (-k j)) = -(cubeFourierCoeff u k) := by
  rw [← cubeFourierCoeff_reflect j u k]
  unfold cubeFourierCoeff
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hodd x]
  push_cast
  ring

lemma cubeFourierCoeff_odd_zero {d : ℕ} (j : Fin d) {u : (Fin d → ℝ) → ℝ}
    (hodd : ∀ x, reflectFun j u x = -(u x)) (k : Fin d → ℤ) (hk : k j = 0) :
    cubeFourierCoeff u k = 0 := by
  have h := cubeFourierCoeff_odd j hodd k
  have hupd : Function.update k j (-k j) = k := by
    ext i
    by_cases hi : i = j
    · subst hi; simp [hk]
    · simp [Function.update_of_ne hi]
  rw [hupd] at h
  have h2 : (2 : ℂ) * cubeFourierCoeff u k = 0 := by
    calc (2 : ℂ) * cubeFourierCoeff u k = cubeFourierCoeff u k + cubeFourierCoeff u k := by ring
      _ = cubeFourierCoeff u k + -(cubeFourierCoeff u k) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma cubeFourierCoeff_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (u : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) :
    cubeFourierCoeff (permFun σ u) k = cubeFourierCoeff u (k ∘ σ) := by
  unfold cubeFourierCoeff permFun
  rw [← integral_comp_perm_complex σ⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [permMap_symm σ x]
  congr 1
  rw [← Fintype.prod_equiv σ _ _ fun i => rfl]
  refine Finset.prod_congr rfl fun i _ => ?_
  have harg : permMap σ⁻¹ x (σ i) = x i := by
    simp [permMap_apply]
  rw [harg]
  rfl

lemma sum_cubeFourierCoeff_anti {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin d), permFun σ u x = 0) (k : Fin d → ℤ) :
    ∑ σ : Equiv.Perm (Fin d), cubeFourierCoeff u (k ∘ σ) = 0 := by
  simp_rw [← cubeFourierCoeff_perm]
  unfold cubeFourierCoeff
  rw [← integral_finsetSum _ (fun σ _ => integrable_fourier_integrand (hu.perm σ) k)]
  have hzero : ∀ x : Fin d → ℝ,
      ∑ σ : Equiv.Perm (Fin d),
        (∏ i : Fin d, Complex.exp (-2 * Real.pi * Complex.I * (k i : ℂ) * (x i : ℂ))) *
          (permFun σ u x : ℂ) = 0 := by
    intro x
    rw [← Finset.mul_sum]
    have hs : ∑ σ : Equiv.Perm (Fin d), (permFun σ u x : ℂ) = 0 := by
      rw [← Complex.ofReal_sum, hanti x, Complex.ofReal_zero]
    rw [hs, mul_zero]
  simp_rw [hzero]
  simp

lemma hasSum_boundary_cubeFourierCoeff {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : IsTestFun (unitCube (n + 1)) u) (j : Fin (n + 1)) (k' : Fin n → ℤ) :
    HasSum (fun m : ℤ => ((-1 : ℂ) ^ m) *
      cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')) 0 := by
  let g : ℝ → ℂ := fun t =>
    ∫ y : Fin n → ℝ,
      (∏ r : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (k' r : ℂ) * (y r : ℂ))) *
        (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)
  have hg_zero : ∀ t : ℝ, (t ≤ -(1 / 2 : ℝ) ∨ (1 / 2 : ℝ) ≤ t) → g t = 0 := by
    intro t ht
    have h0 : ∀ y : Fin n → ℝ, u (j.insertNth (α := fun _ => ℝ) t y) = 0 := by
      intro y
      apply hu.eq_zero_of_notMem
      intro hmem
      rw [unitCube, mem_openBox_iff] at hmem
      have hj := hmem j
      simp only [Fin.insertNth_apply_same] at hj
      rcases ht with hle | hge <;> linarith
    simp [g, h0]
  have hg_cont : Continuous g := by
    obtain ⟨M, hM⟩ := hu.continuous.bounded_above_of_compact_support hu.hasCompactSupport
    let bound : (Fin n → ℝ) → ℝ := (unitCube n).indicator (fun _ => M)
    have hbound_int : Integrable bound := by
      have hfin : volume (unitCube n) < ⊤ := by
        have hbox : unitCube n = Set.univ.pi (fun _ : Fin n => Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := rfl
        have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := rfl
        rw [hbox, hvol, Measure.pi_pi]
        refine ENNReal.prod_lt_top fun _ _ => ?_
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      exact integrableOn_const (hs := hfin.ne) |>.integrable_indicator (measurableSet_openBox _)
    refine continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · intro t
      have hcont_line : Continuous (fun y : Fin n → ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
        rw [continuous_pi_iff]
        intro r
        by_cases hr : r = j
        · subst hr
          have : (fun y : Fin n → ℝ => r.insertNth (α := fun _ => ℝ) t y r) = fun _ => t :=
            funext fun y => by simp
          rw [this]; exact continuous_const
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
          have : (fun y : Fin n → ℝ => j.insertNth (α := fun _ => ℝ) t y (j.succAbove s)) = fun y => y s :=
            funext fun y => by simp
          rw [this]; exact continuous_apply s
      exact ((continuous_prod_exp_neg_two_pi_I k').mul
        (Complex.continuous_ofReal.comp (hu.continuous.comp hcont_line))).aestronglyMeasurable
    · intro t
      refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_prod_exp_neg_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hy : y ∈ unitCube n
      · simp only [bound, Set.indicator_of_mem hy]
        simpa [Real.norm_eq_abs] using hM (j.insertNth (α := fun _ => ℝ) t y)
      · simp only [bound, Set.indicator_of_notMem hy]
        have hnot : j.insertNth (α := fun _ => ℝ) t y ∉ unitCube (n + 1) := by
          intro hmem
          apply hy
          rw [unitCube, mem_openBox_iff] at hmem ⊢
          intro s
          simpa using hmem (j.succAbove s)
        rw [hu.eq_zero_of_notMem hnot, abs_zero]
    · refine Filter.Eventually.of_forall fun y => ?_
      have hcont_line : Continuous (fun t : ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
        rw [continuous_pi_iff]
        intro r
        by_cases hr : r = j
        · subst hr
          have : (fun t : ℝ => r.insertNth (α := fun _ => ℝ) t y r) = id := funext fun t => by simp
          rw [this]; exact continuous_id
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
          simpa using continuous_const
      exact continuous_const.mul (Complex.continuous_ofReal.comp (hu.continuous.comp hcont_line))
  have hg_ends : g (-(1 / 2 : ℝ)) = g (-(1 / 2 : ℝ) + 1) := by
    rw [hg_zero _ (Or.inl le_rfl), hg_zero _ (Or.inr (by norm_num))]
  let G : C(UnitAddCircle, ℂ) :=
    ⟨AddCircle.liftIoc (1 : ℝ) (-(1 / 2 : ℝ)) g,
      AddCircle.liftIoc_continuous hg_ends hg_cont.continuousOn⟩
  have hG_coeff : ∀ m : ℤ, AddCircle.fourierCoeff G m =
      cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k') := by
    intro m
    rw [AddCircle.fourierCoeff_eq_intervalIntegral G m (-(1 / 2 : ℝ))]
    have h1 : (1 / (1 : ℝ)) • ∫ t in -(1 / 2 : ℝ)..-(1 / 2 : ℝ) + 1,
        AddCircle.fourier (-m) (t : UnitAddCircle) • G (t : UnitAddCircle) =
        ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t := by
      rw [one_div_one, one_smul, intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) + 1),
        ← integral_indicator measurableSet_Ioc]
      congr 1
      ext t
      by_cases ht : t ∈ Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
      · simp only [Set.indicator_of_mem ht, smul_eq_mul, G, ContinuousMap.coe_mk,
          AddCircle.liftIoc_coe_apply ht, AddCircle.fourier_coe_apply]
        congr 2
        push_cast
        ring
      · simp only [Set.indicator_of_notMem ht]
        have hgt : g t = 0 := by
          apply hg_zero
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1' | h2'
          · exact Or.inl h1'
          · exact Or.inr (by linarith)
        simp [hgt]
    rw [h1]
    unfold cubeFourierCoeff
    rw [integral_eq_integral_piFinSuccAbove j _
      (integrable_fourier_integrand hu (j.insertNth (α := fun _ => ℤ) m k'))]
    have hswap : ∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t =
        ∫ y : Fin n → ℝ, ∫ t : ℝ,
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
            ((∏ r : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (k' r : ℂ) * (y r : ℂ))) *
              (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) := by
      have hpull : ∀ t : ℝ,
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) * g t =
          ∫ y : Fin n → ℝ,
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) *
              ((∏ r : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (k' r : ℂ) * (y r : ℂ))) *
                (u (j.insertNth (α := fun _ => ℝ) t y) : ℂ)) := fun t => (integral_const_mul _ _).symm
      simp_rw [hpull]
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (p.1 : ℂ)) *
            ((∏ r : Fin n, Complex.exp (-2 * Real.pi * Complex.I * (k' r : ℂ) * (p.2 r : ℂ))) *
              (u (j.insertNth (α := fun _ => ℝ) p.1 p.2) : ℂ))) (volume.prod volume) := by
        have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).symm
        have h1' := hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) |>.mpr
          (integrable_fourier_integrand hu (j.insertNth (α := fun _ => ℤ) m k'))
        rw [← Measure.volume_eq_prod]
        refine h1'.congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [Fin.prod_univ_succAbove _ j]
        simp [mul_assoc]
      exact integral_integral_swap hprod_int
    rw [hswap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Fin.prod_univ_succAbove _ j]
    simp [mul_assoc]
  have hsummable : Summable (AddCircle.fourierCoeff G) := by
    have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ,
        ‖cubeFourierCoeff (secondPartial j j u) (j.insertNth (α := fun _ => ℤ) m k')‖ ≤ C := by
      refine ⟨∫ x : Fin (n + 1) → ℝ, ‖(secondPartial j j u x : ℂ)‖,
        integral_nonneg fun _ => norm_nonneg _, fun m => ?_⟩
      unfold cubeFourierCoeff
      calc ‖∫ x : Fin (n + 1) → ℝ,
            (∏ i : Fin (n + 1), Complex.exp (-2 * Real.pi * Complex.I *
              (j.insertNth (α := fun _ => ℤ) m k' i : ℂ) * (x i : ℂ))) *
            (secondPartial j j u x : ℂ)‖
          ≤ ∫ x : Fin (n + 1) → ℝ,
            ‖(∏ i : Fin (n + 1), Complex.exp (-2 * Real.pi * Complex.I *
              (j.insertNth (α := fun _ => ℤ) m k' i : ℂ) * (x i : ℂ))) *
            (secondPartial j j u x : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ x : Fin (n + 1) → ℝ, ‖(secondPartial j j u x : ℂ)‖ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul, norm_prod_exp_neg_two_pi_I, one_mul]
    rcases hC with ⟨C, hC_nn, hC_bd⟩
    have hbase : Summable (fun m : ℤ => (C / (4 * Real.pi ^ 2)) * (1 / ((m : ℝ) ^ 2))) :=
      (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left _
    have hdom : Summable (fun m : ℤ =>
        if m = 0 then ‖AddCircle.fourierCoeff G 0‖ else (C / (4 * Real.pi ^ 2)) * (1 / ((m : ℝ) ^ 2))) := by
      refine hbase.congr_cofinite ?_
      have hcof : ({(0 : ℤ)} : Set ℤ)ᶜ ∈ Filter.cofinite :=
        Filter.mem_cofinite.mpr (by simp)
      filter_upwards [hcof] with m hm
      have hm0 : m ≠ 0 := by simpa using hm
      simp [hm0]
    refine Summable.of_norm_bounded hdom fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, hG_coeff m]
      have h2 := cubeFourierCoeff_secondPartial hu j j (j.insertNth (α := fun _ => ℤ) m k')
      simp only [Fin.insertNth_apply_same] at h2
      have hnorm_eq : ‖cubeFourierCoeff (secondPartial j j u) (j.insertNth (α := fun _ => ℤ) m k')‖ =
          (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
            ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ := by
        rw [h2, norm_mul]
        congr 1
        have h1' : ‖-((4 : ℂ) * Real.pi ^ 2 * (m : ℂ) * (m : ℂ))‖ =
            4 * Real.pi ^ 2 * |(m : ℝ)| * |(m : ℝ)| := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        rw [h1']
        have hsq : |(m : ℝ)| * |(m : ℝ)| = (m : ℝ) ^ 2 := by rw [← sq, sq_abs]
        rw [mul_assoc, hsq]
      have hm_pos : 0 < 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 := by
        have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        positivity
      have hle := hC_bd m
      rw [hnorm_eq] at hle
      have hdiv : ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ ≤
          C / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) := (le_div_iff₀' hm_pos).mpr hle
      have heq_rhs : C / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) =
          (C / (4 * Real.pi ^ 2)) * (1 / ((m : ℝ) ^ 2)) := by ring
      rwa [heq_rhs] at hdiv
  have hpoint := AddCircle.hasSum_fourier_series_apply_of_summable hsummable (((1 / 2 : ℝ) : UnitAddCircle))
  have hG_half : G (((1 / 2 : ℝ) : UnitAddCircle)) = 0 := by
    change AddCircle.liftIoc (1 : ℝ) (-(1 / 2 : ℝ)) g (((1 / 2 : ℝ) : UnitAddCircle)) = 0
    rw [AddCircle.liftIoc_coe_apply (by constructor <;> norm_num)]
    exact hg_zero (1 / 2) (Or.inr le_rfl)
  rw [hG_half] at hpoint
  refine hpoint.congr_fun fun m => ?_
  rw [hG_coeff m, smul_eq_mul, mul_comm]
  congr 1
  rw [AddCircle.fourier_coe_apply]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

end ClampedPlate
