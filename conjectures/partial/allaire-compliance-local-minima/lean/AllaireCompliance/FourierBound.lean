module

public import AllaireCompliance.MatrixBounds
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff RealInnerProductSpace Topology ENNReal

namespace AllaireCompliance

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma memLp_clm_comp {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : α → E} (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono'
    (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => L.le_opNorm (f x))

def unitCellIoc (n : ℕ) : Set (Euc n) :=
  { y | ∀ i : Fin n, y i ∈ Set.Ioc (0 : ℝ) 1 }

lemma measurableSet_unitCell (n : ℕ) : MeasurableSet (unitCell n) := by
  have h : unitCell n = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext y
    simp [unitCell]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioo.preimage (EuclideanSpace.proj i).continuous.measurable

lemma measurableSet_unitCellIoc (n : ℕ) : MeasurableSet (unitCellIoc n) := by
  have h : unitCellIoc n = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Set.Ioc (0 : ℝ) 1 := by
    ext y
    simp [unitCellIoc]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (EuclideanSpace.proj i).continuous.measurable

lemma isOpen_unitCell (n : ℕ) : IsOpen (unitCell n) := by
  have h : unitCell n = ⋂ i : Fin n, (fun y : Euc n => y i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext y
    simp [unitCell]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    (volume : Measure (Euc n)) { y : Euc n | y i = c } = 0 := by
  have hpre : { y : Euc n | y i = c } =
      (WithLp.ofLp (p := 2)) ⁻¹' ((fun x : Fin n → ℝ => x i) ⁻¹' ({c} : Set ℝ)) := rfl
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    ((measurableSet_singleton c).preimage (measurable_pi_apply i)).nullMeasurableSet]
  have hset : ((fun x : Fin n → ℝ => x i) ⁻¹' ({c} : Set ℝ)) =
      Set.univ.pi (fun j : Fin n => if j = i then ({c} : Set ℝ) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  rw [hset, volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

lemma unitCell_ae_eq_unitCellIoc (n : ℕ) :
    unitCell n =ᵐ[volume] unitCellIoc n := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · have hsub : unitCell n \ unitCellIoc n = ∅ := by
      ext y
      simp only [Set.mem_sdiff, unitCell, unitCellIoc, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and, not_forall]
      intro h1 h2
      obtain ⟨i, hi⟩ := h2
      exact hi (h1 i).1 (h1 i).2.le
    rw [hsub, measure_empty]
  · have hsub : unitCellIoc n \ unitCell n ⊆ ⋃ i : Fin n, { y : Euc n | y i = 1 } := by
      intro y ⟨h1, h2⟩
      have h2' : ∃ i : Fin n, ¬ (0 < y i ∧ y i < 1) := by
        simpa [unitCell, Set.mem_Ioo] using h2
      obtain ⟨i, hi⟩ := h2'
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      rcases h1 i with ⟨ha, hb⟩
      change y i = 1
      by_contra hne
      exact hi ⟨ha, lt_of_le_of_ne hb hne⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i => volume_coord_eq_zero i 1)

lemma volume_unitCell (n : ℕ) : (volume : Measure (Euc n)) (unitCell n) = 1 := by
  have hpre : unitCell n =
      (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1) := by
    ext y
    simp [unitCell]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp

lemma volume_real_unitCell (n : ℕ) : (volume : Measure (Euc n)).real (unitCell n) = 1 := by
  simp [Measure.real, volume_unitCell]

lemma volume_restrict_real_unitCell (n : ℕ) :
    ((volume : Measure (Euc n)).restrict (unitCell n)).real Set.univ = 1 := by
  simp [Measure.real, volume_unitCell]

def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def pou1D (t : ℝ) : ℝ :=
  bump1D t / (bump1D (t - 1) + bump1D t + bump1D (t + 1))

lemma bump1D_den_ge_one {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ bump1D (t - 1) + bump1D t + bump1D (t + 1) := by
  have h0 : 0 ≤ bump1D (t - 1) := bump1D.nonneg
  have h1 : 0 ≤ bump1D t := bump1D.nonneg
  have h2 : 0 ≤ bump1D (t + 1) := bump1D.nonneg
  rcases le_total t (-(1 / 2 : ℝ)) with hle1 | hge1
  · have hmem : t + 1 ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, bump1D]
      rw [abs_le]
      rw [abs_le] at ht
      constructor <;> linarith
    have heq : bump1D (t + 1) = 1 := bump1D.one_of_mem_closedBall hmem
    linarith
  · rcases le_total t (1 / 2 : ℝ) with hle2 | hge2
    · have hmem : t ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, bump1D]
        rw [abs_le]
        constructor <;> linarith
      have heq : bump1D t = 1 := bump1D.one_of_mem_closedBall hmem
      linarith
    · have hmem : t - 1 ∈ Metric.closedBall (0 : ℝ) bump1D.rIn := by
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, bump1D]
        rw [abs_le]
        rw [abs_le] at ht
        constructor <;> linarith
      have heq : bump1D (t - 1) = 1 := bump1D.one_of_mem_closedBall hmem
      linarith

lemma pou1D_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) : pou1D t = 0 := by
  have hb : bump1D t = 0 := by
    apply bump1D.zero_of_le_dist
    simpa [dist_zero_right, Real.norm_eq_abs, bump1D] using ht
  simp [pou1D, hb]

lemma contDiff_pou1D : ContDiff ℝ (⊤ : ℕ∞) pou1D := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : |t| < 1
  · have hden_pos : bump1D (t - 1) + bump1D t + bump1D (t + 1) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (bump1D_den_ge_one ht.le)).ne'
    have hb : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => bump1D s) t := bump1D.contDiff.contDiffAt
    have hbm : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => bump1D (s - 1)) t :=
      bump1D.contDiff.contDiffAt.comp t (contDiffAt_id.sub contDiffAt_const)
    have hbp : ContDiffAt ℝ (⊤ : ℕ∞) (fun s => bump1D (s + 1)) t :=
      bump1D.contDiff.contDiffAt.comp t (contDiffAt_id.add contDiffAt_const)
    exact hb.div ((hbm.add hb).add hbp) hden_pos
  · push Not at ht
    have hopen : IsOpen { s : ℝ | 3 / 4 < |s| } :=
      isOpen_lt continuous_const continuous_abs
    have hmem : t ∈ { s : ℝ | 3 / 4 < |s| } := by
      change 3 / 4 < |t|
      linarith
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact pou1D_eq_zero_of_abs_ge (le_of_lt hs)

lemma pou1D_sum_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pou1D (t - 1) + pou1D t = 1 := by
  have hb_p1 : bump1D (t + 1) = 0 := by
    apply bump1D.zero_of_le_dist
    simp only [dist_zero_right, Real.norm_eq_abs, bump1D]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hb_m2 : bump1D (t - 1 - 1) = 0 := by
    apply bump1D.zero_of_le_dist
    simp only [dist_zero_right, Real.norm_eq_abs, bump1D]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hden_ge : 1 ≤ bump1D (t - 1) + bump1D t := by
    have h := bump1D_den_ge_one (t := t) (by rw [abs_of_nonneg ht0]; exact ht1)
    linarith
  have hden_ne : bump1D (t - 1) + bump1D t ≠ 0 := by linarith
  unfold pou1D
  rw [hb_p1, hb_m2, sub_add_cancel, add_zero, zero_add]
  field_simp [hden_ne]

def pouND (n : ℕ) (y : Euc n) : ℝ :=
  ∏ i : Fin n, pou1D (y i)

lemma contDiff_pouND (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (pouND n) := by
  have hfin : ∀ s : Finset (Fin n), ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc n => ∏ i ∈ s, pou1D (y i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a s ha ih =>
      have hterm : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euc n => pou1D (y a)) :=
        contDiff_pou1D.comp ((EuclideanSpace.proj a : Euc n →L[ℝ] ℝ).contDiff)
      simpa [Finset.prod_insert ha] using hterm.mul ih
  exact hfin Finset.univ

lemma pouND_eq_zero_of_not_cube {n : ℕ} {y : Euc n}
    (hy : ¬ ∀ i : Fin n, |y i| < 3 / 4) : pouND n y = 0 := by
  push Not at hy
  obtain ⟨i, hi⟩ := hy
  unfold pouND
  exact Finset.prod_eq_zero (Finset.mem_univ i) (pou1D_eq_zero_of_abs_ge hi)

lemma hasCompactSupport_pouND (n : ℕ) : HasCompactSupport (pouND n) := by
  have hsub : Function.support (pouND n) ⊆
      (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun _ : Fin n => Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) := by
    intro y hy
    simp only [Function.mem_support] at hy
    by_contra hnot
    apply hy
    apply pouND_eq_zero_of_not_cube
    intro hall
    apply hnot
    intro i _
    exact abs_le.mp (hall i).le
  have hcomp : IsCompact ((WithLp.ofLp (p := 2)) ⁻¹'
      Set.univ.pi (fun _ : Fin n => Set.Icc (-(3 / 4 : ℝ)) (3 / 4))) := by
    have heq : (WithLp.ofLp (p := 2)) ⁻¹'
        Set.univ.pi (fun _ : Fin n => Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) =
        (EuclideanSpace.equiv (Fin n) ℝ).symm ''
          Set.univ.pi (fun _ : Fin n => Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy
        exact ⟨WithLp.ofLp y, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [heq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  exact HasCompactSupport.of_support_subset_isCompact hcomp hsub

def pouShifts (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n => ({-1, 0} : Finset ℤ)

lemma pouND_sum_shifts {n : ℕ} {y : Euc n} (hy : y ∈ unitCell n) :
    ∑ k ∈ pouShifts n, pouND n (y + intShift k) = 1 := by
  have heq : ∀ k ∈ pouShifts n, pouND n (y + intShift k) =
      ∏ i : Fin n, pou1D (y i + (k i : ℝ)) := fun _ _ => rfl
  rw [Finset.sum_congr rfl heq]
  have hpi : ∑ k ∈ pouShifts n, ∏ i : Fin n, pou1D (y i + (k i : ℝ)) =
      ∏ i : Fin n, ∑ m ∈ ({-1, 0} : Finset ℤ), pou1D (y i + (m : ℝ)) := by
    unfold pouShifts
    rw [Finset.prod_univ_sum]
  rw [hpi]
  apply Finset.prod_eq_one
  intro i _
  have hne : (-1 : ℤ) ≠ 0 := by decide
  rw [Finset.sum_pair hne]
  have hyi := hy i
  simpa [sub_eq_add_neg] using pou1D_sum_unit hyi.1.le hyi.2.le

lemma fderiv_pouND_sum_shifts {n : ℕ} {y : Euc n} (hy : y ∈ unitCell n) :
    ∑ k ∈ pouShifts n, fderiv ℝ (pouND n) (y + intShift k) = 0 := by
  have hfun : (fun z : Euc n => ∑ k ∈ pouShifts n, pouND n (z + intShift k)) =ᶠ[𝓝 y]
      fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_unitCell n).mem_nhds hy] with z hz
    exact pouND_sum_shifts hz
  have hderiv0 : fderiv ℝ (fun z : Euc n => ∑ k ∈ pouShifts n, pouND n (z + intShift k)) y = 0 := by
    rw [hfun.fderiv_eq, fderiv_const_apply]
  have hsum : HasFDerivAt (fun z : Euc n => ∑ k ∈ pouShifts n, pouND n (z + intShift k))
      (∑ k ∈ pouShifts n, fderiv ℝ (pouND n) (y + intShift k)) y := by
    have hterm : ∀ k ∈ pouShifts n, HasFDerivAt (fun z : Euc n => pouND n (z + intShift k))
        (fderiv ℝ (pouND n) (y + intShift k)) y := by
      intro k _
      have hd1 : HasFDerivAt (pouND n) (fderiv ℝ (pouND n) (y + intShift k)) (y + intShift k) :=
        ((contDiff_pouND n).differentiable (by simp) _).hasFDerivAt
      have hd2 : HasFDerivAt (fun z : Euc n => z + intShift k) (ContinuousLinearMap.id ℝ (Euc n)) y :=
        (hasFDerivAt_id y).add_const (intShift k)
      have hcomp := hd1.comp y hd2
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have hs := HasFDerivAt.sum hterm
    convert hs using 1
    ext z
    simp
  rw [← hsum.fderiv, hderiv0]

lemma volume_shift_unitCell {n : ℕ} (k : Fin n → ℤ) :
    (volume : Measure (Euc n)) ((fun y => y + intShift k) '' unitCell n) = 1 := by
  have hpre : (fun y : Euc n => y + intShift k) '' unitCell n =
      (fun y : Euc n => y - intShift k) ⁻¹' unitCell n := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨z - intShift k, hz, sub_add_cancel z (intShift k)⟩
  rw [hpre, (measurePreserving_sub_right (volume : Measure (Euc n)) (intShift k)).measure_preimage
    (measurableSet_unitCell n).nullMeasurableSet, volume_unitCell]

lemma memLp_periodic_shift {n : ℕ} {η : Euc n → SymMat n}
    (hper : IsPeriodicAE η) (hL2 : MemLp η 2 (volume.restrict (unitCell n)))
    (k : Fin n → ℤ) :
    MemLp η 2 (volume.restrict ((fun y => y + intShift k) '' unitCell n)) := by
  have hpre : (fun y : Euc n => y + intShift k) '' unitCell n =
      (fun y : Euc n => y - intShift k) ⁻¹' unitCell n := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨z - intShift k, hz, sub_add_cancel z (intShift k)⟩
  have hmp : MeasurePreserving (fun y : Euc n => y - intShift k)
      (volume.restrict ((fun y => y + intShift k) '' unitCell n))
      (volume.restrict (unitCell n)) := by
    rw [hpre]
    exact (measurePreserving_sub_right (volume : Measure (Euc n)) (intShift k)).restrict_preimage
      (measurableSet_unitCell n)
  have hcomp : MemLp (fun y => η (y - intShift k)) 2
      (volume.restrict ((fun y => y + intShift k) '' unitCell n)) :=
    hL2.comp_measurePreserving hmp
  have hint_neg : intShift (-k) = -intShift k := by
    ext i
    simp [intShift]
  refine hcomp.ae_eq (ae_restrict_of_ae ?_)
  filter_upwards [hper (-k)] with y hy
  rw [sub_eq_add_neg, ← hint_neg]
  exact hy

lemma stressGradPair_add_right {n : ℕ} (τ : SymMat n) (A B : Euc n →L[ℝ] Euc n) :
    stressGradPair τ (A + B) = stressGradPair τ A + stressGradPair τ B := by
  unfold stressGradPair
  simp [mul_add, Finset.sum_add_distrib]

lemma stressGradPair_smul_right {n : ℕ} (τ : SymMat n) (c : ℝ) (A : Euc n →L[ℝ] Euc n) :
    stressGradPair τ (c • A) = c * stressGradPair τ A := by
  unfold stressGradPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (c • A) (EuclideanSpace.basisFun (Fin n) ℝ j) i =
      c * A (EuclideanSpace.basisFun (Fin n) ℝ j) i := by
    simp
  rw [h1]
  ring

lemma stressGradPair_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (τ : SymMat n)
    (A : ι → Euc n →L[ℝ] Euc n) :
    stressGradPair τ (∑ k ∈ s, A k) = ∑ k ∈ s, stressGradPair τ (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [stressGradPair]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stressGradPair_add_right, ih, Finset.sum_insert ha]

lemma integrableOn_stressGradPair_of_memLp_bounded {n : ℕ} {Ω : Set (Euc n)}
    (hΩ_meas : MeasurableSet Ω) (hΩ : (volume : Measure (Euc n)) Ω ≠ ⊤)
    {τ : Euc n → SymMat n} (hτ : MemLp τ 2 (volume.restrict Ω))
    {Dφ : Euc n → Euc n →L[ℝ] Euc n} (hDφ_meas : Continuous Dφ)
    {C : ℝ} (hC : ∀ x ∈ Ω, ‖Dφ x‖ ≤ C) :
    IntegrableOn (fun x => stressGradPair (τ x) (Dφ x)) Ω volume := by
  have hmeas : AEStronglyMeasurable (fun x => stressGradPair (τ x) (Dφ x)) (volume.restrict Ω) := by
    unfold stressGradPair
    have houter : AEStronglyMeasurable
        (∑ i : Fin n, fun x => ∑ j : Fin n, (τ x).1 (i, j) * Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i)
        (volume.restrict Ω) := by
      refine Finset.aestronglyMeasurable_sum Finset.univ fun i _ => ?_
      have hinner : AEStronglyMeasurable
          (∑ j : Fin n, fun x => (τ x).1 (i, j) * Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i)
          (volume.restrict Ω) := by
        refine Finset.aestronglyMeasurable_sum Finset.univ fun j _ => ?_
        have h1 : AEStronglyMeasurable (fun x => (τ x).1 (i, j)) (volume.restrict Ω) :=
          ((EuclideanSpace.proj (i, j)).continuous.comp continuous_subtypeVal).comp_aestronglyMeasurable
            hτ.aestronglyMeasurable
        have h2 : Continuous (fun x => Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i) :=
          (EuclideanSpace.proj i).continuous.comp
            ((ContinuousLinearMap.apply ℝ (Euc n) (EuclideanSpace.basisFun (Fin n) ℝ j)).continuous.comp
              hDφ_meas)
        exact h1.mul h2.aestronglyMeasurable
      convert hinner using 1
      ext x
      simp
    convert houter using 1
    ext x
    simp
  have hL1 : IntegrableOn (fun x => ‖τ x‖) Ω volume := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hΩ⟩
    exact (hτ.integrable one_le_two).norm
  have hbound : IntegrableOn (fun x => ((n : ℝ) * (n : ℝ) * max C 0) * ‖τ x‖) Ω volume :=
    hL1.const_mul _
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hΩ_meas] with x hx
  have hle : |stressGradPair (τ x) (Dφ x)| ≤ ((n : ℝ) * (n : ℝ)) * ‖τ x‖ * ‖Dφ x‖ := by
    unfold stressGradPair
    calc
      |∑ i : Fin n, ∑ j : Fin n, (τ x).1 (i, j) * Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i|
          ≤ ∑ i : Fin n, ∑ j : Fin n, |(τ x).1 (i, j) * Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖τ x‖ * ‖Dφ x‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have h1 : |(τ x).1 (i, j)| ≤ ‖τ x‖ := by
              have := PiLp.norm_apply_le (τ x).1 (i, j)
              simpa [Real.norm_eq_abs] using this
            have h2 : |Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j) i| ≤ ‖Dφ x‖ := by
              have ha := PiLp.norm_apply_le (Dφ x (EuclideanSpace.basisFun (Fin n) ℝ j)) i
              have hb := (Dφ x).le_opNorm (EuclideanSpace.basisFun (Fin n) ℝ j)
              have hc : ‖EuclideanSpace.basisFun (Fin n) ℝ j‖ = 1 :=
                (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j
              rw [hc, mul_one] at hb
              simpa [Real.norm_eq_abs] using ha.trans hb
            exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg (τ x))
      _ = ((n : ℝ) * (n : ℝ)) * ‖τ x‖ * ‖Dφ x‖ := by
            simp [mul_assoc]
  rw [Real.norm_eq_abs]
  have hC' : ‖Dφ x‖ ≤ max C 0 := (hC x hx).trans (le_max_left C 0)
  have hnn : 0 ≤ (n : ℝ) * (n : ℝ) * ‖τ x‖ := by positivity
  calc
    |stressGradPair (τ x) (Dφ x)| ≤ ((n : ℝ) * (n : ℝ)) * ‖τ x‖ * ‖Dφ x‖ := hle
    _ ≤ ((n : ℝ) * (n : ℝ)) * ‖τ x‖ * max C 0 := mul_le_mul_of_nonneg_left hC' hnn
    _ = ((n : ℝ) * (n : ℝ) * max C 0) * ‖τ x‖ := by ring

lemma periodic_divFree_test_periodic {n : ℕ} {η : Euc n → SymMat n}
    (hper : IsPeriodicAE η)
    (hL2 : MemLp η 2 (volume.restrict (unitCell n)))
    (hdiv : IsDivEq Set.univ η 0)
    (ψ : Euc n → Euc n) (hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_per : ∀ (k : Fin n → ℤ) (y : Euc n), ψ (y + intShift k) = ψ y) :
    ∫ y in unitCell n, stressGradPair (η y) (fderiv ℝ ψ y) = 0 := by
  let φ : Euc n → Euc n := fun y => pouND n y • ψ y
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := (contDiff_pouND n).smul hψ_smooth
  have hφ_supp : HasCompactSupport φ := (hasCompactSupport_pouND n).smul_right
  have h0 : ∫ y in Set.univ, stressGradPair (η y) (fderiv ℝ φ y) = 0 := by
    have h := hdiv φ ⟨hφ_smooth, hφ_supp, subset_univ _⟩
    simpa using h
  rw [Measure.restrict_univ] at h0
  let U : Set (Euc n) := ⋃ k ∈ pouShifts n, (fun y => y + intShift k) '' unitCell n
  have hdisj : Set.PairwiseDisjoint (pouShifts n : Set (Fin n → ℤ))
      (fun k => (fun y => y + intShift k) '' unitCell n) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    apply hne
    ext i
    have hci : y₁ i + (k₁ i : ℝ) = y₂ i + (k₂ i : ℝ) := by
      have := congr_arg (fun w : Euc n => w i) heq.symm
      simpa [intShift] using this
    rcases hy₁ i with ⟨h1a, h1b⟩
    rcases hy₂ i with ⟨h2a, h2b⟩
    have hdiff : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hcast : ((k₁ i - k₂ i : ℤ) : ℝ) = (k₁ i : ℝ) - (k₂ i : ℝ) := by push_cast; rfl
    rw [← hcast, ← Int.cast_abs] at hdiff
    have habs : |k₁ i - k₂ i| < 1 := by exact_mod_cast hdiff
    have hlt := abs_lt.mp habs
    omega
  have hmeas_shift : ∀ k : Fin n → ℤ,
      MeasurableSet ((fun y : Euc n => y + intShift k) '' unitCell n) := fun k =>
    (measurableEmbedding_addRight (intShift k)).measurableSet_image.mpr (measurableSet_unitCell n)
  have hDφ_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv (by simp)
  have hDφ_supp : HasCompactSupport (fderiv ℝ φ) := hφ_supp.fderiv ℝ
  obtain ⟨C, hC⟩ := hDφ_cont.bounded_above_of_compact_support hDφ_supp
  have hint_shift : ∀ k ∈ pouShifts n,
      IntegrableOn (fun y => stressGradPair (η y) (fderiv ℝ φ y))
        ((fun y => y + intShift k) '' unitCell n) volume := by
    intro k _
    have hvol : (volume : Measure (Euc n)) ((fun y => y + intShift k) '' unitCell n) ≠ ⊤ := by
      rw [volume_shift_unitCell k]
      exact ENNReal.one_ne_top
    have hL2k := memLp_periodic_shift hper hL2 k
    exact integrableOn_stressGradPair_of_memLp_bounded (hmeas_shift k) hvol hL2k hDφ_cont
      (fun x _ => hC x)
  have hae_zero : ∀ᵐ y ∂(volume : Measure (Euc n)), y ∉ U →
      stressGradPair (η y) (fderiv ℝ φ y) = 0 := by
    have hnull : (volume : Measure (Euc n)) (⋃ i : Fin n, { y : Euc n | y i = 0 }) = 0 :=
      measure_iUnion_null fun i => volume_coord_eq_zero i 0
    have hae_nz : ∀ᵐ y ∂(volume : Measure (Euc n)), ∀ i : Fin n, y i ≠ 0 := by
      rw [ae_iff]
      have hsub : { y : Euc n | ¬ ∀ i : Fin n, y i ≠ 0 } ⊆
          ⋃ i : Fin n, { y : Euc n | y i = 0 } := by
        intro y hy
        push Not at hy
        obtain ⟨i, hi⟩ := hy
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      exact measure_mono_null hsub hnull
    filter_upwards [hae_nz] with y hynz hnotU
    have hnot_cube : ¬ ∀ i : Fin n, |y i| < 7 / 8 := by
      intro hall
      apply hnotU
      let k : Fin n → ℤ := fun i => if y i < 0 then -1 else 0
      have hk : k ∈ pouShifts n := by
        simp only [pouShifts, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
        intro i
        dsimp only [k]
        split_ifs <;> simp
      refine Set.mem_biUnion hk ⟨y - intShift k, ?_, by simp⟩
      intro i
      have hi := hall i
      have hnz := hynz i
      rw [abs_lt] at hi
      simp only [PiLp.sub_apply, intShift, k, Set.mem_Ioo]
      split_ifs with hlt
      · simp only [Int.cast_neg, Int.cast_one]
        constructor <;> linarith
      · push Not at hlt
        have hpos : 0 < y i := lt_of_le_of_ne hlt hnz.symm
        simp only [Int.cast_zero, sub_zero]
        constructor <;> linarith
    push Not at hnot_cube
    obtain ⟨i₀, hi₀⟩ := hnot_cube
    have hopen : IsOpen { z : Euc n | 3 / 4 < |z i₀| } :=
      isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj i₀).continuous)
    have hmem : y ∈ { z : Euc n | 3 / 4 < |z i₀| } := by
      change 3 / 4 < |y i₀|
      linarith
    have heq0 : φ =ᶠ[𝓝 y] fun _ => (0 : Euc n) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hp0 : pouND n z = 0 := pouND_eq_zero_of_not_cube (by
        intro hall
        have := hall i₀
        change 3 / 4 < |z i₀| at hz
        linarith)
      simp [φ, hp0]
    rw [heq0.fderiv_eq, fderiv_const_apply]
    simp [stressGradPair]
  have hsplit : ∫ y, stressGradPair (η y) (fderiv ℝ φ y) =
      ∫ y in U, stressGradPair (η y) (fderiv ℝ φ y) := by
    symm
    exact setIntegral_eq_integral_of_ae_compl_eq_zero hae_zero
  rw [hsplit] at h0
  rw [integral_biUnion_finset (pouShifts n) (fun k _ => hmeas_shift k) hdisj hint_shift] at h0
  have htrans : ∀ k ∈ pouShifts n,
      ∫ y in (fun z => z + intShift k) '' unitCell n, stressGradPair (η y) (fderiv ℝ φ y) =
      ∫ y in unitCell n, stressGradPair (η y) (fderiv ℝ φ (y + intShift k)) := by
    intro k _
    rw [(measurePreserving_add_right (volume : Measure (Euc n)) (intShift k)).setIntegral_image_emb
      (measurableEmbedding_addRight (intShift k)) _ (unitCell n)]
    refine setIntegral_congr_ae (measurableSet_unitCell n) ?_
    filter_upwards [hper k] with y hy _
    rw [hy]
  rw [Finset.sum_congr rfl htrans] at h0
  have hint_unit : ∀ k ∈ pouShifts n,
      IntegrableOn (fun y => stressGradPair (η y) (fderiv ℝ φ (y + intShift k)))
        (unitCell n) volume := by
    intro k _
    have hvol : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
      rw [volume_unitCell]; exact ENNReal.one_ne_top
    exact integrableOn_stressGradPair_of_memLp_bounded (measurableSet_unitCell n) hvol hL2
      (hDφ_cont.comp (continuous_id.add continuous_const)) (fun x _ => hC _)
  rw [← integral_finsetSum (pouShifts n) hint_unit] at h0
  have hsum_eq : ∀ y ∈ unitCell n,
      ∑ k ∈ pouShifts n, stressGradPair (η y) (fderiv ℝ φ (y + intShift k)) =
      stressGradPair (η y) (fderiv ℝ ψ y) := by
    intro y hy
    rw [← stressGradPair_sum_right]
    congr 1
    have hterm : ∀ k ∈ pouShifts n,
        fderiv ℝ φ (y + intShift k) =
          (fderiv ℝ (pouND n) (y + intShift k)).smulRight (ψ y) +
            pouND n (y + intShift k) • fderiv ℝ ψ y := by
      intro k _
      have hd1 := ((contDiff_pouND n).differentiable (by simp) (y + intShift k)).hasFDerivAt
      have hd2 := (hψ_smooth.differentiable (by simp) (y + intShift k)).hasFDerivAt
      have hprod : HasFDerivAt φ
          (pouND n (y + intShift k) • fderiv ℝ ψ (y + intShift k) +
            (fderiv ℝ (pouND n) (y + intShift k)).smulRight (ψ (y + intShift k)))
          (y + intShift k) := hd1.smul hd2
      have hψk : ψ (y + intShift k) = ψ y := hψ_per k y
      have hDψk : fderiv ℝ ψ (y + intShift k) = fderiv ℝ ψ y := by
        have heq_f : (fun z => ψ (z + intShift k)) = ψ := funext (hψ_per k)
        have hd_comp := hd2.comp y ((hasFDerivAt_id y).add_const (intShift k))
        rw [ContinuousLinearMap.comp_id] at hd_comp
        have hd_comp' : HasFDerivAt ψ (fderiv ℝ ψ (y + intShift k)) y := by
          convert hd_comp using 1
          ext z
          simp [hψ_per k z]
        exact hd_comp'.fderiv.symm
      rw [hprod.fderiv, hψk, hDψk, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ k ∈ pouShifts n, (fderiv ℝ (pouND n) (y + intShift k)).smulRight (ψ y) = 0 := by
      ext v
      have hz := congr_arg (fun L : Euc n →L[ℝ] ℝ => L v) (fderiv_pouND_sum_shifts hy)
      simp at hz
      simp [← Finset.sum_smul, hz]
    have h2 : ∑ k ∈ pouShifts n, pouND n (y + intShift k) • fderiv ℝ ψ y = fderiv ℝ ψ y := by
      rw [← Finset.sum_smul, pouND_sum_shifts hy, one_smul]
    rw [h1, h2, zero_add]
  rw [setIntegral_congr_fun (measurableSet_unitCell n) hsum_eq] at h0
  exact h0

lemma periodic_divFree_fourier_orth {n : ℕ} {η : Euc n → SymMat n}
    (hper : IsPeriodicAE η)
    (hL2 : MemLp η 2 (volume.restrict (unitCell n)))
    (hdiv : IsDivEq Set.univ η 0)
    (k : Fin n → ℤ) (i : Fin n) :
    ∑ j : Fin n,
      (∫ y in unitCell n,
        UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) * ((η y).1 (i, j) : ℂ)) *
        ((k j : ℝ) : ℂ) = 0 := by
  let ang : Euc n → ℝ := fun y => 2 * Real.pi * ∑ m : Fin n, (k m : ℝ) * y m
  have hang_smooth : ContDiff ℝ (⊤ : ℕ∞) ang := by
    unfold ang
    refine contDiff_const.mul (ContDiff.sum fun m _ => contDiff_const.mul ?_)
    exact (EuclideanSpace.proj m : Euc n →L[ℝ] ℝ).contDiff
  have hang_fderiv : ∀ y (j : Fin n),
      fderiv ℝ ang y (EuclideanSpace.basisFun (Fin n) ℝ j) = 2 * Real.pi * (k j : ℝ) := by
    intro y j
    have hlin : ang = fun z => ∑ m : Fin n, (2 * Real.pi * (k m : ℝ)) * z m := by
      ext z
      simp [ang, Finset.mul_sum, mul_assoc]
    have hterm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun z : Euc n => (2 * Real.pi * (k m : ℝ)) * z m)
          ((2 * Real.pi * (k m : ℝ)) • (EuclideanSpace.proj m : Euc n →L[ℝ] ℝ)) y := by
      intro m _
      have hproj : HasFDerivAt (fun z : Euc n => z m) (EuclideanSpace.proj m : Euc n →L[ℝ] ℝ) y :=
        (EuclideanSpace.proj m : Euc n →L[ℝ] ℝ).hasFDerivAt
      exact hproj.const_mul (2 * Real.pi * (k m : ℝ))
    have hd : HasFDerivAt ang
        (∑ m : Fin n, (2 * Real.pi * (k m : ℝ)) • (EuclideanSpace.proj m : Euc n →L[ℝ] ℝ)) y := by
      have hs := HasFDerivAt.sum hterm
      convert hs using 1
      ext z
      rw [hlin]
      simp
    rw [hd.fderiv]
    simp
  have hang_shift : ∀ (l : Fin n → ℤ) (y : Euc n),
      ang (y + intShift l) = ang y + ((∑ m : Fin n, k m * l m : ℤ) : ℝ) * (2 * Real.pi) := by
    intro l y
    simp only [ang, PiLp.add_apply, intShift, mul_add, Finset.sum_add_distrib, Int.cast_sum,
      Int.cast_mul]
    ring
  let ψCos : Euc n → Euc n := fun y => Real.cos (ang y) • EuclideanSpace.basisFun (Fin n) ℝ i
  let ψSin : Euc n → Euc n := fun y => Real.sin (ang y) • EuclideanSpace.basisFun (Fin n) ℝ i
  have hcos_per : ∀ (l : Fin n → ℤ) (y : Euc n), ψCos (y + intShift l) = ψCos y := by
    intro l y
    simp only [ψCos, hang_shift, Real.cos_add_int_mul_two_pi]
  have hsin_per : ∀ (l : Fin n → ℤ) (y : Euc n), ψSin (y + intShift l) = ψSin y := by
    intro l y
    simp only [ψSin, hang_shift, Real.sin_add_int_mul_two_pi]
  have hcos_smooth : ContDiff ℝ (⊤ : ℕ∞) ψCos :=
    (Real.contDiff_cos.comp hang_smooth).smul contDiff_const
  have hsin_smooth : ContDiff ℝ (⊤ : ℕ∞) ψSin :=
    (Real.contDiff_sin.comp hang_smooth).smul contDiff_const
  have htest_cos := periodic_divFree_test_periodic hper hL2 hdiv ψCos hcos_smooth hcos_per
  have htest_sin := periodic_divFree_test_periodic hper hL2 hdiv ψSin hsin_smooth hsin_per
  have hpair_cos : ∀ y : Euc n,
      stressGradPair (η y) (fderiv ℝ ψCos y) =
        -(2 * Real.pi) * ∑ j : Fin n, (η y).1 (i, j) * Real.sin (ang y) * (k j : ℝ) := by
    intro y
    have hd_ang := (hang_smooth.differentiable (by simp) y).hasFDerivAt
    have hd_cos : HasFDerivAt (fun z => Real.cos (ang z))
        ((-Real.sin (ang y)) • fderiv ℝ ang y) y :=
      (Real.hasDerivAt_cos (ang y)).comp_hasFDerivAt y hd_ang
    have hd_ψ : HasFDerivAt ψCos
        (((-Real.sin (ang y)) • fderiv ℝ ang y).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)) y :=
      hd_cos.smul_const _
    rw [hd_ψ.fderiv]
    unfold stressGradPair
    have hval : ∀ (r j : Fin n),
        (((-Real.sin (ang y)) • fderiv ℝ ang y).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i))
          (EuclideanSpace.basisFun (Fin n) ℝ j) r =
          if r = i then -Real.sin (ang y) * (2 * Real.pi * (k j : ℝ)) else 0 := by
      intro r j
      rw [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      change (-Real.sin (ang y) * fderiv ℝ ang y (EuclideanSpace.basisFun (Fin n) ℝ j)) *
        (EuclideanSpace.basisFun (Fin n) ℝ i).ofLp r = _
      rw [hang_fderiv, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs <;> ring
    simp_rw [hval]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1
    ext j
    ring
  have hpair_sin : ∀ y : Euc n,
      stressGradPair (η y) (fderiv ℝ ψSin y) =
        (2 * Real.pi) * ∑ j : Fin n, (η y).1 (i, j) * Real.cos (ang y) * (k j : ℝ) := by
    intro y
    have hd_ang := (hang_smooth.differentiable (by simp) y).hasFDerivAt
    have hd_sin : HasFDerivAt (fun z => Real.sin (ang z))
        ((Real.cos (ang y)) • fderiv ℝ ang y) y :=
      (Real.hasDerivAt_sin (ang y)).comp_hasFDerivAt y hd_ang
    have hd_ψ : HasFDerivAt ψSin
        (((Real.cos (ang y)) • fderiv ℝ ang y).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)) y :=
      hd_sin.smul_const _
    rw [hd_ψ.fderiv]
    unfold stressGradPair
    have hval : ∀ (r j : Fin n),
        (((Real.cos (ang y)) • fderiv ℝ ang y).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i))
          (EuclideanSpace.basisFun (Fin n) ℝ j) r =
          if r = i then Real.cos (ang y) * (2 * Real.pi * (k j : ℝ)) else 0 := by
      intro r j
      rw [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      change (Real.cos (ang y) * fderiv ℝ ang y (EuclideanSpace.basisFun (Fin n) ℝ j)) *
        (EuclideanSpace.basisFun (Fin n) ℝ i).ofLp r = _
      rw [hang_fderiv, EuclideanSpace.basisFun_apply, PiLp.single_apply]
      split_ifs <;> ring
    simp_rw [hval]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    congr 1
    ext j
    ring
  simp_rw [hpair_cos, integral_const_mul] at htest_cos
  simp_rw [hpair_sin, integral_const_mul] at htest_sin
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsum_sin : ∫ y in unitCell n, ∑ j : Fin n, (η y).1 (i, j) * Real.sin (ang y) * (k j : ℝ) = 0 := by
    have : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr h2pi
    exact (mul_eq_zero.mp htest_cos).resolve_left this
  have hsum_cos : ∫ y in unitCell n, ∑ j : Fin n, (η y).1 (i, j) * Real.cos (ang y) * (k j : ℝ) = 0 :=
    (mul_eq_zero.mp htest_sin).resolve_left h2pi
  have hint_entry : ∀ j : Fin n, IntegrableOn (fun y => (η y).1 (i, j)) (unitCell n) volume := by
    intro j
    have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
    let L : SymMat n →L[ℝ] ℝ := (EuclideanSpace.proj (i, j)).comp (symSubmodule n).subtypeL
    exact (memLp_clm_comp L hL2).integrable one_le_two
  have hint_cos : ∀ j : Fin n,
      IntegrableOn (fun y => (η y).1 (i, j) * Real.cos (ang y) * (k j : ℝ)) (unitCell n) volume := by
    intro j
    refine ((hint_entry j).norm.const_mul |(k j : ℝ)|).mono' ?_ ?_
    · exact ((hint_entry j).aestronglyMeasurable.mul
        (Real.continuous_cos.comp hang_smooth.continuous).aestronglyMeasurable).mul_const _
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hc : |Real.cos (ang y)| ≤ 1 := Real.abs_cos_le_one _
      have ha : 0 ≤ |(η y).1 (i, j)| := abs_nonneg _
      have hk : 0 ≤ |(k j : ℝ)| := abs_nonneg _
      have h1 : |(η y).1 (i, j)| * |Real.cos (ang y)| ≤ |(η y).1 (i, j)| * 1 :=
        mul_le_mul_of_nonneg_left hc ha
      have h2 := mul_le_mul_of_nonneg_right h1 hk
      linarith
  have hint_sin : ∀ j : Fin n,
      IntegrableOn (fun y => (η y).1 (i, j) * Real.sin (ang y) * (k j : ℝ)) (unitCell n) volume := by
    intro j
    refine ((hint_entry j).norm.const_mul |(k j : ℝ)|).mono' ?_ ?_
    · exact ((hint_entry j).aestronglyMeasurable.mul
        (Real.continuous_sin.comp hang_smooth.continuous).aestronglyMeasurable).mul_const _
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hs : |Real.sin (ang y)| ≤ 1 := Real.abs_sin_le_one _
      have ha : 0 ≤ |(η y).1 (i, j)| := abs_nonneg _
      have hk : 0 ≤ |(k j : ℝ)| := abs_nonneg _
      have h1 : |(η y).1 (i, j)| * |Real.sin (ang y)| ≤ |(η y).1 (i, j)| * 1 :=
        mul_le_mul_of_nonneg_left hs ha
      have h2 := mul_le_mul_of_nonneg_right h1 hk
      linarith
  rw [integral_finsetSum Finset.univ (fun j _ => hint_cos j)] at hsum_cos
  rw [integral_finsetSum Finset.univ (fun j _ => hint_sin j)] at hsum_sin
  have hmF : ∀ y : Euc n,
      UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) =
        (Real.cos (ang y) : ℂ) - Complex.I * (Real.sin (ang y) : ℂ) := by
    intro y
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
      AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]
    have hexp : ∑ m : Fin n, 2 * ↑Real.pi * Complex.I * ↑(-k m) * ↑(y m) =
        -((ang y : ℂ) * Complex.I) := by
      simp only [ang, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
        Int.cast_neg, Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 1
      ext m
      ring
    rw [hexp, Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos ↑(ang y) + Complex.sin ↑(ang y) * Complex.I)⁻¹ =
        Complex.cos ↑(ang y) - Complex.I * Complex.sin ↑(ang y) := by
      have hmul : (Complex.cos ↑(ang y) + Complex.sin ↑(ang y) * Complex.I) *
          (Complex.cos ↑(ang y) - Complex.I * Complex.sin ↑(ang y)) = 1 := by
        have := Complex.cos_sq_add_sin_sq (ang y : ℂ)
        linear_combination this + (Complex.I_sq) * (-(Complex.sin (ang y : ℂ)) ^ 2)
      exact inv_eq_of_mul_eq_one_right hmul
    rw [hinv, Complex.ofReal_cos, Complex.ofReal_sin]
  have hterm_c : ∀ j : Fin n,
      (∫ y in unitCell n,
          UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) * ((η y).1 (i, j) : ℂ)) *
        ((k j : ℝ) : ℂ) =
      ((∫ y in unitCell n, (η y).1 (i, j) * Real.cos (ang y) * (k j : ℝ) : ℝ) : ℂ) -
        Complex.I * ((∫ y in unitCell n, (η y).1 (i, j) * Real.sin (ang y) * (k j : ℝ) : ℝ) : ℂ) := by
    intro j
    have h1 : ∀ y : Euc n,
        UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) * ((η y).1 (i, j) : ℂ) =
          (((η y).1 (i, j) * Real.cos (ang y) : ℝ) : ℂ) -
            Complex.I * (((η y).1 (i, j) * Real.sin (ang y) : ℝ) : ℂ) := by
      intro y
      rw [hmF y]
      push_cast
      ring
    simp_rw [h1]
    have hint1 : IntegrableOn (fun y => (((η y).1 (i, j) * Real.cos (ang y) : ℝ) : ℂ))
        (unitCell n) volume := by
      refine ((hint_entry j).norm).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hint_entry j).aestronglyMeasurable.mul
            (Real.continuous_cos.comp hang_smooth.continuous).aestronglyMeasurable))
      · filter_upwards with y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        nlinarith [Real.abs_cos_le_one (ang y), abs_nonneg ((η y).1 (i, j))]
    have hint2 : IntegrableOn (fun y => (((η y).1 (i, j) * Real.sin (ang y) : ℝ) : ℂ))
        (unitCell n) volume := by
      refine ((hint_entry j).norm).mono' ?_ ?_
      · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hint_entry j).aestronglyMeasurable.mul
            (Real.continuous_sin.comp hang_smooth.continuous).aestronglyMeasurable))
      · filter_upwards with y
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        nlinarith [Real.abs_sin_le_one (ang y), abs_nonneg ((η y).1 (i, j))]
    rw [integral_sub hint1 (hint2.const_mul Complex.I), integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
    have hmc : ∫ y in unitCell n, (η y).1 (i, j) * Real.cos (ang y) * (k j : ℝ) =
        (∫ y in unitCell n, (η y).1 (i, j) * Real.cos (ang y)) * (k j : ℝ) :=
      integral_mul_const _ _
    have hms : ∫ y in unitCell n, (η y).1 (i, j) * Real.sin (ang y) * (k j : ℝ) =
        (∫ y in unitCell n, (η y).1 (i, j) * Real.sin (ang y)) * (k j : ℝ) :=
      integral_mul_const _ _
    rw [hmc, hms]
    push_cast
    ring
  simp_rw [hterm_c, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    hsum_cos, hsum_sin]
  simp

lemma periodic_divFree_murat_tartar {n : ℕ} {η : Euc n → SymMat n}
    (hη : η ∈ PeriodicDivFreeZeroMean n) :
    ∫ y in unitCell n, (symTrace (η y)) ^ 2 ≤
      ((n : ℝ) - 1) * ∫ y in unitCell n, ‖η y‖ ^ 2 := by
  rcases hη with ⟨hper, hL2, hdiv, hmean⟩
  let eT := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => (0 : ℝ))
  let toEuc : UnitAddTorus (Fin n) → Euc n := fun t => WithLp.toLp 2 (eT t).1
  have hmp_eT : MeasurePreserving eT volume (Measure.comap Subtype.val volume) :=
    UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin n => (0 : ℝ))
  have hbox_eq : { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) } =
      { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) 1 } := by
    simp
  have hmeas_box : MeasurableSet { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) } :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hmp_sub : MeasurePreserving
      (Subtype.val : { x : Fin n → ℝ // ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) } → (Fin n → ℝ))
      (Measure.comap Subtype.val volume)
      (volume.restrict { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) }) :=
    ⟨measurable_subtypeVal, map_comap_subtypeVal hmeas_box volume⟩
  have hmp_lp : MeasurePreserving (WithLp.toLp (p := 2) : (Fin n → ℝ) → Euc n)
      (volume.restrict { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) })
      (volume.restrict (unitCellIoc n)) := by
    have h1 := PiLp.volume_preserving_toLp (Fin n)
    have heq : unitCellIoc n =
        (WithLp.toLp (p := 2)) '' { x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) } := by
      ext y
      simp only [unitCellIoc, hbox_eq, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hy; exact ⟨WithLp.ofLp y, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [heq]
    exact h1.restrict_image_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding _
  have hmp_toEuc : MeasurePreserving toEuc volume (volume.restrict (unitCellIoc n)) :=
    (hmp_lp.comp hmp_sub).comp hmp_eT
  have hemb_toEuc : MeasurableEmbedding toEuc :=
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding.comp
      (MeasurableEmbedding.subtypeVal hmeas_box)).comp eT.measurableEmbedding
  have hrestrict_eq : (volume : Measure (Euc n)).restrict (unitCell n) =
      (volume : Measure (Euc n)).restrict (unitCellIoc n) :=
    Measure.restrict_congr_set (unitCell_ae_eq_unitCellIoc n)
  have hL2_ioc : MemLp η 2 (volume.restrict (unitCellIoc n)) := by
    rwa [← hrestrict_eq]
  have hL2_torus_entry : ∀ i j : Fin n,
      MemLp (fun t : UnitAddTorus (Fin n) => ((η (toEuc t)).1 (i, j) : ℂ)) 2 volume := by
    intro i j
    let L : SymMat n →L[ℝ] ℝ := (EuclideanSpace.proj (i, j)).comp (symSubmodule n).subtypeL
    have h1 : MemLp (fun y => ((L (η y)) : ℂ)) 2 (volume.restrict (unitCellIoc n)) :=
      memLp_clm_comp Complex.ofRealCLM (memLp_clm_comp L hL2_ioc)
    exact h1.comp_measurePreserving hmp_toEuc
  let fEntry : Fin n → Fin n → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    fun i j => (hL2_torus_entry i j).toLp _
  have hL2_torus_tr :
      MemLp (fun t : UnitAddTorus (Fin n) => (symTrace (η (toEuc t)) : ℂ)) 2 volume := by
    have heq : (fun t : UnitAddTorus (Fin n) => (symTrace (η (toEuc t)) : ℂ)) =
        fun t => ∑ i : Fin n, ((η (toEuc t)).1 (i, i) : ℂ) := by
      ext t
      simp [symTrace, Complex.ofReal_sum]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun i _ => hL2_torus_entry i i
  let fTr : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) := hL2_torus_tr.toLp _
  have hcoeff_entry : ∀ (k : Fin n → ℤ) (i j : Fin n),
      UnitAddTorus.mFourierCoeff (fEntry i j) k =
        ∫ y in unitCell n,
          UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) * ((η y).1 (i, j) : ℂ) := by
    intro k i j
    have hae : UnitAddTorus.mFourierCoeff (fEntry i j) k =
        UnitAddTorus.mFourierCoeff (fun t => ((η (toEuc t)).1 (i, j) : ℂ)) k := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [(hL2_torus_entry i j).coeFn_toLp] with t ht
      rw [ht]
    rw [hae, UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ : Fin n => (0 : ℝ)), hrestrict_eq]
    have himg : (WithLp.toLp (p := 2)) '' { x : Fin n → ℝ | ∀ m, x m ∈ Set.Ioc (0 : ℝ) (0 + 1) } =
        unitCellIoc n := by
      ext y
      simp only [unitCellIoc, hbox_eq, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ⟨WithLp.ofLp y, hy, rfl⟩⟩
    have hint_eq := (PiLp.volume_preserving_toLp (Fin n)).setIntegral_image_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun y : Euc n => UnitAddTorus.mFourier (-k) (fun m => (y m : UnitAddCircle)) * ((η y).1 (i, j) : ℂ))
      { x : Fin n → ℝ | ∀ m, x m ∈ Set.Ioc (0 : ℝ) (0 + 1) }
    rw [himg] at hint_eq
    rw [hint_eq]
    refine setIntegral_congr_fun hmeas_box fun x hx => ?_
    have hto : toEuc (fun m => (x m : UnitAddCircle)) = WithLp.toLp 2 x := by
      ext m
      have heq := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) (hx m)
      simp [toEuc, eT, heq]
    simp [hto]
  have hcoeff_tr : ∀ k : Fin n → ℤ,
      UnitAddTorus.mFourierCoeff fTr k =
        ∑ i : Fin n, UnitAddTorus.mFourierCoeff (fEntry i i) k := by
    intro k
    have hae : UnitAddTorus.mFourierCoeff fTr k =
        UnitAddTorus.mFourierCoeff (fun t => ∑ i : Fin n, ((η (toEuc t)).1 (i, i) : ℂ)) k := by
      unfold UnitAddTorus.mFourierCoeff
      refine integral_congr_ae ?_
      filter_upwards [hL2_torus_tr.coeFn_toLp] with t ht
      rw [ht]
      simp [symTrace, Complex.ofReal_sum]
    rw [hae]
    unfold UnitAddTorus.mFourierCoeff
    simp_rw [smul_eq_mul, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ]
    · congr 1
      ext i
      refine integral_congr_ae ?_
      filter_upwards [(hL2_torus_entry i i).coeFn_toLp] with t ht
      rw [ht]
    · intro i _
      have hm : Integrable (fun t => ((η (toEuc t)).1 (i, i) : ℂ)) volume :=
        (hL2_torus_entry i i).integrable one_le_two
      refine hm.norm.mono' ?_ ?_
      · exact ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).mul
          hm.aestronglyMeasurable
      · filter_upwards with t
        rw [norm_mul]
        have h1 : ‖UnitAddTorus.mFourier (-k) t‖ ≤ 1 := by
          have := (UnitAddTorus.mFourier (-k)).norm_coe_le_norm t
          rwa [UnitAddTorus.mFourier_norm] at this
        nlinarith [norm_nonneg ((η (toEuc t)).1 (i, i) : ℂ)]
  have hzero_coeff : ∀ i j : Fin n, UnitAddTorus.mFourierCoeff (fEntry i j) 0 = 0 := by
    intro i j
    rw [hcoeff_entry 0 i j]
    simp only [neg_zero, UnitAddTorus.mFourier_zero, FunLike.coe_one, Pi.one_apply, one_mul]
    have hproj : ∫ y in unitCell n, (η y).1 (i, j) = 0 := by
      let L : SymMat n →L[ℝ] ℝ := (EuclideanSpace.proj (i, j)).comp (symSubmodule n).subtypeL
      have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
      have hcomm := L.integral_comp_comm (hL2.integrable one_le_two)
      change ∫ y in unitCell n, L (η y) = 0
      rw [hcomm, hmean, map_zero]
    rw [integral_complex_ofReal, hproj, Complex.ofReal_zero]
  have hpt : ∀ k : Fin n → ℤ,
      ‖UnitAddTorus.mFourierCoeff fTr k‖ ^ 2 ≤
        ((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (fEntry i j) k‖ ^ 2 := by
    intro k
    rw [hcoeff_tr k]
    by_cases hk0 : k = 0
    · subst hk0
      simp [hzero_coeff]
    · have hk : ∃ j : Fin n, (k j : ℝ) ≠ 0 := by
        have hne : ∃ j : Fin n, k j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hk0 (funext hall)
        obtain ⟨j, hj⟩ := hne
        exact ⟨j, Int.cast_ne_zero.mpr hj⟩
      have hMk : ∀ i : Fin n,
          ∑ j : Fin n, UnitAddTorus.mFourierCoeff (fEntry i j) k * ((k j : ℝ) : ℂ) = 0 := by
        intro i
        simp_rw [hcoeff_entry k i]
        exact periodic_divFree_fourier_orth hper hL2 hdiv k i
      exact complex_trace_sq_le_of_mul_vec_eq_zero
        (fun i j => UnitAddTorus.mFourierCoeff (fEntry i j) k) (fun j => (k j : ℝ)) hk hMk
  have hsum_tr := UnitAddTorus.hasSum_sq_mFourierCoeff fTr
  have hsum_rhs : HasSum
      (fun k => ((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, ‖UnitAddTorus.mFourierCoeff (fEntry i j) k‖ ^ 2)
      (((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, ∫ t : UnitAddTorus (Fin n), ‖fEntry i j t‖ ^ 2) := by
    refine HasSum.mul_left ((n : ℝ) - 1) ?_
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => UnitAddTorus.hasSum_sq_mFourierCoeff (fEntry i j)
  have hle_torus : ∫ t : UnitAddTorus (Fin n), ‖fTr t‖ ^ 2 ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, ∫ t : UnitAddTorus (Fin n), ‖fEntry i j t‖ ^ 2 :=
    hasSum_le hpt hsum_tr hsum_rhs
  have hlhs : ∫ t : UnitAddTorus (Fin n), ‖fTr t‖ ^ 2 = ∫ y in unitCell n, (symTrace (η y)) ^ 2 := by
    have h1 : ∫ t : UnitAddTorus (Fin n), ‖fTr t‖ ^ 2 =
        ∫ t : UnitAddTorus (Fin n), (symTrace (η (toEuc t))) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hL2_torus_tr.coeFn_toLp] with t ht
      rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, hrestrict_eq]
    exact hmp_toEuc.integral_comp hemb_toEuc (fun y => (symTrace (η y)) ^ 2)
  have hrhs : ∑ i : Fin n, ∑ j : Fin n, ∫ t : UnitAddTorus (Fin n), ‖fEntry i j t‖ ^ 2 =
      ∫ y in unitCell n, ‖η y‖ ^ 2 := by
    have h1 : ∀ i j : Fin n, ∫ t : UnitAddTorus (Fin n), ‖fEntry i j t‖ ^ 2 =
        ∫ y in unitCell n, ((η y).1 (i, j)) ^ 2 := by
      intro i j
      have ha : ∫ t : UnitAddTorus (Fin n), ‖fEntry i j t‖ ^ 2 =
          ∫ t : UnitAddTorus (Fin n), ((η (toEuc t)).1 (i, j)) ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [(hL2_torus_entry i j).coeFn_toLp] with t ht
        rw [ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [ha, hrestrict_eq]
      exact hmp_toEuc.integral_comp hemb_toEuc (fun y => ((η y).1 (i, j)) ^ 2)
    have hint_sq : ∀ i j : Fin n, IntegrableOn (fun y => ((η y).1 (i, j)) ^ 2) (unitCell n) volume := by
      intro i j
      let L : SymMat n →L[ℝ] ℝ := (EuclideanSpace.proj (i, j)).comp (symSubmodule n).subtypeL
      have hL2_ij := memLp_clm_comp L hL2
      change Integrable (fun y => (L (η y)) ^ 2) (volume.restrict (unitCell n))
      simpa [Real.norm_eq_abs, sq_abs] using hL2_ij.norm.integrable_sq
    simp_rw [h1]
    have hinner : ∀ i : Fin n, ∑ j : Fin n, ∫ y in unitCell n, ((η y).1 (i, j)) ^ 2 =
        ∫ y in unitCell n, ∑ j : Fin n, ((η y).1 (i, j)) ^ 2 := fun i =>
      (integral_finsetSum Finset.univ fun j _ => hint_sq i j).symm
    simp_rw [hinner]
    rw [← integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hint_sq i j)]
    refine setIntegral_congr_fun (measurableSet_unitCell n) fun y _ =>
      (symMat_norm_sq_eq (η y)).symm
  rw [hlhs, hrhs] at hle_torus
  exact hle_torus

lemma zero_mem_PeriodicDivFreeZeroMean (n : ℕ) :
    (0 : Euc n → SymMat n) ∈ PeriodicDivFreeZeroMean n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact Filter.Eventually.of_forall fun _ => rfl
  · exact MemLp.zero
  · intro φ _
    simp [stressGradPair]
  · simp

lemma symDivQuasiconvexEnvelope_bddBelow {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    BddBelow ((fun η => ∫ y in unitCell n,
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y)) ''
      PeriodicDivFreeZeroMean n) := by
  refine ⟨-1, ?_⟩
  rintro _ ⟨η, ⟨_, hL2, _, _⟩, rfl⟩
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  have hfin : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
    rw [volume_unitCell]; exact ENNReal.one_ne_top
  have hint_norm : IntegrableOn (fun y => ‖τ + η y‖ ^ 2) (unitCell n) volume := by
    have hmem : MemLp (fun y => τ + η y) 2 (volume.restrict (unitCell n)) :=
      (memLp_const τ).add hL2
    exact hmem.norm.integrable_sq
  have hint_phi : IntegrableOn (fun y => phiWell (τ + η y)) (unitCell n) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
    · have hcont : Continuous (phiWell (n := n)) := by
        unfold phiWell
        exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min continuous_const
      exact hcont.comp_aestronglyMeasurable ((memLp_const τ).add hL2).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
  have hle : ∀ y, (-1 : ℝ) ≤ twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y) := by
    intro y
    rw [twoPhaseIntegrand_eq_add_phiWell hn]
    linarith [sq_nonneg ‖τ + η y‖, neg_one_le_phiWell (τ + η y)]
  have hint_F : IntegrableOn (fun y => twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y))
      (unitCell n) volume := by
    simp_rw [twoPhaseIntegrand_eq_add_phiWell hn]
    exact hint_norm.add hint_phi
  calc
    (-1 : ℝ) = ∫ _ in unitCell n, (-1 : ℝ) := by simp [volume_real_unitCell]
    _ ≤ ∫ y in unitCell n, twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y) :=
      setIntegral_mono_on (integrableOn_const (hs := hfin))
        hint_F (measurableSet_unitCell n) fun y _ => hle y

lemma symDivQuasiconvexEnvelope_le_twoPhaseIntegrand {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ ≤
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ := by
  have hmem : (∫ y in unitCell n,
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + (0 : Euc n → SymMat n) y)) ∈
      ((fun η => ∫ y in unitCell n,
        twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y)) ''
        PeriodicDivFreeZeroMean n) :=
    ⟨0, zero_mem_PeriodicDivFreeZeroMean n, rfl⟩
  have hle := csInf_le (symDivQuasiconvexEnvelope_bddBelow hn τ) hmem
  have hconst : ∫ y in unitCell n,
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + (0 : Euc n → SymMat n) y) =
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ := by
    simp [volume_real_unitCell]
  rw [hconst] at hle
  exact hle

lemma integral_unitCell_inner_eq_zero {n : ℕ} {η : Euc n → SymMat n}
    (hL2 : MemLp η 2 (volume.restrict (unitCell n)))
    (hmean : ∫ y in unitCell n, η y = 0) (v : SymMat n) :
    ∫ y in unitCell n, inner ℝ v (η y) = 0 := by
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  let L : SymMat n →L[ℝ] ℝ := innerSL ℝ v
  have hcomm := L.integral_comp_comm (hL2.integrable one_le_two)
  change ∫ y in unitCell n, L (η y) = 0
  rw [hcomm, hmean, map_zero]

lemma symDivQuasiconvexEnvelope_sub_norm_sq_lipschitz {n : ℕ} (hn : n ≠ 0) (τ₁ τ₂ : SymMat n) :
    |(symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ₁ - ‖τ₁‖ ^ 2) -
      (symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ₂ - ‖τ₂‖ ^ 2)| ≤
      2 * Real.sqrt 2 * ‖τ₁ - τ₂‖ := by
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  have hfin : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
    rw [volume_unitCell]; exact ENNReal.one_ne_top
  have hkey : ∀ (a b : SymMat n),
      (symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell a - ‖a‖ ^ 2) -
        (symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell b - ‖b‖ ^ 2) ≤
        2 * Real.sqrt 2 * ‖a - b‖ := by
    intro a b
    have hne : ((fun η => ∫ y in unitCell n,
        twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (b + η y)) ''
        PeriodicDivFreeZeroMean n).Nonempty :=
      ⟨_, 0, zero_mem_PeriodicDivFreeZeroMean n, rfl⟩
    suffices h : symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell a - ‖a‖ ^ 2 -
        2 * Real.sqrt 2 * ‖a - b‖ + ‖b‖ ^ 2 ≤
        symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell b by linarith
    refine le_csInf hne ?_
    rintro _ ⟨η, hη, rfl⟩
    rcases hη with ⟨hper, hL2, hdiv, hmean⟩
    have hle_a := csInf_le (symDivQuasiconvexEnvelope_bddBelow hn a)
      ⟨η, ⟨hper, hL2, hdiv, hmean⟩, rfl⟩
    have hexp : ∀ c : SymMat n,
        ∫ y in unitCell n, twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (c + η y) =
          ‖c‖ ^ 2 + ∫ y in unitCell n, (‖η y‖ ^ 2 + phiWell (c + η y)) := by
      intro c
      simp_rw [twoPhaseIntegrand_eq_add_phiWell hn, norm_add_sq_real]
      have h1 : IntegrableOn (fun _ : Euc n => ‖c‖ ^ 2) (unitCell n) volume :=
        integrableOn_const (hs := hfin)
      have h2 : IntegrableOn (fun y => 2 * inner ℝ c (η y)) (unitCell n) volume :=
        ((memLp_clm_comp (innerSL ℝ c) hL2).integrable one_le_two).const_mul 2
      have h3 : IntegrableOn (fun y => ‖η y‖ ^ 2) (unitCell n) volume := hL2.norm.integrable_sq
      have h4 : IntegrableOn (fun y => phiWell (c + η y)) (unitCell n) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
        · have hcont : Continuous (phiWell (n := n)) := by
            unfold phiWell
            exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
              continuous_const
          exact hcont.comp_aestronglyMeasurable ((memLp_const c).add hL2).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
      have h12 : IntegrableOn (fun y => ‖c‖ ^ 2 + 2 * inner ℝ c (η y)) (unitCell n) volume :=
        h1.add h2
      have h34 : IntegrableOn (fun y => ‖η y‖ ^ 2 + phiWell (c + η y)) (unitCell n) volume :=
        h3.add h4
      have hsplit1 : (fun y => ‖c‖ ^ 2 + 2 * inner ℝ c (η y) + ‖η y‖ ^ 2 + phiWell (c + η y)) =
          fun y => (‖c‖ ^ 2 + 2 * inner ℝ c (η y)) + (‖η y‖ ^ 2 + phiWell (c + η y)) := by
        ext y; ring
      rw [hsplit1, integral_add h12 h34, integral_add h1 h2,
        integral_const_mul, integral_unitCell_inner_eq_zero hL2 hmean c]
      simp [volume_real_unitCell]
    dsimp only at hle_a ⊢
    rw [hexp a] at hle_a
    rw [hexp b]
    have hphi_diff : (∫ y in unitCell n, (‖η y‖ ^ 2 + phiWell (a + η y))) -
        (∫ y in unitCell n, (‖η y‖ ^ 2 + phiWell (b + η y))) ≤ 2 * Real.sqrt 2 * ‖a - b‖ := by
      have hint_a : IntegrableOn (fun y => ‖η y‖ ^ 2 + phiWell (a + η y)) (unitCell n) volume := by
        refine hL2.norm.integrable_sq.add ?_
        refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
        · have hcont : Continuous (phiWell (n := n)) := by
            unfold phiWell
            exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
              continuous_const
          exact hcont.comp_aestronglyMeasurable ((memLp_const a).add hL2).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
      have hint_b : IntegrableOn (fun y => ‖η y‖ ^ 2 + phiWell (b + η y)) (unitCell n) volume := by
        refine hL2.norm.integrable_sq.add ?_
        refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
        · have hcont : Continuous (phiWell (n := n)) := by
            unfold phiWell
            exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
              continuous_const
          exact hcont.comp_aestronglyMeasurable ((memLp_const b).add hL2).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
      rw [← integral_sub hint_a hint_b]
      calc
        ∫ y in unitCell n, ((‖η y‖ ^ 2 + phiWell (a + η y)) - (‖η y‖ ^ 2 + phiWell (b + η y)))
            ≤ ∫ _ in unitCell n, (2 * Real.sqrt 2 * ‖a - b‖) := by
              refine setIntegral_mono_on (hint_a.sub hint_b)
                (integrableOn_const (hs := hfin))
                (measurableSet_unitCell n) fun y _ => ?_
              have hsub : (‖η y‖ ^ 2 + phiWell (a + η y)) - (‖η y‖ ^ 2 + phiWell (b + η y)) =
                  phiWell (a + η y) - phiWell (b + η y) := by ring
              rw [hsub]
              have hlip := phiWell_sub_le (b + η y) (a + η y)
              simpa [add_sub_add_right_eq_sub, norm_sub_rev] using hlip
        _ = 2 * Real.sqrt 2 * ‖a - b‖ := by simp [volume_real_unitCell]
    unfold symDivQuasiconvexEnvelope
    linarith
  rw [abs_sub_le_iff]
  constructor
  · exact hkey τ₁ τ₂
  · rw [norm_sub_rev]
    exact hkey τ₂ τ₁

lemma continuous_symDivQuasiconvexEnvelope {n : ℕ} (hn : n ≠ 0) :
    Continuous (symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell) := by
  let h : SymMat n → ℝ := fun τ =>
    symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ - ‖τ‖ ^ 2
  have hh_cont : Continuous h := by
    rw [Metric.continuous_iff]
    intro τ ε hε
    refine ⟨ε / (2 * Real.sqrt 2 + 1), by positivity, fun τ' hdist => ?_⟩
    have hlip := symDivQuasiconvexEnvelope_sub_norm_sq_lipschitz hn τ' τ
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hdist
    have hpos : 0 < 2 * Real.sqrt 2 + 1 := by positivity
    have h1 : 2 * Real.sqrt 2 * ‖τ' - τ‖ ≤ (2 * Real.sqrt 2 + 1) * ‖τ' - τ‖ := by
      nlinarith [norm_nonneg (τ' - τ)]
    have h2 : (2 * Real.sqrt 2 + 1) * ‖τ' - τ‖ < ε := by
      rwa [lt_div_iff₀' hpos] at hdist
    linarith
  have heq : symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell =
      fun τ => h τ + ‖τ‖ ^ 2 := by
    ext τ
    simp [h]
  rw [heq]
  exact hh_cont.add (continuous_norm.pow 2)

lemma symDivQuasiconvexEnvelope_bounds {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    ‖τ‖ ^ 2 - 1 ≤ symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ ∧
      symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ ≤ ‖τ‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  have hfin : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
    rw [volume_unitCell]; exact ENNReal.one_ne_top
  constructor
  · have hne : ((fun η => ∫ y in unitCell n,
        twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y)) ''
        PeriodicDivFreeZeroMean n).Nonempty :=
      ⟨_, 0, zero_mem_PeriodicDivFreeZeroMean n, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨η, ⟨_, hL2, _, hmean⟩, rfl⟩
    have h1 : IntegrableOn (fun _ : Euc n => ‖τ‖ ^ 2) (unitCell n) volume :=
      integrableOn_const (hs := hfin)
    have h2 : IntegrableOn (fun y => 2 * inner ℝ τ (η y)) (unitCell n) volume :=
      ((memLp_clm_comp (innerSL ℝ τ) hL2).integrable one_le_two).const_mul 2
    have h3 : IntegrableOn (fun y => ‖η y‖ ^ 2) (unitCell n) volume := hL2.norm.integrable_sq
    have h4 : IntegrableOn (fun y => phiWell (τ + η y)) (unitCell n) volume := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
      · have hcont : Continuous (phiWell (n := n)) := by
          unfold phiWell
          exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
            continuous_const
        exact hcont.comp_aestronglyMeasurable ((memLp_const τ).add hL2).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
    have hint_F : IntegrableOn (fun y => twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y))
        (unitCell n) volume := by
      simp_rw [twoPhaseIntegrand_eq_add_phiWell hn, norm_add_sq_real]
      exact ((h1.add h2).add h3).add h4
    have h12 : IntegrableOn (fun y => ‖τ‖ ^ 2 + 2 * inner ℝ τ (η y)) (unitCell n) volume :=
      h1.add h2
    have hc1 : IntegrableOn (fun _ : Euc n => (1 : ℝ)) (unitCell n) volume :=
      integrableOn_const (hs := hfin)
    have hlb_int : IntegrableOn (fun y => (‖τ‖ ^ 2 + 2 * inner ℝ τ (η y)) - 1) (unitCell n) volume :=
      h12.sub hc1
    have hlb : ∀ y, (‖τ‖ ^ 2 + 2 * inner ℝ τ (η y)) - 1 ≤
        twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y) := by
      intro y
      rw [twoPhaseIntegrand_eq_add_phiWell hn, norm_add_sq_real]
      linarith [sq_nonneg ‖η y‖, neg_one_le_phiWell (τ + η y)]
    have hmono := setIntegral_mono_on hlb_int hint_F (measurableSet_unitCell n) fun y _ => hlb y
    rw [integral_sub h12 hc1, integral_add h1 h2, integral_const_mul,
      integral_unitCell_inner_eq_zero hL2 hmean τ] at hmono
    simp only [integral_const, volume_restrict_real_unitCell,
      smul_eq_mul, one_mul, mul_zero, add_zero] at hmono
    exact hmono
  · refine (symDivQuasiconvexEnvelope_le_twoPhaseIntegrand hn τ).trans ?_
    rw [twoPhaseIntegrand_eq_add_phiWell hn]
    linarith [phiWell_nonpos τ]

lemma integrableOn_symDivQuasiconvexEnvelope {n : ℕ} (hn : n ≠ 0) {Ω : Set (Euc n)}
    (hΩ : (volume : Measure (Euc n)) Ω ≠ ⊤)
    {τ : Euc n → SymMat n} (hτ : MemLp τ 2 (volume.restrict Ω)) :
    IntegrableOn (fun x => symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell (τ x))
      Ω volume := by
  have hmeas : AEStronglyMeasurable
      (fun x => symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell (τ x))
      (volume.restrict Ω) :=
    (continuous_symDivQuasiconvexEnvelope hn).comp_aestronglyMeasurable hτ.aestronglyMeasurable
  have hdom : IntegrableOn (fun x => ‖τ x‖ ^ 2 + 1) Ω volume :=
    hτ.norm.integrable_sq.add (integrableOn_const (hs := hΩ))
  refine hdom.mono' hmeas ?_
  filter_upwards with x
  have hb := symDivQuasiconvexEnvelope_bounds hn (τ x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [sq_nonneg ‖τ x‖]

lemma interiorMinorant_le_QF {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {τtilde : SymMat n}
    (htr : 1 ≤ (2 * (1 - lam)) / (2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - lam)) *
      (symTrace τtilde) ^ 2)
    (τ : SymMat n) :
    interiorMinorant n lam τtilde τ ≤
      symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ := by
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  have hfin : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
    rw [volume_unitCell]; exact ENNReal.one_ne_top
  have hn0 : n ≠ 0 := by omega
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne : ((fun η => ∫ y in unitCell n,
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y)) ''
      PeriodicDivFreeZeroMean n).Nonempty :=
    ⟨_, 0, zero_mem_PeriodicDivFreeZeroMean n, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨η, hη, rfl⟩
  have hmt := periodic_divFree_murat_tartar hη
  rcases hη with ⟨_, hL2, _, hmean⟩
  set ξ : SymMat n := τ - τtilde
  have hident : ∀ y : Euc n,
      interiorMinorant n lam τtilde (τ + η y) =
        (interiorMinorant n lam τtilde τ +
          (2 * inner ℝ (τtilde + ξ) (η y) -
            (2 * (1 - lam) / ((n : ℝ) - 1) * symTrace ξ) * symTrace (η y))) +
          (‖η y‖ ^ 2 - (1 - lam) / ((n : ℝ) - 1) * (symTrace (η y)) ^ 2) := by
    intro y
    have hsub : τ + η y - τtilde = ξ + η y := by simp [ξ]; abel
    unfold interiorMinorant
    rw [hsub, inner_add_right, norm_add_sq_real, symTrace_add, inner_add_left]
    ring
  have hL2_tr : MemLp (fun y => symTrace (η y)) 2 (volume.restrict (unitCell n)) := by
    have heq : (fun y => symTrace (η y)) = fun y => inner ℝ (symId n) (η y) := by
      ext y; rw [real_inner_comm, ← symTrace_eq_inner_symId]
    rw [heq]
    exact memLp_clm_comp (innerSL ℝ (symId n)) hL2
  have hint_tr : IntegrableOn (fun y => symTrace (η y)) (unitCell n) volume :=
    hL2_tr.integrable one_le_two
  have hint_tr_sq : IntegrableOn (fun y => (symTrace (η y)) ^ 2) (unitCell n) volume := by
    change Integrable (fun y => (symTrace (η y)) ^ 2) (volume.restrict (unitCell n))
    simpa [Real.norm_eq_abs, sq_abs] using hL2_tr.norm.integrable_sq
  have hint_c : IntegrableOn (fun _ : Euc n => interiorMinorant n lam τtilde τ)
      (unitCell n) volume := integrableOn_const (hs := hfin)
  have hint_lin1 : IntegrableOn (fun y => 2 * inner ℝ (τtilde + ξ) (η y)) (unitCell n) volume :=
    ((memLp_clm_comp (innerSL ℝ (τtilde + ξ)) hL2).integrable one_le_two).const_mul 2
  have hint_lin2 : IntegrableOn
      (fun y => (2 * (1 - lam) / ((n : ℝ) - 1) * symTrace ξ) * symTrace (η y))
      (unitCell n) volume := hint_tr.const_mul _
  have hint_lin : IntegrableOn (fun y => 2 * inner ℝ (τtilde + ξ) (η y) -
      (2 * (1 - lam) / ((n : ℝ) - 1) * symTrace ξ) * symTrace (η y)) (unitCell n) volume :=
    hint_lin1.sub hint_lin2
  have hint_cl : IntegrableOn (fun y => interiorMinorant n lam τtilde τ +
      (2 * inner ℝ (τtilde + ξ) (η y) -
        (2 * (1 - lam) / ((n : ℝ) - 1) * symTrace ξ) * symTrace (η y)))
      (unitCell n) volume := hint_c.add hint_lin
  have hint_quad : IntegrableOn (fun y => ‖η y‖ ^ 2 -
      (1 - lam) / ((n : ℝ) - 1) * (symTrace (η y)) ^ 2) (unitCell n) volume :=
    hL2.norm.integrable_sq.sub (hint_tr_sq.const_mul _)
  have hint_F : IntegrableOn (fun y => twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y))
      (unitCell n) volume := by
    simp_rw [twoPhaseIntegrand_eq_add_phiWell hn0]
    refine ((memLp_const τ).add hL2).norm.integrable_sq.add ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
    · have hcont : Continuous (phiWell (n := n)) := by
        unfold phiWell
        exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
          continuous_const
      exact hcont.comp_aestronglyMeasurable ((memLp_const τ).add hL2).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
  have hint_min : IntegrableOn (fun y => interiorMinorant n lam τtilde (τ + η y))
      (unitCell n) volume := by
    simp_rw [hident]
    exact hint_cl.add hint_quad
  have hmono := setIntegral_mono_on hint_min hint_F (measurableSet_unitCell n) fun y _ =>
    interiorMinorant_le_twoPhaseIntegrand hn hlam1 htr (τ + η y)
  simp_rw [hident] at hmono
  rw [integral_add hint_cl hint_quad, integral_add hint_c hint_lin,
    integral_sub hint_lin1 hint_lin2,
    integral_const_mul, integral_const_mul,
    integral_unitCell_inner_eq_zero hL2 hmean (τtilde + ξ),
    show ∫ y in unitCell n, symTrace (η y) = 0 by
      have heq : (fun y => symTrace (η y)) = fun y => inner ℝ (symId n) (η y) := by
        ext y; rw [real_inner_comm, ← symTrace_eq_inner_symId]
      rw [heq]
      exact integral_unitCell_inner_eq_zero hL2 hmean (symId n),
    integral_sub hL2.norm.integrable_sq (hint_tr_sq.const_mul _), integral_const_mul] at hmono
  simp only [integral_const, volume_restrict_real_unitCell,
    smul_eq_mul, one_mul, mul_zero, sub_zero, add_zero] at hmono
  have hquad_nn : 0 ≤ (∫ y in unitCell n, ‖η y‖ ^ 2) -
      (1 - lam) / ((n : ℝ) - 1) * (∫ y in unitCell n, (symTrace (η y)) ^ 2) := by
    have hdiv_mt : (∫ y in unitCell n, (symTrace (η y)) ^ 2) / ((n : ℝ) - 1) ≤
        ∫ y in unitCell n, ‖η y‖ ^ 2 := by
      rw [div_le_iff₀ hn1]
      linarith
    have hnn : 0 ≤ ∫ y in unitCell n, ‖η y‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_unitCell n) fun y _ => sq_nonneg _
    have h1lam : 0 < 1 - lam := by linarith
    have heq1 : (1 - lam) / ((n : ℝ) - 1) * ∫ y in unitCell n, (symTrace (η y)) ^ 2 =
        (1 - lam) * ((∫ y in unitCell n, (symTrace (η y)) ^ 2) / ((n : ℝ) - 1)) := by ring
    rw [heq1]
    nlinarith
  dsimp only
  linarith

lemma collarMinorant_le_QF {n : ℕ} (hn : n ≠ 0) {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) {τ₀ : SymMat n}
    (hτ₀ : (2 + eps) / (2 * eps) ≤ ‖τ₀‖ ^ 2) (τ : SymMat n) :
    collarMinorant eps τ₀ τ ≤
      symDivQuasiconvexEnvelope n muA (kappaA n) muB (kappaB n) ell τ := by
  have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
  have hfin : (volume : Measure (Euc n)) (unitCell n) ≠ ⊤ := by
    rw [volume_unitCell]; exact ENNReal.one_ne_top
  have hne : ((fun η => ∫ y in unitCell n,
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y)) ''
      PeriodicDivFreeZeroMean n).Nonempty :=
    ⟨_, 0, zero_mem_PeriodicDivFreeZeroMean n, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨η, ⟨_, hL2, _, hmean⟩, rfl⟩
  set ξ : SymMat n := τ - τ₀
  have hident : ∀ y : Euc n,
      collarMinorant eps τ₀ (τ + η y) =
        (collarMinorant eps τ₀ τ +
          2 * inner ℝ (τ₀ + (1 - eps) • ξ) (η y)) +
          (1 - eps) * ‖η y‖ ^ 2 := by
    intro y
    have hsub : τ + η y - τ₀ = ξ + η y := by simp [ξ]; abel
    unfold collarMinorant
    rw [hsub, inner_add_right, norm_add_sq_real, inner_add_left, symMat_inner_smul_left]
    ring
  have hint_c : IntegrableOn (fun _ : Euc n => collarMinorant eps τ₀ τ) (unitCell n) volume :=
    integrableOn_const (hs := hfin)
  have hint_lin : IntegrableOn (fun y => 2 * inner ℝ (τ₀ + (1 - eps) • ξ) (η y))
      (unitCell n) volume :=
    ((memLp_clm_comp (innerSL ℝ (τ₀ + (1 - eps) • ξ)) hL2).integrable one_le_two).const_mul 2
  have hint_cl : IntegrableOn
      (fun y => collarMinorant eps τ₀ τ + 2 * inner ℝ (τ₀ + (1 - eps) • ξ) (η y))
      (unitCell n) volume := hint_c.add hint_lin
  have hint_quad : IntegrableOn (fun y => (1 - eps) * ‖η y‖ ^ 2) (unitCell n) volume :=
    hL2.norm.integrable_sq.const_mul (1 - eps)
  have hint_F : IntegrableOn (fun y => twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell (τ + η y))
      (unitCell n) volume := by
    simp_rw [twoPhaseIntegrand_eq_add_phiWell hn]
    refine ((memLp_const τ).add hL2).norm.integrable_sq.add ?_
    refine (integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono' ?_ ?_
    · have hcont : Continuous (phiWell (n := n)) := by
        unfold phiWell
        exact (continuous_const.mul (continuous_norm.pow 2) |>.sub continuous_const).min
          continuous_const
      exact hcont.comp_aestronglyMeasurable ((memLp_const τ).add hL2).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨neg_one_le_phiWell _, (phiWell_nonpos _).trans zero_le_one⟩
  have hint_min : IntegrableOn (fun y => collarMinorant eps τ₀ (τ + η y)) (unitCell n) volume := by
    simp_rw [hident]
    exact hint_cl.add hint_quad
  have hmono := setIntegral_mono_on hint_min hint_F (measurableSet_unitCell n) fun y _ =>
    collarMinorant_le_twoPhaseIntegrand hn heps0 hτ₀ (τ + η y)
  simp_rw [hident] at hmono
  rw [integral_add hint_cl hint_quad, integral_add hint_c hint_lin,
    integral_const_mul, integral_unitCell_inner_eq_zero hL2 hmean (τ₀ + (1 - eps) • ξ),
    integral_const_mul] at hmono
  simp only [integral_const, volume_restrict_real_unitCell,
    smul_eq_mul, one_mul, mul_zero, add_zero] at hmono
  have hnn : 0 ≤ (1 - eps) * ∫ y in unitCell n, ‖η y‖ ^ 2 :=
    mul_nonneg (by linarith) (setIntegral_nonneg (measurableSet_unitCell n) fun y _ => sq_nonneg _)
  dsimp only
  linarith

lemma compact_divFree_murat_tartar {n : ℕ} {R : ℝ} (hR : 0 < R)
    {ζ : Euc n → SymMat n} (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_supp : HasCompactSupport ζ) (hζ_in : tsupport ζ ⊆ Metric.ball (0 : Euc n) R)
    (hζ_div : IsDivEq (Metric.ball (0 : Euc n) R) ζ 0) :
    ∫ x in Metric.ball (0 : Euc n) R, (symTrace (ζ x)) ^ 2 ≤
      ((n : ℝ) - 1) * ∫ x in Metric.ball (0 : Euc n) R, ‖ζ x‖ ^ 2 := by
  by_cases hempty : (tsupport ζ).Nonempty
  · obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
      hζ_supp.exists_isMaxOn hempty continuous_norm.continuousOn
    have hrmax_lt : ‖x_max‖ < R := by
      have := hζ_in hx_max_mem
      simpa [Metric.mem_ball, dist_zero_right] using this
    let rIn : ℝ := (‖x_max‖ + R) / 2
    let rOut : ℝ := (rIn + R) / 2
    have hrIn_pos : 0 < rIn := by
      have := norm_nonneg x_max
      dsimp only [rIn]
      linarith
    have hrIn_lt_rOut : rIn < rOut := by
      dsimp only [rIn, rOut]
      linarith
    have hrOut_lt_R : rOut < R := by
      dsimp only [rIn, rOut]
      linarith
    let χ : ContDiffBump (0 : Euc n) := ⟨rIn, rOut, hrIn_pos, hrIn_lt_rOut⟩
    have hχ_one_nhd : ∀ x ∈ tsupport ζ, ∀ᶠ z in 𝓝 x, χ z = 1 := by
      intro x hx
      have hle : ‖x‖ ≤ ‖x_max‖ := hx_max hx
      have hlt : ‖x‖ < rIn := by
        dsimp only [rIn]
        linarith
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : Euc n) rIn by
        simpa [Metric.mem_ball, dist_zero_right] using hlt)] with z hz
      exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    have hχ_tsupp : tsupport χ ⊆ Metric.ball (0 : Euc n) R := by
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball hrOut_lt_R
    have hζ_zero_outside : ∀ x, x ∉ tsupport ζ → ζ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport hx
    have hζ_mean : ∫ x in Metric.ball (0 : Euc n) R, ζ x = 0 := by
      ext ⟨i, j⟩
      let L : SymMat n →L[ℝ] ℝ := (EuclideanSpace.proj (i, j)).comp (symSubmodule n).subtypeL
      have hζ_int : IntegrableOn ζ (Metric.ball (0 : Euc n) R) volume :=
        (hζ_smooth.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Euc n) R)).mono_set Metric.ball_subset_closedBall
      have hcomm := L.integral_comp_comm hζ_int
      change L (∫ x in Metric.ball (0 : Euc n) R, ζ x) = 0
      rw [← hcomm]
      let φ : Euc n → Euc n := fun x =>
        (χ x * x j) • EuclideanSpace.basisFun (Fin n) ℝ i
      have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
        (χ.contDiff.mul (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).contDiff).smul contDiff_const
      have hφ_supp : HasCompactSupport φ :=
        (χ.hasCompactSupport.mul_right).smul_right
      have hφ_in : tsupport φ ⊆ Metric.ball (0 : Euc n) R := by
        refine (tsupport_smul_subset_left (fun x => χ x * x j) _).trans ?_
        exact (tsupport_mul_subset_left (f := (χ : Euc n → ℝ)) (g := fun x => x j)).trans hχ_tsupp
      have h0 := hζ_div φ ⟨hφ_smooth, hφ_supp, hφ_in⟩
      simp only [Pi.zero_apply, inner_zero_left, integral_zero] at h0
      have hpair : ∀ x ∈ Metric.ball (0 : Euc n) R,
          stressGradPair (ζ x) (fderiv ℝ φ x) = L (ζ x) := by
        intro x _
        by_cases hx : x ∈ tsupport ζ
        · have heq : φ =ᶠ[𝓝 x] fun z => z j • EuclideanSpace.basisFun (Fin n) ℝ i := by
            filter_upwards [hχ_one_nhd x hx] with z hz
            simp [φ, hz]
          rw [heq.fderiv_eq]
          have hd : HasFDerivAt (fun z : Euc n => z j • EuclideanSpace.basisFun (Fin n) ℝ i)
              ((EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ i)) x :=
            (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ).hasFDerivAt.smul_const _
          rw [hd.fderiv]
          unfold stressGradPair
          simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
          have hb : ∀ (a b : Fin n),
              (EuclideanSpace.basisFun (Fin n) ℝ a) b = if b = a then (1 : ℝ) else 0 := by
            intro a b
            simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
          have hp : ∀ a : Fin n,
              (EuclideanSpace.proj j : Euc n →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin n) ℝ a) =
                if j = a then (1 : ℝ) else 0 := by
            intro a
            simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
          simp_rw [hb, hp]
          simp [L]
        · rw [hζ_zero_outside x hx]
          simp [stressGradPair, L]
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpair] at h0
      exact h0
    let c0 : Euc n := WithLp.toLp 2 (fun _ : Fin n => (1 / 2 : ℝ))
    let scale : ℝ := 4 * R
    have hscale_pos : 0 < scale := by positivity
    let fracEuc : Euc n → Euc n := fun y => WithLp.toLp 2 (fun m => Int.fract (y m))
    let tildeZeta : Euc n → SymMat n := fun y => ζ (scale • (fracEuc y - c0))
    have htilde_per : IsPeriodicAE tildeZeta := by
      intro k
      refine Filter.Eventually.of_forall fun y => ?_
      have hfrac : fracEuc (y + intShift k) = fracEuc y := by
        ext m
        simp [fracEuc, intShift, Int.fract_add_intCast]
      simp [tildeZeta, hfrac]
    have htilde_on_unit : ∀ y ∈ unitCell n, tildeZeta y = ζ (scale • (y - c0)) := by
      intro y hy
      have hfrac : fracEuc y = y := by
        ext m
        have hm := hy m
        simp [fracEuc, Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩]
      simp [tildeZeta, hfrac]
    have hmap_in : ∀ y : Euc n, scale • (y - c0) ∈ Metric.ball (0 : Euc n) R → y ∈ unitCell n := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hscale_pos.le] at hy
      have hdist : ‖y - c0‖ < 1 / 4 := by
        dsimp only [scale] at hy
        nlinarith
      intro m
      have hm : |y m - 1 / 2| < 1 / 4 := by
        have h1 := PiLp.norm_apply_le (y - c0) m
        simp only [PiLp.sub_apply, c0, Real.norm_eq_abs] at h1
        exact lt_of_le_of_lt h1 hdist
      rw [abs_lt] at hm
      constructor <;> linarith
    have htilde_L2 : MemLp tildeZeta 2 (volume.restrict (unitCell n)) := by
      have : IsFiniteMeasure (volume.restrict (unitCell n)) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_unitCell]; exact ENNReal.one_lt_top⟩
      have hcont : Continuous (fun y : Euc n => ζ (scale • (y - c0))) :=
        hζ_smooth.continuous.comp ((continuous_id.sub continuous_const).const_smul scale)
      obtain ⟨M, hM⟩ := hζ_smooth.continuous.bounded_above_of_compact_support hζ_supp
      have hbdd : MemLp (fun y : Euc n => ζ (scale • (y - c0))) 2 (volume.restrict (unitCell n)) :=
        MemLp.of_bound hcont.aestronglyMeasurable M (Filter.Eventually.of_forall fun y => hM _)
      exact hbdd.ae_eq (ae_restrict_of_forall_mem (measurableSet_unitCell n) fun y hy =>
        (htilde_on_unit y hy).symm)
    have hchange : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        (g : SymMat n → E), g 0 = 0 →
        ∫ y in unitCell n, g (tildeZeta y) =
          (scale ^ n)⁻¹ • ∫ x in Metric.ball (0 : Euc n) R, g (ζ x) := by
      intro E _ _ g hg0
      rw [setIntegral_congr_fun (measurableSet_unitCell n) fun y hy => by
        rw [htilde_on_unit y hy]]
      have heq1 : ∫ y in unitCell n, g (ζ (scale • (y - c0))) =
          ∫ y, g (ζ (scale • (y - c0))) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have hnotB : scale • (y - c0) ∉ Metric.ball (0 : Euc n) R := fun h => hy (hmap_in y h)
        have hnotS : scale • (y - c0) ∉ tsupport ζ := fun h => hnotB (hζ_in h)
        rw [hζ_zero_outside _ hnotS, hg0]
      have heq2 : ∫ x in Metric.ball (0 : Euc n) R, g (ζ x) = ∫ x, g (ζ x) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hnotS : x ∉ tsupport ζ := fun h => hx (hζ_in h)
        rw [hζ_zero_outside _ hnotS, hg0]
      rw [heq1, heq2]
      have hshift : ∫ y : Euc n, g (ζ (scale • (y - c0))) = ∫ y : Euc n, g (ζ (scale • y)) :=
        MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun y => g (ζ (scale • y))) c0
      rw [hshift, MeasureTheory.Measure.integral_comp_smul volume (fun x => g (ζ x)) scale]
      simp [abs_of_pos hscale_pos]
    have htilde_mean : ∫ y in unitCell n, tildeZeta y = 0 := by
      have h1 := hchange (SymMat n) id rfl
      change ∫ y in unitCell n, id (tildeZeta y) = 0
      rw [h1]
      change (scale ^ n)⁻¹ • ∫ x in Metric.ball (0 : Euc n) R, ζ x = 0
      rw [hζ_mean, smul_zero]
    have htilde_div : IsDivEq Set.univ tildeZeta 0 := by
      intro φ ⟨hφ_smooth, hφ_supp, _⟩
      simp only [Pi.zero_apply, inner_zero_left, integral_zero]
      rw [Measure.restrict_univ]
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y ∈ tsupport φ, ∀ m : Fin n, |y m| < (N : ℝ) := by
        by_cases hφe : (tsupport φ).Nonempty
        · obtain ⟨y0, _, hy0⟩ := hφ_supp.exists_isMaxOn hφe continuous_norm.continuousOn
          refine ⟨Nat.floor ‖y0‖ + 2, fun y hy m => ?_⟩
          have h1 : |y m| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y m
          have h2 : ‖y‖ ≤ ‖y0‖ := hy0 hy
          have h3 : ‖y0‖ < (Nat.floor ‖y0‖ + 1 : ℝ) := Nat.lt_floor_add_one ‖y0‖
          push_cast
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hφe
          exact ⟨1, fun y hy => by simp [hφe] at hy⟩
      let box : Finset (Fin n → ℤ) :=
        Fintype.piFinset fun _ : Fin n => Finset.Icc (-(N : ℤ)) (N : ℤ)
      let U : Set (Euc n) := ⋃ k ∈ box, (fun y => y + intShift k) '' unitCell n
      have hdisj : Set.PairwiseDisjoint (box : Set (Fin n → ℤ))
          (fun k => (fun y => y + intShift k) '' unitCell n) := by
        intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
        apply hne
        ext i
        have hci : y₁ i + (k₁ i : ℝ) = y₂ i + (k₂ i : ℝ) := by
          have := congr_arg (fun w : Euc n => w i) heq.symm
          simpa [intShift] using this
        rcases hy₁ i with ⟨h1a, h1b⟩
        rcases hy₂ i with ⟨h2a, h2b⟩
        have hdiff : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        have hcast : ((k₁ i - k₂ i : ℤ) : ℝ) = (k₁ i : ℝ) - (k₂ i : ℝ) := by push_cast; rfl
        rw [← hcast, ← Int.cast_abs] at hdiff
        have habs : |k₁ i - k₂ i| < 1 := by exact_mod_cast hdiff
        have hlt := abs_lt.mp habs
        omega
      have hmeas_shift : ∀ k : Fin n → ℤ,
          MeasurableSet ((fun y : Euc n => y + intShift k) '' unitCell n) := fun k =>
        (measurableEmbedding_addRight (intShift k)).measurableSet_image.mpr (measurableSet_unitCell n)
      have hDφ_cont : Continuous (fderiv ℝ φ) := hφ_smooth.continuous_fderiv (by simp)
      have hDφ_supp : HasCompactSupport (fderiv ℝ φ) := hφ_supp.fderiv ℝ
      obtain ⟨C, hC⟩ := hDφ_cont.bounded_above_of_compact_support hDφ_supp
      have hint_shift : ∀ k ∈ box,
          IntegrableOn (fun y => stressGradPair (tildeZeta y) (fderiv ℝ φ y))
            ((fun y => y + intShift k) '' unitCell n) volume := by
        intro k _
        have hvol : (volume : Measure (Euc n)) ((fun y => y + intShift k) '' unitCell n) ≠ ⊤ := by
          rw [volume_shift_unitCell k]
          exact ENNReal.one_ne_top
        have hL2k := memLp_periodic_shift htilde_per htilde_L2 k
        exact integrableOn_stressGradPair_of_memLp_bounded (hmeas_shift k) hvol hL2k hDφ_cont
          (fun x _ => hC x)
      have hae_zero : ∀ᵐ y ∂(volume : Measure (Euc n)), y ∉ U →
          stressGradPair (tildeZeta y) (fderiv ℝ φ y) = 0 := by
        have hnull : (volume : Measure (Euc n))
            (⋃ i : Fin n, ⋃ m : ℤ, { y : Euc n | y i = (m : ℝ) }) = 0 :=
          measure_iUnion_null fun i => measure_iUnion_null fun m => volume_coord_eq_zero i (m : ℝ)
        have hae_nint : ∀ᵐ y ∂(volume : Measure (Euc n)), ∀ (i : Fin n) (m : ℤ), y i ≠ (m : ℝ) := by
          rw [ae_iff]
          have hsub : { y : Euc n | ¬ ∀ (i : Fin n) (m : ℤ), y i ≠ (m : ℝ) } ⊆
              ⋃ i : Fin n, ⋃ m : ℤ, { y : Euc n | y i = (m : ℝ) } := by
            intro y hy
            push Not at hy
            obtain ⟨i, m, hm⟩ := hy
            exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, hm⟩⟩
          exact measure_mono_null hsub hnull
        filter_upwards [hae_nint] with y hynint hnotU
        by_cases hmem : y ∈ tsupport φ
        · exfalso
          apply hnotU
          let k : Fin n → ℤ := fun m => ⌊y m⌋
          have hk : k ∈ box := by
            simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
            intro m
            have hm := hN y hmem m
            rw [abs_lt] at hm
            constructor
            · exact Int.le_floor.mpr (by exact_mod_cast hm.1.le)
            · exact le_of_lt (Int.floor_lt.mpr (by exact_mod_cast hm.2))
          refine Set.mem_biUnion hk ⟨y - intShift k, ?_, by simp⟩
          intro m
          have hge := Int.floor_le (y m)
          have hlt := Int.lt_floor_add_one (y m)
          have hne := hynint m ⌊y m⌋
          simp only [PiLp.sub_apply, intShift, k, Set.mem_Ioo]
          constructor
          · exact sub_pos.mpr (lt_of_le_of_ne hge hne.symm)
          · linarith
        · have hnot_df : y ∉ tsupport (fderiv ℝ φ) := fun h => hmem (tsupport_fderiv_subset ℝ h)
          rw [image_eq_zero_of_notMem_tsupport hnot_df]
          simp [stressGradPair]
      rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hae_zero,
        integral_biUnion_finset box (fun k _ => hmeas_shift k) hdisj hint_shift]
      apply Finset.sum_eq_zero
      intro k _
      rw [(measurePreserving_add_right (volume : Measure (Euc n)) (intShift k)).setIntegral_image_emb
        (measurableEmbedding_addRight (intShift k)) _ (unitCell n)]
      have hcongr : ∀ y ∈ unitCell n,
          stressGradPair (tildeZeta (y + intShift k)) (fderiv ℝ φ (y + intShift k)) =
          stressGradPair (ζ (scale • (y - c0))) (fderiv ℝ φ (y + intShift k)) := by
        intro y hy
        have hfrac : fracEuc (y + intShift k) = y := by
          ext m
          have hm := hy m
          simp [fracEuc, intShift, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩]
        simp [tildeZeta, hfrac]
      rw [setIntegral_congr_fun (measurableSet_unitCell n) hcongr]
      have hfull : ∫ y in unitCell n,
          stressGradPair (ζ (scale • (y - c0))) (fderiv ℝ φ (y + intShift k)) =
          ∫ y, stressGradPair (ζ (scale • (y - c0))) (fderiv ℝ φ (y + intShift k)) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have hnotB : scale • (y - c0) ∉ Metric.ball (0 : Euc n) R := fun h => hy (hmap_in y h)
        have hnotS : scale • (y - c0) ∉ tsupport ζ := fun h => hnotB (hζ_in h)
        rw [hζ_zero_outside _ hnotS]
        simp [stressGradPair]
      rw [hfull]
      have hshift : ∫ y, stressGradPair (ζ (scale • (y - c0))) (fderiv ℝ φ (y + intShift k)) =
          ∫ y, stressGradPair (ζ (scale • y)) (fderiv ℝ φ (y + c0 + intShift k)) := by
        have := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Euc n)))
          (fun y => stressGradPair (ζ (scale • y)) (fderiv ℝ φ (y + c0 + intShift k))) c0
        simpa [sub_add_cancel] using this
      have hrew : (fun y : Euc n =>
          stressGradPair (ζ (scale • y)) (fderiv ℝ φ (y + c0 + intShift k))) =
          fun y : Euc n =>
            stressGradPair (ζ (scale • y))
              (fderiv ℝ φ (scale⁻¹ • (scale • y) + c0 + intShift k)) := by
        ext y
        simp [inv_smul_smul₀ hscale_pos.ne']
      rw [hshift, hrew, MeasureTheory.Measure.integral_comp_smul volume
        (fun x => stressGradPair (ζ x) (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k))) scale]
      suffices hinner : ∫ x, stressGradPair (ζ x)
          (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k)) = 0 by
        rw [hinner, smul_zero]
      let ψk : Euc n → Euc n := fun x =>
        χ x • φ (scale⁻¹ • x + c0 + intShift k)
      have hψk_smooth : ContDiff ℝ (⊤ : ℕ∞) ψk :=
        χ.contDiff.smul (hφ_smooth.comp
          (((contDiff_id.const_smul scale⁻¹).add contDiff_const).add contDiff_const))
      have hψk_supp : HasCompactSupport ψk := χ.hasCompactSupport.smul_right
      have hψk_in : tsupport ψk ⊆ Metric.ball (0 : Euc n) R :=
        (tsupport_smul_subset_left (χ : Euc n → ℝ) _).trans hχ_tsupp
      have h0k := hζ_div ψk ⟨hψk_smooth, hψk_supp, hψk_in⟩
      simp only [Pi.zero_apply, inner_zero_left, integral_zero] at h0k
      have heq_B : ∫ x, stressGradPair (ζ x) (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k)) =
          ∫ x in Metric.ball (0 : Euc n) R,
            stressGradPair (ζ x) (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k)) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hnotS : x ∉ tsupport ζ := fun h => hx (hζ_in h)
        rw [hζ_zero_outside _ hnotS]
        simp [stressGradPair]
      rw [heq_B]
      have hpair_k : ∀ x ∈ Metric.ball (0 : Euc n) R,
          stressGradPair (ζ x) (fderiv ℝ ψk x) =
            scale⁻¹ * stressGradPair (ζ x) (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k)) := by
        intro x _
        by_cases hx : x ∈ tsupport ζ
        · have heq : ψk =ᶠ[𝓝 x] fun z => φ (scale⁻¹ • z + c0 + intShift k) := by
            filter_upwards [hχ_one_nhd x hx] with z hz
            simp [ψk, hz]
          rw [heq.fderiv_eq]
          have hd_aff : HasFDerivAt (fun z : Euc n => scale⁻¹ • z + c0 + intShift k)
              (scale⁻¹ • ContinuousLinearMap.id ℝ (Euc n)) x :=
            (((hasFDerivAt_id x).const_smul scale⁻¹).add_const c0).add_const (intShift k)
          have hd_comp := ((hφ_smooth.differentiable (by simp) _).hasFDerivAt).comp x hd_aff
          change stressGradPair (ζ x)
            (fderiv ℝ (φ ∘ fun z : Euc n => scale⁻¹ • z + c0 + intShift k) x) = _
          rw [hd_comp.fderiv]
          have hclm : (fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k)).comp
              (scale⁻¹ • ContinuousLinearMap.id ℝ (Euc n)) =
              scale⁻¹ • fderiv ℝ φ (scale⁻¹ • x + c0 + intShift k) := by
            ext v
            simp
          rw [hclm, stressGradPair_smul_right]
        · rw [hζ_zero_outside x hx]
          simp [stressGradPair]
      rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpair_k, integral_const_mul] at h0k
      have hinv_ne : scale⁻¹ ≠ 0 := inv_ne_zero hscale_pos.ne'
      exact (mul_eq_zero.mp h0k).resolve_left hinv_ne
    have hmt := periodic_divFree_murat_tartar ⟨htilde_per, htilde_L2, htilde_div, htilde_mean⟩
    have hlhs := hchange ℝ (fun A => (symTrace A) ^ 2) (by simp [symTrace_zero])
    have hrhs := hchange ℝ (fun A => ‖A‖ ^ 2) (by simp)
    rw [hlhs, hrhs, smul_eq_mul, smul_eq_mul] at hmt
    have hfac_pos : 0 < (scale ^ n)⁻¹ := inv_pos.mpr (pow_pos hscale_pos n)
    have hmul : (scale ^ n)⁻¹ * ∫ x in Metric.ball (0 : Euc n) R, (symTrace (ζ x)) ^ 2 ≤
        (scale ^ n)⁻¹ * (((n : ℝ) - 1) * ∫ x in Metric.ball (0 : Euc n) R, ‖ζ x‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul hfac_pos
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hζ0 : ∀ x, ζ x = 0 := fun x => image_eq_zero_of_notMem_tsupport (by simp [hempty])
    simp [hζ0, symTrace_zero]

end AllaireCompliance
