module

public import MassGap.ScaleAnomaly.CouplingComparison
public import MassGap.WeakCoupling.RoughSpots

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings

namespace YMMassGap.ScaleAnomaly

section RoughBounds

lemma continuous_wilsonWeight4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) :
    Continuous (wilsonWeight4 (L := L) (T := T) β) := by
  rw [show wilsonWeight4 (L := L) (T := T) β = angleWeight β fun _ => 0 from funext (wilsonWeight4_eq_angle β)]
  exact continuous_angleWeight β _

def wilsonMeasure4 (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) : Measure (Config4 L T) :=
  (configHaar4 L T).withDensity fun U =>
    ENNReal.ofReal ((wilsonPartition4 L T β)⁻¹ * wilsonWeight4 β U)

lemma wilsonDensity_nonneg {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (U : Config4 L T) :
    0 ≤ (wilsonPartition4 L T β)⁻¹ * wilsonWeight4 β U :=
  mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos L T β).le) (Real.exp_pos _).le

lemma integral_wilsonMeasure4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) (F : Config4 L T → ℝ) :
    ∫ U, F U ∂wilsonMeasure4 L T β = wilsonExpect4 L T β F := by
  unfold wilsonMeasure4 wilsonExpect4
  have hm : Measurable fun U : Config4 L T => ENNReal.ofReal ((wilsonPartition4 L T β)⁻¹ * wilsonWeight4 β U) :=
    ((continuous_wilsonWeight4 β).measurable.const_mul _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  congr 1; funext U
  rw [ENNReal.toReal_ofReal (wilsonDensity_nonneg β U), smul_eq_mul]
  ring

instance {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) : IsProbabilityMeasure (wilsonMeasure4 L T β) := by
  refine ⟨?_⟩
  unfold wilsonMeasure4
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_config (continuous_wilsonWeight4 β)).const_mul _)
      (ae_of_all _ (wilsonDensity_nonneg β)), integral_const_mul]
  change ENNReal.ofReal ((wilsonPartition4 L T β)⁻¹ * wilsonPartition4 L T β) = 1
  rw [inv_mul_cancel₀ (wilsonPartition4_pos L T β).ne', ENNReal.ofReal_one]

lemma integrable_wilsonMeasure4 {L T : ℕ} [NeZero L] [NeZero T] (β : ℝ) {f : Config4 L T → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ U, |f U| ≤ C) : Integrable f (wilsonMeasure4 L T β) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

def classFactor (β φ s : ℝ) : ℝ := Real.exp (-(β * s)) * classFn β φ s

lemma classFactor_pos (β φ s : ℝ) : 0 < classFactor β φ s := mul_pos (Real.exp_pos _) (classFn_pos _ _ _)

lemma continuous_classFactor (β φ : ℝ) : Continuous (classFactor β φ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul (continuous_classFn β φ)

variable (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 ≤ β)
include hK hβ

theorem wilson4D_class_moment (A : Finset (Plaq4 (2 * K) (2 * K))) (φ : Plaq4 (2 * K) (2 * K) → ℝ) :
    wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, classFactor β (φ a) (plaqTrace a U)) ≤ 1 := by
  classical
  let α : Plaq4 (2 * K) (2 * K) → ℝ := fun a => if a ∈ A then φ a else 0
  have hpt : ∀ U : Config4 (2 * K) (2 * K),
      (∏ a ∈ A, classFactor β (φ a) (plaqTrace a U)) * wilsonWeight4 β U = angleWeight β α U := by
    intro U
    rw [wilsonWeight4_eq_angle]
    unfold angleWeight
    have h1 : ∏ a ∈ A, classFactor β (φ a) (plaqTrace a U) =
        ∏ a, if a ∈ A then classFactor β (φ a) (plaqTrace a U) else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [classFn_zero]
    simp only [α]
    split_ifs
    · unfold classFactor
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rw [classFn_zero, one_mul]
  unfold wilsonExpect4
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact inv_mul_le_one_of_le₀ (anglePartition_le hK hβ α) (wilsonPartition4_pos _ _ β).le

omit hK hβ in
lemma expect_mono {f g : Config4 (2 * K) (2 * K) → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hC : ∀ U, |f U| ≤ C) (hD : ∀ U, |g U| ≤ D) (h : ∀ U, f U ≤ g U) :
    wilsonExpect4 (2 * K) (2 * K) β f ≤ wilsonExpect4 (2 * K) (2 * K) β g := by
  rw [← integral_wilsonMeasure4, ← integral_wilsonMeasure4]
  exact integral_mono (integrable_wilsonMeasure4 β hf hC) (integrable_wilsonMeasure4 β hg hD) h

omit hK hβ in
lemma measurable_roughProd (η : ℝ) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    Measurable fun U : Config4 (2 * K) (2 * K) => ∏ a ∈ A, roughStep η (plaqTrace a U) :=
  Finset.measurable_prod _ fun a _ => (roughStep_measurable η).comp (continuous_plaqTrace a).measurable

omit hK hβ in
lemma abs_roughProd_le (η : ℝ) (A : Finset (Plaq4 (2 * K) (2 * K))) (U : Config4 (2 * K) (2 * K)) :
    |∏ a ∈ A, roughStep η (plaqTrace a U)| ≤ 1 := by
  rw [abs_of_nonneg (Finset.prod_nonneg fun a _ => roughStep_nonneg _ _)]
  exact prod_le_one_real _ _ (fun a _ => roughStep_nonneg _ _) fun a _ => roughStep_le_one _ _

theorem wilson4D_rough_of_factor {η φ r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, -1 ≤ s → η ≤ 1 - s → 1 ≤ r * classFactor β φ s) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, roughStep η (plaqTrace a U)) ≤ r ^ A.card := by
  have hc : Continuous fun U : Config4 (2 * K) (2 * K) =>
      r ^ A.card * ∏ a ∈ A, classFactor β φ (plaqTrace a U) :=
    continuous_const.mul (continuous_finsetProd _ fun a _ => (continuous_classFactor β φ).comp (continuous_plaqTrace a))
  obtain ⟨D, hD⟩ := exists_bound hc
  have hstep := expect_mono K (β := β) (measurable_roughProd K η A) hc.measurable (abs_roughProd_le K η A) hD
    fun U => by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine prod_le_prod_real _ _ _ (fun a _ => roughStep_nonneg _ _) fun a _ => ?_
      unfold roughStep
      split_ifs with hs
      · exact h _ (neg_le_of_abs_le (abs_plaqTrace_le_one a U)) hs
      · exact mul_nonneg hr (classFactor_pos _ _ _).le
  refine hstep.trans ?_
  have hmom := wilson4D_class_moment K hK hβ A fun _ => φ
  have hconst : wilsonExpect4 (2 * K) (2 * K) β
      (fun U => r ^ A.card * ∏ a ∈ A, classFactor β φ (plaqTrace a U)) =
      r ^ A.card * wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, classFactor β φ (plaqTrace a U)) := by
    rw [← integral_wilsonMeasure4, ← integral_wilsonMeasure4, integral_const_mul]
  rw [hconst]
  exact mul_le_of_le_one_right (pow_nonneg hr _) hmom

omit hK hβ [NeZero (2 * K)] in
def roughRate (β η : ℝ) : ℝ := min (Real.exp (-(2 * β * (η - 1)))) (classRate β η)

omit hK hβ [NeZero (2 * K)] in
lemma roughRate_pos (β η : ℝ) : 0 < roughRate β η := lt_min (Real.exp_pos _) (classRate_pos β η)

theorem wilson4D_rough_bound {η : ℝ} (hη : 0 ≤ η) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, roughStep η (plaqTrace a U)) ≤
      roughRate β η ^ A.card := by
  rcases min_cases (Real.exp (-(2 * β * (η - 1)))) (classRate β η) with h | h
  · unfold roughRate; rw [h.1]
    refine wilson4D_rough_of_factor K hK hβ (φ := Real.pi) (Real.exp_pos _).le (fun s _ hs => ?_) A
    unfold classFactor
    rw [classFn_pi, ← Real.exp_add, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  · unfold roughRate; rw [h.1]
    refine wilson4D_rough_of_factor K hK hβ (φ := Real.arccos (1 - η)) (classRate_pos β η).le
      (fun s hs0 hs => ?_) A
    exact one_le_classRate_mul hβ hη (by linarith) hs0 hs

theorem wilson4D_large_field_bound {η : ℝ} (hη : 0 ≤ η) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, roughStep η (plaqTrace a U)) ≤
      ((1 + 4 * (β * η)) * Real.exp (-(β * η))) ^ A.card := by
  have hx : 0 ≤ β * η := mul_nonneg hβ hη
  refine wilson4D_rough_of_factor K hK hβ (φ := Real.arccos (1 - η)) (by positivity) (fun s hs0 hs => ?_) A
  have h2 : η ≤ 2 := by linarith
  exact (one_le_classRate_mul hβ hη h2 hs0 hs).trans
    (mul_le_mul_of_nonneg_right (classRate_le hβ hη h2) (classFactor_pos _ _ _).le)

omit hK hβ [NeZero (2 * K)] in
def roughSet {L T : ℕ} [NeZero L] [NeZero T] (η : ℝ) (a : Plaq4 L T) : Set (Config4 L T) :=
  {U | η ≤ 1 - plaqTrace a U}

omit hK hβ [NeZero (2 * K)] in
lemma measurableSet_roughSet {L T : ℕ} [NeZero L] [NeZero T] (η : ℝ) (a : Plaq4 L T) :
    MeasurableSet (roughSet η a) :=
  measurableSet_le measurable_const (continuous_const.sub (continuous_plaqTrace a)).measurable

omit hK hβ in
lemma measureReal_roughSet_eq {η : ℝ} (A : Finset (Plaq4 (2 * K) (2 * K))) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet η a) =
      wilsonExpect4 (2 * K) (2 * K) β (fun U => ∏ a ∈ A, roughStep η (plaqTrace a U)) := by
  have hset : MeasurableSet (⋂ a ∈ A, roughSet (L := 2 * K) (T := 2 * K) η a) :=
    Finset.measurableSet_biInter _ fun a _ => measurableSet_roughSet η a
  rw [← integral_wilsonMeasure4, ← integral_indicator_one hset]
  congr 1; funext U
  rw [show (1 : Config4 (2 * K) (2 * K) → ℝ) = fun _ => 1 from rfl,
    ← WeakCoupling.RoughSpots.prod_indicator_eq]
  exact Finset.prod_congr rfl fun a _ => by
    unfold roughStep
    by_cases h : η ≤ 1 - plaqTrace a U <;> simp [Set.indicator, roughSet, h]

theorem wilson4D_rough_rare {η : ℝ} (hη : 0 ≤ η) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet η a) ≤ roughRate β η ^ A.card := by
  rw [measureReal_roughSet_eq K]
  exact wilson4D_rough_bound K hK hβ hη A

theorem wilson4D_large_field_rare {η : ℝ} (hη : 0 ≤ η) (A : Finset (Plaq4 (2 * K) (2 * K))) :
    (wilsonMeasure4 (2 * K) (2 * K) β).real (⋂ a ∈ A, roughSet η a) ≤
      ((1 + 4 * (β * η)) * Real.exp (-(β * η))) ^ A.card := by
  rw [measureReal_roughSet_eq K]
  exact wilson4D_large_field_bound K hK hβ hη A

end RoughBounds

end YMMassGap.ScaleAnomaly
