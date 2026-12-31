module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.EReal.Operations

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Frobenius Classical
open MeasureTheory Set Filter Topology

namespace MembranePressure

abbrev Mat32 := Matrix (Fin 3) (Fin 2) ℝ
abbrev Mat33 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

local instance : ENormedAddCommMonoid Mat32 :=
  @NormedAddCommGroup.toENormedAddCommMonoid _ Matrix.frobeniusNormedAddCommGroup

def unitSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

def gradMatrix (φ : ℝ × ℝ → Vec3) (x : ℝ × ℝ) : Mat32 :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => fderiv ℝ φ x (1, 0) i
    | ⟨1, _⟩ => fderiv ℝ φ x (0, 1) i

def IsTestMap (φ : ℝ × ℝ → Vec3) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitSquare

def IsQuasiconvex (g : Mat32 → ℝ) : Prop :=
  Measurable g ∧
  (∀ K : Set Mat32, IsCompact K → Bornology.IsBounded (g '' K)) ∧
  ∀ (ξ : Mat32) (φ : ℝ × ℝ → Vec3),
    IsTestMap φ →
    g ξ ≤ ∫ x in unitSquare, g (ξ + gradMatrix φ x)

def setIntegralEReal (f : ℝ × ℝ → EReal) (S : Set (ℝ × ℝ)) : EReal :=
  if (∀ᵐ x ∂(volume.restrict S), f x ≠ ⊤ ∧ f x ≠ ⊥) ∧
     IntegrableOn (fun x => (f x).toReal) S volume then
    ((∫ x in S, (f x).toReal : ℝ) : EReal)
  else
    ⊤

def quasiconvexEnvelope (f : Mat32 → EReal) (ξ : Mat32) : EReal :=
  sSup { y : EReal |
    ∃ g : Mat32 → ℝ, IsQuasiconvex g ∧ (∀ ζ : Mat32, (g ζ : EReal) ≤ f ζ) ∧ y = (g ξ : EReal) }

def cellIntegral (f : Mat32 → EReal) (ξ : Mat32) (φ : ℝ × ℝ → Vec3) : EReal :=
  setIntegralEReal (fun x => f (ξ + gradMatrix φ x)) unitSquare

def quasiconvexCellEnvelope (f : Mat32 → EReal) (ξ : Mat32) : EReal :=
  ⨅ (φ : ℝ × ℝ → Vec3) (_ : IsTestMap φ), cellIntegral f ξ φ

lemma volume_unitSquare : volume unitSquare = 1 := by
  simp [unitSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]

lemma isProbabilityMeasure_unitSquare : IsProbabilityMeasure (volume.restrict unitSquare) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, volume_unitSquare]

lemma isTestMap_zero : IsTestMap (0 : ℝ × ℝ → Vec3) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  simp [tsupport_zero]

lemma gradMatrix_zero (x : ℝ × ℝ) : gradMatrix (0 : ℝ × ℝ → Vec3) x = 0 := by
  ext i j
  fin_cases j <;> simp [gradMatrix]

lemma isTestMap_eq_zero_of_not_mem {φ : ℝ × ℝ → Vec3} (hφ : IsTestMap φ) {x : ℝ × ℝ}
    (hx : x ∉ unitSquare) : φ x = 0 := by
  by_contra hne
  exact hx (hφ.2.2 (subset_tsupport φ hne))

lemma continuous_gradMatrix {φ : ℝ × ℝ → Vec3} (hφ : ContDiff ℝ 1 φ) :
    Continuous (gradMatrix φ) := by
  have hf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  refine continuous_matrix fun i j => ?_
  fin_cases j
  · have h1 : Continuous fun x : ℝ × ℝ => fderiv ℝ φ x (1, 0) :=
      hf.clm_apply continuous_const
    exact (EuclideanSpace.proj i).continuous.comp h1
  · have h2 : Continuous fun x : ℝ × ℝ => fderiv ℝ φ x (0, 1) :=
      hf.clm_apply continuous_const
    exact (EuclideanSpace.proj i).continuous.comp h2

lemma isCompact_closure_unitSquare : IsCompact (closure unitSquare) := by
  have hcl : closure unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    simp [unitSquare, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]
  rw [hcl]
  exact isCompact_Icc.prod isCompact_Icc

private lemma integrableOn_continuous_unitSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : Continuous f) : IntegrableOn f unitSquare volume := by
  exact (hf.continuousOn.integrableOn_compact isCompact_closure_unitSquare).mono_set subset_closure

private lemma integrableOn_gradMatrix {φ : ℝ × ℝ → Vec3} (hφ : IsTestMap φ) :
    IntegrableOn (gradMatrix φ) unitSquare volume :=
  integrableOn_continuous_unitSquare (continuous_gradMatrix hφ.1)

lemma hasDerivAt_fst_comp {φ : ℝ × ℝ → Vec3} (hφ : ContDiff ℝ 1 φ) (i : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (t, y) i) (fderiv ℝ φ (x, y) (1, 0) i) x := by
  have hdiff : DifferentiableAt ℝ φ (x, y) := hφ.differentiable one_ne_zero (x, y)
  have hpair : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have hcomp : HasDerivAt (fun t : ℝ => φ (t, y)) (fderiv ℝ φ (x, y) (1, 0)) x :=
    hdiff.hasFDerivAt.comp_hasDerivAt x hpair
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt x hcomp

lemma hasDerivAt_snd_comp {φ : ℝ × ℝ → Vec3} (hφ : ContDiff ℝ 1 φ) (i : Fin 3) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ (x, t) i) (fderiv ℝ φ (x, y) (0, 1) i) y := by
  have hdiff : DifferentiableAt ℝ φ (x, y) := hφ.differentiable one_ne_zero (x, y)
  have hpair : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have hcomp : HasDerivAt (fun t : ℝ => φ (x, t)) (fderiv ℝ φ (x, y) (0, 1)) y :=
    hdiff.hasFDerivAt.comp_hasDerivAt y hpair
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt y hcomp

lemma integral_entry_gradMatrix_eq_zero {φ : ℝ × ℝ → Vec3} (hφ : IsTestMap φ)
    (i : Fin 3) (j : Fin 2) :
    ∫ p in unitSquare, gradMatrix φ p i j = 0 := by
  have hcont : Continuous (fun p : ℝ × ℝ => gradMatrix φ p i j) := by
    have hgm := continuous_gradMatrix hφ.1
    exact ((continuous_apply j).comp ((continuous_apply i).comp hgm))
  have hint : IntegrableOn (fun p : ℝ × ℝ => gradMatrix φ p i j) unitSquare volume :=
    integrableOn_continuous_unitSquare hcont
  fin_cases j
  · change ∫ p in unitSquare, gradMatrix φ p i 0 = 0
    have hcont0 : Continuous (fun p : ℝ × ℝ => gradMatrix φ p i 0) := hcont
    have hint0 : IntegrableOn (fun p : ℝ × ℝ => gradMatrix φ p i 0) unitSquare volume := hint
    have hprod :
        ∫ p in unitSquare, gradMatrix φ p i 0 =
          ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, gradMatrix φ (x, y) i 0 := by
      simpa [unitSquare, Measure.volume_eq_prod] using
        (setIntegral_prod (fun p : ℝ × ℝ => gradMatrix φ p i 0) (by
          simpa [unitSquare, Measure.volume_eq_prod] using hint0))
    rw [hprod]
    have hint_prod :
        Integrable (Function.uncurry fun x y : ℝ => gradMatrix φ (x, y) i 0)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      have hfun : (Function.uncurry fun x y : ℝ => gradMatrix φ (x, y) i 0) =
          fun p : ℝ × ℝ => gradMatrix φ p i 0 := by
        ext ⟨x, y⟩; rfl
      rw [hfun]
      simpa [IntegrableOn, unitSquare, Measure.volume_eq_prod] using hint0
    rw [integral_integral_swap hint_prod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
    have hcont_x : Continuous fun x : ℝ => gradMatrix φ (x, y) i 0 :=
      hcont0.comp (continuous_id.prodMk continuous_const)
    have hftc :
        ∫ x in (0 : ℝ)..1, gradMatrix φ (x, y) i 0 = φ (1, y) i - φ (0, y) i := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (t, y) i)
        ?_ (hcont_x.intervalIntegrable 0 1)
      intro x _
      simpa [gradMatrix] using hasDerivAt_fst_comp hφ.1 i x y
    have h1 : φ (1, y) = 0 := isTestMap_eq_zero_of_not_mem hφ (by simp [unitSquare])
    have h0 : φ (0, y) = 0 := isTestMap_eq_zero_of_not_mem hφ (by simp [unitSquare])
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, h1, h0]
    simp
  · change ∫ p in unitSquare, gradMatrix φ p i 1 = 0
    have hcont1 : Continuous (fun p : ℝ × ℝ => gradMatrix φ p i 1) := hcont
    have hint1 : IntegrableOn (fun p : ℝ × ℝ => gradMatrix φ p i 1) unitSquare volume := hint
    have hprod :
        ∫ p in unitSquare, gradMatrix φ p i 1 =
          ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, gradMatrix φ (x, y) i 1 := by
      simpa [unitSquare, Measure.volume_eq_prod] using
        (setIntegral_prod (fun p : ℝ × ℝ => gradMatrix φ p i 1) (by
          simpa [unitSquare, Measure.volume_eq_prod] using hint1))
    rw [hprod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    have hcont_y : Continuous fun y : ℝ => gradMatrix φ (x, y) i 1 :=
      hcont1.comp (continuous_const.prodMk continuous_id)
    have hftc :
        ∫ y in (0 : ℝ)..1, gradMatrix φ (x, y) i 1 = φ (x, 1) i - φ (x, 0) i := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => φ (x, t) i)
        ?_ (hcont_y.intervalIntegrable 0 1)
      intro y _
      simpa [gradMatrix] using hasDerivAt_snd_comp hφ.1 i x y
    have h1 : φ (x, 1) = 0 := isTestMap_eq_zero_of_not_mem hφ (by simp [unitSquare])
    have h0 : φ (x, 0) = 0 := isTestMap_eq_zero_of_not_mem hφ (by simp [unitSquare])
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc, h1, h0]
    simp

theorem integral_gradMatrix_eq_zero {φ : ℝ × ℝ → Vec3} (hφ : IsTestMap φ) :
    ∫ p in unitSquare, gradMatrix φ p = 0 := by
  ext i j
  let L : Mat32 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomm : L (∫ p in unitSquare, gradMatrix φ p) =
      ∫ p in unitSquare, L (gradMatrix φ p) :=
    (L.integral_comp_comm (integrableOn_gradMatrix hφ)).symm
  have h1 : (∫ p in unitSquare, gradMatrix φ p) i j = ∫ p in unitSquare, gradMatrix φ p i j :=
    hcomm
  rw [h1, integral_entry_gradMatrix_eq_zero hφ i j]
  rfl

theorem isQuasiconvex_of_convexOn {g : Mat32 → ℝ} (hcont : Continuous g)
    (hconv : ConvexOn ℝ Set.univ g) : IsQuasiconvex g := by
  refine ⟨hcont.measurable, fun K hK => (hK.image hcont).isBounded, ?_⟩
  intro ξ φ hφ
  have hprob : IsProbabilityMeasure (volume.restrict unitSquare) := isProbabilityMeasure_unitSquare
  have hcont_f : Continuous (fun p : ℝ × ℝ => ξ + gradMatrix φ p) :=
    continuous_const.add (continuous_gradMatrix hφ.1)
  have hfi : Integrable (fun p : ℝ × ℝ => ξ + gradMatrix φ p) (volume.restrict unitSquare) :=
    integrableOn_continuous_unitSquare hcont_f
  have hgi : Integrable (g ∘ fun p : ℝ × ℝ => ξ + gradMatrix φ p) (volume.restrict unitSquare) :=
    integrableOn_continuous_unitSquare (hcont.comp hcont_f)
  have hjensen := hconv.map_integral_le hcont.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hfi hgi
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => ξ) unitSquare volume :=
    integrableOn_const (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
  have hmean : ∫ p in unitSquare, (ξ + gradMatrix φ p) = ξ := by
    rw [integral_add hconst_int (integrableOn_gradMatrix hφ)]
    rw [integral_gradMatrix_eq_zero hφ, add_zero, setIntegral_const, Measure.real,
      volume_unitSquare, ENNReal.toReal_one, one_smul]
  rw [hmean] at hjensen
  exact hjensen

theorem le_quasiconvexEnvelope_of_isQuasiconvex {f : Mat32 → EReal} {g : Mat32 → ℝ}
    (hg : IsQuasiconvex g) (hle : ∀ ζ : Mat32, (g ζ : EReal) ≤ f ζ) (ξ : Mat32) :
    (g ξ : EReal) ≤ quasiconvexEnvelope f ξ :=
  le_sSup ⟨g, hg, hle, rfl⟩

theorem le_quasiconvexEnvelope_of_convexOn {f : Mat32 → EReal} {h : Mat32 → ℝ}
    (hcont : Continuous h) (hconv : ConvexOn ℝ Set.univ h)
    (hle : ∀ ζ : Mat32, (h ζ : EReal) ≤ f ζ) (ξ : Mat32) :
    (h ξ : EReal) ≤ quasiconvexEnvelope f ξ :=
  le_quasiconvexEnvelope_of_isQuasiconvex (isQuasiconvex_of_convexOn hcont hconv) hle ξ

theorem quasiconvexEnvelope_le {f : Mat32 → EReal} (ξ : Mat32) :
    quasiconvexEnvelope f ξ ≤ f ξ := by
  refine sSup_le ?_
  rintro y ⟨g, _, hle, rfl⟩
  exact hle ξ

lemma integrableOn_isQuasiconvex_comp {g : Mat32 → ℝ} (hg : IsQuasiconvex g)
    (ξ : Mat32) {φ : ℝ × ℝ → Vec3} (hφ : IsTestMap φ) :
    IntegrableOn (fun p : ℝ × ℝ => g (ξ + gradMatrix φ p)) unitSquare volume := by
  have hprob : IsProbabilityMeasure (volume.restrict unitSquare) := isProbabilityMeasure_unitSquare
  have hcont_f : Continuous (fun p : ℝ × ℝ => ξ + gradMatrix φ p) :=
    continuous_const.add (continuous_gradMatrix hφ.1)
  have hK : IsCompact ((fun p : ℝ × ℝ => ξ + gradMatrix φ p) '' closure unitSquare) :=
    isCompact_closure_unitSquare.image hcont_f
  obtain ⟨C, hC⟩ := (hg.2.1 _ hK).subset_closedBall 0
  refine Integrable.of_bound (hg.1.comp hcont_f.measurable).aestronglyMeasurable C ?_
  refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 ?_
  refine Filter.Eventually.of_forall fun p hp => ?_
  have hmem : g (ξ + gradMatrix φ p) ∈ Metric.closedBall (0 : ℝ) C :=
    hC ⟨ξ + gradMatrix φ p, ⟨p, subset_closure hp, rfl⟩, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

theorem quasiconvexEnvelope_le_quasiconvexCellEnvelope (f : Mat32 → EReal) (ξ : Mat32) :
    quasiconvexEnvelope f ξ ≤ quasiconvexCellEnvelope f ξ := by
  refine sSup_le ?_
  rintro y ⟨g, hg, hle, rfl⟩
  refine le_iInf fun φ => le_iInf fun hφ => ?_
  unfold cellIntegral setIntegralEReal
  split_ifs with hcond
  · rcases hcond with ⟨hae, hint⟩
    have hg_int : IntegrableOn (fun p : ℝ × ℝ => g (ξ + gradMatrix φ p)) unitSquare volume :=
      integrableOn_isQuasiconvex_comp hg ξ hφ
    have hmono :
        ∫ p in unitSquare, g (ξ + gradMatrix φ p) ≤
          ∫ p in unitSquare, (f (ξ + gradMatrix φ p)).toReal := by
      refine integral_mono_ae hg_int hint ?_
      filter_upwards [hae] with p hp
      have h1 : (g (ξ + gradMatrix φ p) : EReal) ≤ f (ξ + gradMatrix φ p) :=
        hle (ξ + gradMatrix φ p)
      rw [← EReal.coe_toReal hp.1 hp.2] at h1
      exact EReal.coe_le_coe_iff.mp h1
    exact EReal.coe_le_coe_iff.mpr ((hg.2.2 ξ φ hφ).trans hmono)
  · exact le_top

theorem quasiconvexCellEnvelope_le {f : Mat32 → EReal} {ξ : Mat32} (hbot : f ξ ≠ ⊥) :
    quasiconvexCellEnvelope f ξ ≤ f ξ := by
  refine iInf_le_of_le 0 (iInf_le_of_le isTestMap_zero ?_)
  unfold cellIntegral setIntegralEReal
  by_cases htop : f ξ = ⊤
  · rw [htop]
    exact le_top
  · simp only [gradMatrix_zero, add_zero]
    split_ifs with hcond
    · simp only [setIntegral_const, Measure.real, volume_unitSquare, ENNReal.toReal_one,
        smul_eq_mul, one_mul, EReal.coe_toReal htop hbot]
      exact le_rfl
    · exfalso
      apply hcond
      refine ⟨Filter.Eventually.of_forall fun _ => ⟨htop, hbot⟩, ?_⟩
      exact integrableOn_const (C := (f ξ).toReal)
        (hs := by rw [volume_unitSquare]; exact ENNReal.one_ne_top)

theorem setIntegralEReal_const_eq (c : ℝ) {S : Set (ℝ × ℝ)} (hS : volume S < ⊤) :
    setIntegralEReal (fun _ => (c : EReal)) S = ((c * (volume S).toReal : ℝ) : EReal) := by
  unfold setIntegralEReal
  split_ifs with hcond
  · simp only [EReal.toReal_coe, setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
  · exfalso
    apply hcond
    refine ⟨Filter.Eventually.of_forall fun _ => ⟨EReal.coe_ne_top c, EReal.coe_ne_bot c⟩, ?_⟩
    simpa [EReal.toReal_coe] using integrableOn_const (C := c) (hs := ne_of_lt hS)

theorem le_setIntegralEReal_of_forall_le {f : ℝ × ℝ → EReal} {c : ℝ} {S : Set (ℝ × ℝ)}
    (hS : volume S < ⊤) (hle : ∀ x ∈ S, (c : EReal) ≤ f x) (hSm : MeasurableSet S) :
    ((c * (volume S).toReal : ℝ) : EReal) ≤ setIntegralEReal f S := by
  unfold setIntegralEReal
  split_ifs with hcond
  · rcases hcond with ⟨hae, hint⟩
    have hc_int : IntegrableOn (fun _ : ℝ × ℝ => c) S volume :=
      integrableOn_const (C := c) (hs := ne_of_lt hS)
    have hmono : ∫ _ in S, c ≤ ∫ x in S, (f x).toReal := by
      refine integral_mono_ae hc_int hint ?_
      filter_upwards [hae, ae_restrict_mem hSm] with x hx hmem
      have h1 : (c : EReal) ≤ f x := hle x hmem
      rw [← EReal.coe_toReal hx.1 hx.2] at h1
      exact EReal.coe_le_coe_iff.mp h1
    have hconst : ∫ _ in S, c = c * (volume S).toReal := by
      simp [Measure.real, mul_comm]
    rw [hconst] at hmono
    exact EReal.coe_le_coe_iff.mpr hmono
  · exact le_top

end MembranePressure
