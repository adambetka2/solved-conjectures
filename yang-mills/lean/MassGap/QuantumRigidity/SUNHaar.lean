module

public import MassGap.Lattice.Wilson4D
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Matrix

namespace YMMassGap
namespace SUNRigidity

/-- The actual matrix special-unitary group, with the subspace topology. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

variable {N : ℕ}

theorem unitary_eq (U : SUN N) : U.val * U.valᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property.1

theorem determinant_eq (U : SUN N) : U.val.det = 1 := U.property.2

theorem row_normSq (U : SUN N) (i : Fin N) :
    ∑ j : Fin N, ‖U.val i j‖ ^ 2 = 1 := by
  have h := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ => (A i i).re) (unitary_eq U)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.re_sum, Complex.star_def, Complex.mul_conj', Complex.one_re] at h
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using h

theorem entry_norm_le_one (U : SUN N) (i j : Fin N) : ‖U.val i j‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun k : Fin N => ‖U.val i k‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [row_normSq U i] at h
  nlinarith [norm_nonneg (U.val i j)]

instance sunCompact (N : ℕ) : CompactSpace (SUN N) := by
  let S : Set (Matrix (Fin N) (Fin N) ℂ) := { A | A * Aᴴ = 1 ∧ A.det = 1 }
  have hS : S = (Matrix.specialUnitaryGroup (Fin N) ℂ : Set _) := by
    ext A
    exact (Matrix.mem_specialUnitaryGroup_iff.trans
      (and_congr (Matrix.mem_unitaryGroup_iff.trans (by rfl)) Iff.rfl)).symm
  have hclosed : IsClosed S := by
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi (fun _ : Fin N => Set.univ.pi (fun _ : Fin N => Metric.closedBall (0 : ℂ) 1))
  have hbox : IsCompact box := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : S ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : A ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      change A ∈ (Matrix.specialUnitaryGroup (Fin N) ℂ : Set _)
      rw [← hS]
      exact hA
    exact entry_norm_le_one (⟨A, hmem⟩ : SUN N) i j
  rw [hS] at hclosed hsub
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance sunTopologicalGroup (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp continuous_fst).matrix_mul
      (continuous_subtypeVal.comp continuous_snd)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.matrix_conjTranspose

instance sunSecondCountable (N : ℕ) : SecondCountableTopology (SUN N) := by
  let : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
    change SecondCountableTopology (Fin N → Fin N → ℂ)
    infer_instance
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

instance sunMeasurableSpace (N : ℕ) : MeasurableSpace (SUN N) := borel _

instance sunBorelSpace (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

def sunUnivPosCompact (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Haar probability, normalized on the entire genuine compact group. -/
def sunHaar (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunUnivPosCompact N)

instance sunHaarProb (N : ℕ) : IsProbabilityMeasure (sunHaar N) :=
  ⟨Measure.haarMeasure_self⟩

instance sunHaarIsHaar (N : ℕ) : Measure.IsHaarMeasure (sunHaar N) :=
  Measure.isHaarMeasure_haarMeasure (sunUnivPosCompact N)

instance sunHaarLeft (N : ℕ) : Measure.IsMulLeftInvariant (sunHaar N) :=
  Measure.isMulLeftInvariant_haarMeasure (sunUnivPosCompact N)

instance sunHaarRight (N : ℕ) : Measure.IsMulRightInvariant (sunHaar N) := by
  constructor
  intro a
  let ν : Measure (SUN N) := Measure.map (· * a) (sunHaar N)
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.map_apply (measurable_mul_const a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_left : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul g) (measurable_mul_const a)]
    have hcomp : (fun x : SUN N => g * x) ∘ (fun x : SUN N => x * a) =
        (fun x : SUN N => x * a) ∘ (fun x : SUN N => g * x) := by
      funext x
      simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (measurable_mul_const a) (measurable_const_mul g),
      map_mul_left_eq_self (sunHaar N) g]
  have heq : Measure.haarMeasure (sunUnivPosCompact N) = ν :=
    (Measure.haarMeasure_eq_iff (sunUnivPosCompact N) ν).mpr hν_univ
  exact heq.symm

instance sunHaarInv (N : ℕ) : Measure.IsInvInvariant (sunHaar N) := by
  constructor
  let ν : Measure (SUN N) := Measure.map Inv.inv (sunHaar N)
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hν_left : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    dsimp only [ν]
    rw [Measure.map_map (measurable_const_mul g) continuous_inv.measurable]
    have hcomp : (fun x : SUN N => g * x) ∘ Inv.inv =
        Inv.inv ∘ (fun x : SUN N => x * g⁻¹) := by
      funext x
      simp [_root_.mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (measurable_mul_const g⁻¹),
      map_mul_right_eq_self (sunHaar N) g⁻¹]
  have heq : Measure.haarMeasure (sunUnivPosCompact N) = ν :=
    (Measure.haarMeasure_eq_iff (sunUnivPosCompact N) ν).mpr hν_univ
  exact heq.symm

/-- The normalized real fundamental trace used in Wilson plaquettes. -/
def normTrace (U : SUN N) : ℝ := U.val.trace.re / (N : ℝ)

theorem continuous_normTrace : Continuous (normTrace (N := N)) := by
  unfold normTrace Matrix.trace
  have h (i : Fin N) : Continuous (fun U : SUN N => U.val i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_subtypeVal : Continuous (fun U : SUN N => U.val)))
  exact (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => h i)).div_const _

theorem abs_normTrace_le_one (hN : 0 < N) (U : SUN N) :
    |normTrace U| ≤ 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h : |U.val.trace.re| ≤ (N : ℝ) := by
    calc
      |U.val.trace.re| ≤ ‖U.val.trace‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ i : Fin N, ‖U.val i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => entry_norm_le_one U i i)
      _ = N := by simp
  rw [normTrace, abs_div, abs_of_pos hn]
  exact (div_le_iff₀ hn).2 (by simpa using h)

/-- Two distinct rows are negated by an actual determinant-one unitary. -/
def rowSigns (i k : Fin N) (j : Fin N) : ℂ :=
  if j = i ∨ j = k then -1 else 1

theorem rowSigns_prod (i k : Fin N) (hik : i ≠ k) :
    ∏ j : Fin N, rowSigns i k j = 1 := by
  classical
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
  have hk : k ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hk]
  have hrest : ∏ j ∈ ((Finset.univ : Finset (Fin N)).erase i).erase k, rowSigns i k j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    have hji := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [rowSigns, hji, hjk]
  rw [hrest]
  simp [rowSigns]

def rowFlip (i k : Fin N) (hik : i ≠ k) : SUN N :=
  ⟨Matrix.diagonal (rowSigns i k), Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
    apply Matrix.diagonal_mem_unitary.mpr
    rw [Unitary.mem_iff]
    constructor <;> ext j <;> by_cases hj : j = i ∨ j = k <;> simp [rowSigns, hj],
    by rw [Matrix.det_diagonal]; exact rowSigns_prod i k hik⟩⟩

theorem rowFlip_mul_entry (i k : Fin N) (hik : i ≠ k) (U : SUN N) (j : Fin N) :
    ((rowFlip i k hik) * U).val i j = - U.val i j := by
  change (Matrix.diagonal (rowSigns i k) * U.val) i j = _
  rw [Matrix.diagonal_mul]
  simp [rowSigns]

theorem entry_mean_zero (hN : 2 ≤ N) (i j : Fin N) :
    ∫ U : SUN N, U.val i j ∂sunHaar N = 0 := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨k, hk⟩ := exists_ne i
  have hflip := integral_mul_left_eq_self (μ := sunHaar N)
    (fun U : SUN N => U.val i j) (rowFlip i k (Ne.symm hk))
  simp only [rowFlip_mul_entry, integral_neg] at hflip
  linear_combination -(1/2 : ℂ) * hflip

theorem trace_mean_zero (hN : 2 ≤ N) :
    ∫ U : SUN N, normTrace U ∂sunHaar N = 0 := by
  unfold normTrace Matrix.trace
  simp only [Complex.re_sum, div_eq_mul_inv]
  rw [integral_mul_const]
  change (∫ U : SUN N, ∑ i : Fin N, (U.val i i).re ∂sunHaar N) * (N : ℝ)⁻¹ = 0
  have hi (i : Fin N) : Integrable (fun U : SUN N => (U.val i i).re) (sunHaar N) :=
    (Complex.continuous_re.comp ((continuous_apply i).comp
      ((continuous_apply i).comp (continuous_subtypeVal :
        Continuous (fun U : SUN N => U.val))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hzero (i : Fin N) : ∫ U : SUN N, (U.val i i).re ∂sunHaar N = 0 := by
    classical
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨k, hk⟩ := exists_ne i
    have hflip := integral_mul_left_eq_self (μ := sunHaar N)
      (fun U : SUN N => (U.val i i).re) (rowFlip i k (Ne.symm hk))
    simp only [rowFlip_mul_entry, Complex.neg_re, integral_neg] at hflip
    linarith
  simp [hzero]

end SUNRigidity
end YMMassGap
