module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace AllaireCompliance

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

def symSubmodule (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := { A | ∀ i j, A (i, j) = A (j, i) }
  add_mem' := by
    intro A B hA hB i j
    simp [hA i j, hB i j]
  zero_mem' := by
    intro i j
    simp
  smul_mem' := by
    intro c A hA i j
    simp [hA i j]

abbrev SymMat (n : ℕ) := symSubmodule n

def symTrace {n : ℕ} (A : SymMat n) : ℝ :=
  ∑ i : Fin n, A.1 (i, i)

def symId (n : ℕ) : SymMat n :=
  ⟨WithLp.toLp 2 (fun p : Fin n × Fin n => if p.1 = p.2 then (1 : ℝ) else 0), by
    intro i j
    simp [eq_comm]⟩

def isotropicHooke (n : ℕ) (μ κ : ℝ) (E : SymMat n) : SymMat n :=
  (2 * μ) • E + ((κ - 2 * μ / (n : ℝ)) * symTrace E) • symId n

def isotropicCompliance (n : ℕ) (μ κ : ℝ) (τ : SymMat n) : SymMat n :=
  (1 / (2 * μ)) • τ +
    ((1 / ((n : ℝ) ^ 2 * κ) - 1 / (2 * μ * (n : ℝ))) * symTrace τ) • symId n

lemma symTrace_add {n : ℕ} (A B : SymMat n) :
    symTrace (A + B) = symTrace A + symTrace B := by
  simp [symTrace, Finset.sum_add_distrib]

lemma symTrace_smul {n : ℕ} (c : ℝ) (A : SymMat n) :
    symTrace (c • A) = c * symTrace A := by
  simp [symTrace, Finset.mul_sum]

lemma symTrace_symId (n : ℕ) : symTrace (symId n) = (n : ℝ) := by
  simp [symTrace, symId]

lemma isotropicHooke_isotropicCompliance {n : ℕ} (hn : n ≠ 0) {μ κ : ℝ}
    (hμ : μ ≠ 0) (hκ : κ ≠ 0) (τ : SymMat n) :
    isotropicHooke n μ κ (isotropicCompliance n μ κ τ) = τ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext ⟨i, j⟩
  have htr : symTrace (isotropicCompliance n μ κ τ) = symTrace τ / ((n : ℝ) * κ) := by
    rw [isotropicCompliance, symTrace_add, symTrace_smul, symTrace_smul, symTrace_symId]
    field_simp [hnR, hμ, hκ]
    ring
  rw [isotropicHooke, htr]
  simp only [isotropicCompliance, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnR, hμ, hκ]
  ring

lemma isotropicCompliance_isotropicHooke {n : ℕ} (hn : n ≠ 0) {μ κ : ℝ}
    (hμ : μ ≠ 0) (hκ : κ ≠ 0) (E : SymMat n) :
    isotropicCompliance n μ κ (isotropicHooke n μ κ E) = E := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext ⟨i, j⟩
  have htr : symTrace (isotropicHooke n μ κ E) = (n : ℝ) * κ * symTrace E := by
    rw [isotropicHooke, symTrace_add, symTrace_smul, symTrace_smul, symTrace_symId]
    field_simp [hnR]
    ring
  rw [isotropicCompliance, htr]
  simp only [isotropicHooke, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnR, hμ, hκ]
  ring

def complianceEnergy (n : ℕ) (μ κ : ℝ) (τ : SymMat n) : ℝ :=
  inner ℝ (isotropicCompliance n μ κ τ) τ

def twoPhaseIntegrand (n : ℕ) (μA κA μB κB ℓ : ℝ) (τ : SymMat n) : ℝ :=
  min (complianceEnergy n μA κA τ + ℓ) (complianceEnergy n μB κB τ)

def unitCell (n : ℕ) : Set (Euc n) :=
  { y | ∀ i : Fin n, y i ∈ Set.Ioo (0 : ℝ) 1 }

def intShift {n : ℕ} (k : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

def IsPeriodicAE {n : ℕ} {α : Type*} (η : Euc n → α) : Prop :=
  ∀ k : Fin n → ℤ, ∀ᵐ y ∂(volume : Measure (Euc n)), η (y + intShift k) = η y

def stressGradPair {n : ℕ} (τ : SymMat n) (Dφ : Euc n →L[ℝ] Euc n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, τ.1 (i, j) * Dφ (EuclideanSpace.basisFun (Fin n) ℝ j) i

def IsSmoothCompactIn {n : ℕ} (Ω : Set (Euc n)) (φ : Euc n → Euc n) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def IsDivEq {n : ℕ} (Ω : Set (Euc n)) (τ : Euc n → SymMat n) (f : Euc n → Euc n) : Prop :=
  ∀ φ : Euc n → Euc n, IsSmoothCompactIn Ω φ →
    ∫ x in Ω, stressGradPair (τ x) (fderiv ℝ φ x) = ∫ x in Ω, inner ℝ (f x) (φ x)

def PeriodicDivFreeZeroMean (n : ℕ) : Set (Euc n → SymMat n) :=
  { η | IsPeriodicAE η ∧
    MemLp η 2 (volume.restrict (unitCell n)) ∧
    IsDivEq Set.univ η 0 ∧
    (∫ y in unitCell n, η y) = 0 }

def symDivQuasiconvexEnvelope (n : ℕ) (μA κA μB κB ℓ : ℝ) (τ : SymMat n) : ℝ :=
  sInf ((fun η => ∫ y in unitCell n, twoPhaseIntegrand n μA κA μB κB ℓ (τ + η y)) ''
    PeriodicDivFreeZeroMean n)

def AdmissibleStress {n : ℕ} (Ω : Set (Euc n)) (f : Euc n → Euc n) :
    Set (Euc n → SymMat n) :=
  { τ | MemLp τ 2 (volume.restrict Ω) ∧ IsDivEq Ω τ f }

def relaxedCompliance {n : ℕ} (Ω : Set (Euc n)) (μA κA μB κB ℓ : ℝ)
    (τ : Euc n → SymMat n) : ℝ :=
  ∫ x in Ω, symDivQuasiconvexEnvelope n μA κA μB κB ℓ (τ x)

def l2Dist {n : ℕ} (Ω : Set (Euc n)) (τ₁ τ₂ : Euc n → SymMat n) : ℝ :=
  Real.sqrt (∫ x in Ω, ‖τ₁ x - τ₂ x‖ ^ 2)

def IsStrongL2LocalMin {n : ℕ} (Ω : Set (Euc n)) (μA κA μB κB ℓ : ℝ)
    (f : Euc n → Euc n) (τ₀ : Euc n → SymMat n) : Prop :=
  τ₀ ∈ AdmissibleStress Ω f ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ ∈ AdmissibleStress Ω f, l2Dist Ω τ τ₀ < ε →
      relaxedCompliance Ω μA κA μB κB ℓ τ₀ ≤ relaxedCompliance Ω μA κA μB κB ℓ τ

def IsGlobalMin {n : ℕ} (Ω : Set (Euc n)) (μA κA μB κB ℓ : ℝ)
    (f : Euc n → Euc n) (τ₀ : Euc n → SymMat n) : Prop :=
  τ₀ ∈ AdmissibleStress Ω f ∧
    ∀ τ ∈ AdmissibleStress Ω f,
      relaxedCompliance Ω μA κA μB κB ℓ τ₀ ≤ relaxedCompliance Ω μA κA μB κB ℓ τ

def AllaireLocalGlobalConjectureDim (n : ℕ) : Prop :=
  ∀ (Ω : Set (Euc n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (f : Euc n → Euc n), MemLp f 2 (volume.restrict Ω) →
    ∀ (μA κA μB κB ℓ : ℝ),
      0 < μA → μA ≤ μB → 0 < κA → κA ≤ κB →
      ∀ (τ₀ : Euc n → SymMat n),
        IsStrongL2LocalMin Ω μA κA μB κB ℓ f τ₀ →
        IsGlobalMin Ω μA κA μB κB ℓ f τ₀

def AllaireLocalGlobalConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → AllaireLocalGlobalConjectureDim n

end AllaireCompliance
