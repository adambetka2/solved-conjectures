module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ConservationLaws

abbrev CoeffSeries (K : Type*) [CommRing K] := PowerSeries K

abbrev JetPoly (K : Type*) [CommRing K] := MvPolynomial PNat (CoeffSeries K)

abbrev FormalJetSeries (K : Type*) [CommRing K] := PowerSeries (JetPoly K)

def diffWeight (s : PNat →₀ ℕ) : ℕ :=
  s.sum (fun j m => (j : ℕ) * m)

def derivLength (s : PNat →₀ ℕ) : ℕ :=
  s.sum (fun _ m => m)

def IsHomogeneousWeight {K : Type*} [CommRing K] (w : ℕ) (P : JetPoly K) : Prop :=
  ∀ s ∈ P.support, diffWeight s = w

def IsHomogeneousDeg {K : Type*} [CommRing K] (d : ℤ) (P : FormalJetSeries K) : Prop :=
  ∀ (k : ℕ) (s : PNat →₀ ℕ),
    s ∈ (PowerSeries.coeff k P).support → (diffWeight s : ℤ) - (k : ℤ) = d

def uDerivLinear (K : Type*) [CommRing K] : JetPoly K →ₗ[K] JetPoly K :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (PowerSeries.derivative (R := K)).toLinearMap ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma coeff_uDerivLinear {K : Type*} [CommRing K] (P : JetPoly K) (s : PNat →₀ ℕ) :
    (uDerivLinear K P).coeff s = PowerSeries.derivative (P.coeff s) :=
  rfl

lemma uDerivLinear_monomial {K : Type*} [CommRing K] (s : PNat →₀ ℕ) (f : CoeffSeries K) :
    uDerivLinear K (MvPolynomial.monomial s f) =
      MvPolynomial.monomial s (PowerSeries.derivative f) := by
  ext t
  rw [coeff_uDerivLinear, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h
  · rfl
  · rw [map_zero]

def uDeriv (K : Type*) [CommRing K] : Derivation K (JetPoly K) (JetPoly K) where
  toLinearMap := uDerivLinear K
  map_one_eq_zero' := by
    rw [MvPolynomial.one_def, uDerivLinear_monomial, PowerSeries.derivative_one, map_zero]
  leibniz' P Q := by
    change uDerivLinear K (P * Q) = P * uDerivLinear K Q + Q * uDerivLinear K P
    induction P using MvPolynomial.induction_on' with
    | add P₁ P₂ h₁ h₂ =>
      simp only [add_mul, map_add, h₁, h₂]
      ring
    | monomial s f =>
      induction Q using MvPolynomial.induction_on' with
      | add Q₁ Q₂ h₁ h₂ =>
        simp only [mul_add, map_add, h₁, h₂]
        ring
      | monomial t g =>
        simp only [MvPolynomial.monomial_mul_monomial, uDerivLinear_monomial, Derivation.leibniz,
          smul_eq_mul, map_add]
        rw [add_comm t s]

def totalDeriv {K : Type*} [CommRing K] : Derivation K (JetPoly K) (JetPoly K) :=
  (MvPolynomial.X (1 : PNat) : JetPoly K) • uDeriv K +
    (MvPolynomial.mkDerivation (CoeffSeries K)
      (fun j : PNat => (MvPolynomial.X (j + 1) : JetPoly K))).restrictScalars K

def evolDerivJet {K : Type*} [CommRing K] (Q : JetPoly K) :
    Derivation K (JetPoly K) (JetPoly K) :=
  Q • uDeriv K +
    (MvPolynomial.mkDerivation (CoeffSeries K)
      (fun j : PNat => ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q))).restrictScalars K

def totalDerivSeries {K : Type*} [CommRing K] (P : FormalJetSeries K) : FormalJetSeries K :=
  PowerSeries.mk (fun k => totalDeriv (PowerSeries.coeff k P))

def evolDeriv {K : Type*} [CommRing K] (Q P : FormalJetSeries K) : FormalJetSeries K :=
  PowerSeries.mk (fun k =>
    ∑ ab ∈ Finset.antidiagonal k,
      evolDerivJet (PowerSeries.coeff ab.1 Q) (PowerSeries.coeff ab.2 P))

def FlowsCommute {K : Type*} [CommRing K] (Q₁ Q₂ : FormalJetSeries K) : Prop :=
  ∀ R : FormalJetSeries K,
    evolDeriv Q₁ (evolDeriv Q₂ R) = evolDeriv Q₂ (evolDeriv Q₁ R)

def riemannCurrent (K : Type*) [Field K] (d : ℕ) : JetPoly K :=
  MvPolynomial.C (((Nat.factorial (d + 1) : K))⁻¹ • (PowerSeries.X ^ (d + 1)))

def riemannFlow (K : Type*) [Field K] (d : ℕ) : JetPoly K :=
  MvPolynomial.C (((Nat.factorial d : K))⁻¹ • (PowerSeries.X ^ d)) * MvPolynomial.X 1

def IsRiemannDeformation {K : Type*} [Field K] (Q : ℕ → FormalJetSeries K) : Prop :=
  (∀ d : ℕ, IsHomogeneousDeg 1 (Q d)) ∧
  (∀ d : ℕ, PowerSeries.coeff 0 (Q d) = riemannFlow K d) ∧
  (∀ d₁ d₂ : ℕ, FlowsCommute (Q d₁) (Q d₂))

def IsRiemannConservationDeformation {K : Type*} [Field K] (P : ℕ → FormalJetSeries K) : Prop :=
  (∀ d : ℕ, IsHomogeneousDeg 0 (P d)) ∧
  (∀ d : ℕ, PowerSeries.coeff 0 (P d) = riemannCurrent K d) ∧
  (∀ d₁ d₂ : ℕ, FlowsCommute (totalDerivSeries (P d₁)) (totalDerivSeries (P d₂)))

def IsCommutingCubicPair {K : Type*} [Field K] (P₁ P₂ : FormalJetSeries K) : Prop :=
  IsHomogeneousDeg 0 P₁ ∧
  IsHomogeneousDeg 0 P₂ ∧
  PowerSeries.coeff 0 P₁ = riemannCurrent K 1 ∧
  PowerSeries.coeff 0 P₂ = riemannCurrent K 2 ∧
  FlowsCommute (totalDerivSeries P₁) (totalDerivSeries P₂)

def IsEvenSeries {K : Type*} [CommRing K] (P : FormalJetSeries K) : Prop :=
  ∀ k : ℕ, Odd k → PowerSeries.coeff k P = 0

def IsEvenDeformation {K : Type*} [CommRing K] (P : ℕ → FormalJetSeries K) : Prop :=
  ∀ d : ℕ, IsEvenSeries (P d)

def IsInNormalForm {K : Type*} [Field K] (P₁ : FormalJetSeries K) : Prop :=
  IsHomogeneousDeg 0 P₁ ∧
  PowerSeries.coeff 0 P₁ = riemannCurrent K 1 ∧
  ∀ k : ℕ, 2 ≤ k → MvPolynomial.pderiv (1 : PNat) (PowerSeries.coeff k P₁) = 0

def normalCoeff {K : Type*} [CommRing K] (P₁ : FormalJetSeries K) (s : PNat →₀ ℕ) :
    CoeffSeries K :=
  (PowerSeries.coeff (diffWeight s) P₁).coeff s

def viscousCoeff {K : Type*} [CommRing K] (P₁ : FormalJetSeries K) : CoeffSeries K :=
  (PowerSeries.coeff 1 P₁).coeff (Finsupp.single 1 1)

def quasilinearCoeff {K : Type*} [CommRing K] (P₁ : FormalJetSeries K) (k : PNat) :
    CoeffSeries K :=
  (PowerSeries.coeff (k : ℕ) P₁).coeff (Finsupp.single k 1)

def evenQuasilinearCoeff {K : Type*} [CommRing K] (P₁ : FormalJetSeries K) (g : PNat) :
    CoeffSeries K :=
  quasilinearCoeff P₁ ⟨2 * (g : ℕ), Nat.mul_pos Nat.zero_lt_two g.pos⟩

def taylorDividedDeriv {K : Type*} [CommRing K] (r : ℕ) (g : CoeffSeries K) : CoeffSeries K :=
  PowerSeries.mk (fun m => (Nat.choose (m + r) r : K) * PowerSeries.coeff (m + r) g)

def substCoeffSeries {K : Type*} [CommRing K] (δ : FormalJetSeries K) (g : CoeffSeries K) :
    FormalJetSeries K :=
  PowerSeries.mk (fun k =>
    ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (taylorDividedDeriv r g) * PowerSeries.coeff k (δ ^ r))

def substJetVar {K : Type*} [CommRing K] (δ : FormalJetSeries K) (j : PNat) :
    FormalJetSeries K :=
  PowerSeries.C (MvPolynomial.X j) +
    PowerSeries.mk (fun k => (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (PowerSeries.coeff k δ))

def substJetPoly {K : Type*} [CommRing K] (δ : FormalJetSeries K) (P : JetPoly K) :
    FormalJetSeries K :=
  P.coeff.sum (fun s g => substCoeffSeries δ g * s.prod (fun j e => substJetVar δ j ^ e))

def jetSubst {K : Type*} [CommRing K] (δ : FormalJetSeries K) (R : FormalJetSeries K) :
    FormalJetSeries K :=
  PowerSeries.mk (fun k =>
    ∑ m ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - m) (substJetPoly δ (PowerSeries.coeff m R)))

def baseFieldSeries (K : Type*) [CommRing K] : FormalJetSeries K :=
  PowerSeries.C (MvPolynomial.C PowerSeries.X)

def MiuraTransformsFlow {K : Type*} [CommRing K]
    (δ Q Q' : FormalJetSeries K) : Prop :=
  PowerSeries.coeff 0 δ = 0 ∧
  jetSubst δ Q' = evolDeriv Q (baseFieldSeries K + δ)

def ConservationMiuraEquivalent {K : Type*} [CommRing K]
    (P Q : FormalJetSeries K) : Prop :=
  ∃ f : FormalJetSeries K,
    IsHomogeneousDeg (-1) f ∧
    MiuraTransformsFlow (totalDerivSeries f) (totalDerivSeries P) (totalDerivSeries Q)

def HierarchyConservationMiuraEquivalent {K : Type*} [CommRing K]
    (P Q : ℕ → FormalJetSeries K) : Prop :=
  ∃ f : FormalJetSeries K,
    IsHomogeneousDeg (-1) f ∧
    ∀ d : ℕ,
      MiuraTransformsFlow (totalDerivSeries f) (totalDerivSeries (P d)) (totalDerivSeries (Q d))

def ArsieLorenzoniMoroPart1Over (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ P : ℕ → FormalJetSeries K,
    IsRiemannConservationDeformation P →
    IsInNormalForm (P 1) →
    viscousCoeff (P 1) = 0 →
    quasilinearCoeff (P 1) 2 ≠ 0 →
    (∀ s : PNat →₀ ℕ, Odd (diffWeight s) → normalCoeff (P 1) s = 0) ∧
      IsEvenDeformation P ∧
      ∀ d : ℕ, IsEvenSeries (totalDerivSeries (P d))

def ArsieLorenzoniMoroPart2Over (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ P Q : ℕ → FormalJetSeries K,
    IsRiemannConservationDeformation P →
    IsRiemannConservationDeformation Q →
    IsInNormalForm (P 1) →
    IsInNormalForm (Q 1) →
    viscousCoeff (P 1) = 0 →
    viscousCoeff (Q 1) = 0 →
    quasilinearCoeff (P 1) 2 ≠ 0 →
    (∀ g : PNat, evenQuasilinearCoeff (P 1) g = evenQuasilinearCoeff (Q 1) g) →
    P = Q

def ArsieLorenzoniMoroConjectureOver (K : Type*) [Field K] [CharZero K] : Prop :=
  ArsieLorenzoniMoroPart1Over K ∧ ArsieLorenzoniMoroPart2Over K

def ArsieLorenzoniMoroConjecture : Prop :=
  ArsieLorenzoniMoroConjectureOver ℂ

def ViscousQuasilinearConjectureOver (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ P Q : ℕ → FormalJetSeries K,
    IsRiemannConservationDeformation P →
    IsRiemannConservationDeformation Q →
    IsInNormalForm (P 1) →
    IsInNormalForm (Q 1) →
    viscousCoeff (P 1) ≠ 0 →
    viscousCoeff (P 1) = viscousCoeff (Q 1) →
    P = Q

def ViscousMiuraConjectureOver (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ P Q : ℕ → FormalJetSeries K,
    IsRiemannConservationDeformation P →
    IsRiemannConservationDeformation Q →
    viscousCoeff (P 1) ≠ 0 →
    (HierarchyConservationMiuraEquivalent P Q ↔ viscousCoeff (P 1) = viscousCoeff (Q 1))

def ViscousArsieLorenzoniMoroConjecture : Prop :=
  ViscousQuasilinearConjectureOver ℂ ∧ ViscousMiuraConjectureOver ℂ

end ConservationLaws

end
