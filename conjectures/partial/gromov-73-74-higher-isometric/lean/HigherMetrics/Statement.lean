module

public import HigherOrderPDE.Defs.Common
public import HigherOrderPDE.Waring.Algebra
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov Gromov.Jets Gromov.Jets.RealChart Gromov.Targets Gromov.Nash Filter Set Topology
open HigherOrderPDE HigherOrderPDE.Waring

namespace HigherMetrics

def higherThreshold (n m : ℕ) : ℕ :=
  ∑ j : Fin m, symDim n (2 * (j.1 + 1))

abbrev SlotM (n m : ℕ) :=
  Σ j : Fin m, SymSlotP n (2 * (j.1 + 1))

abbrev TargetM (n m : ℕ) :=
  SlotM n m → ℝ

def dTuple {n d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (I : Fin d → Fin n) (f : R n → F) (x : R n) : F :=
  iteratedFDeriv ℝ d f x (fun k => basisVector (I k))

def leftHalf {n d : ℕ} (t : SymSlotP n (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) : Fin d → Fin n :=
  fun k => repT t (σ ⟨k.1, by omega⟩)

def rightHalf {n d : ℕ} (t : SymSlotP n (2 * d)) (σ : Equiv.Perm (Fin (2 * d))) : Fin d → Fin n :=
  fun k => repT t (σ ⟨d + k.1, by omega⟩)

def miOfTuple {n d : ℕ} (I : Fin d → Fin n) : MI n :=
  fun i => (Finset.univ.filter fun k : Fin d => I k = i).card

def PsiM {n q : ℕ} (m : ℕ) (f : R n → R q) (x : R n) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        ∑ r : Fin q,
          dTuple (leftHalf s.2 σ) f x r * dTuple (rightHalf s.2 σ) f x r

def linPsiM {n q : ℕ} (m : ℕ) (f u : R n → R q) (x : R n) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        ∑ r : Fin q,
          (dTuple (leftHalf s.2 σ) f x r * dTuple (rightHalf s.2 σ) u x r +
           dTuple (leftHalf s.2 σ) u x r * dTuple (rightHalf s.2 σ) f x r)

abbrev OscIndex (n k : ℕ) :=
  Σ i : Fin k, SymSlotP n (i.1 + 1)

def dTupleVec {n q d : ℕ} (I : Fin d → Fin n) (f : R n → R q) (x : R n) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (dTuple I f x)

def OsculatingFree {n q : ℕ} (k : ℕ) (f : R n → R q) (x : R n) : Prop :=
  LinearIndependent ℝ (fun idx : OscIndex n k => dTupleVec (repT idx.2) f x)

def osculatingSpace {n q : ℕ} (k : ℕ) (f : R n → R q) (x : R n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  Submodule.span ℝ (Set.range fun idx : OscIndex n k => dTupleVec (repT idx.2) f x)

def normalDeriv {n q d : ℕ} (k : ℕ) (I : Fin d → Fin n) (f : R n → R q) (x : R n) :
    EuclideanSpace ℝ (Fin q) :=
  let v := dTupleVec I f x
  v - (osculatingSpace k f x).starProjection v

def OmegaM {n q : ℕ} (m : ℕ) (f : R n → R q) (x : R n) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        inner ℝ (normalDeriv s.1.1 (leftHalf s.2 σ) f x)
          (normalDeriv s.1.1 (rightHalf s.2 σ) f x)

def chartLiftVec {n q : ℕ} {O : Set (Space n)} (pt : O)
    (X : Fin q → O → ℝ) (x : O) (a : MI n) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun r => RealChart.lift pt (X r) x a)

def ChartOscFree {n q : ℕ} {O : Set (Space n)} (pt : O) (k : ℕ)
    (X : Fin q → O → ℝ) (x : O) : Prop :=
  LinearIndependent ℝ (fun idx : OscIndex n k => chartLiftVec pt X x (miOfTuple (repT idx.2)))

def chartOscSpace {n q : ℕ} {O : Set (Space n)} (pt : O) (k : ℕ)
    (X : Fin q → O → ℝ) (x : O) : Submodule ℝ (EuclideanSpace ℝ (Fin q)) :=
  Submodule.span ℝ (Set.range fun idx : OscIndex n k => chartLiftVec pt X x (miOfTuple (repT idx.2)))

def chartNormal {n q : ℕ} {O : Set (Space n)} (pt : O) (k : ℕ)
    (X : Fin q → O → ℝ) (x : O) (a : MI n) : EuclideanSpace ℝ (Fin q) :=
  let v := chartLiftVec pt X x a
  v - (chartOscSpace pt k X x).starProjection v

def psiMChart {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X : Fin q → O → ℝ) (x : O) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        ∑ r : Fin q,
          RealChart.lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
          RealChart.lift pt (X r) x (miOfTuple (rightHalf s.2 σ))

def linPsiMChart {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X U : Fin q → O → ℝ) (x : O) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        ∑ r : Fin q,
          (RealChart.lift pt (X r) x (miOfTuple (leftHalf s.2 σ)) *
            RealChart.lift pt (U r) x (miOfTuple (rightHalf s.2 σ)) +
           RealChart.lift pt (U r) x (miOfTuple (leftHalf s.2 σ)) *
            RealChart.lift pt (X r) x (miOfTuple (rightHalf s.2 σ)))

def omegaMChart {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X : Fin q → O → ℝ) (x : O) : TargetM n m :=
  fun s =>
    let d := s.1.1 + 1
    ((Nat.factorial (2 * d) : ℝ)⁻¹) *
      ∑ σ : Equiv.Perm (Fin (2 * d)),
        inner ℝ (chartNormal pt s.1.1 X x (miOfTuple (leftHalf s.2 σ)))
          (chartNormal pt s.1.1 X x (miOfTuple (rightHalf s.2 σ)))

def linOmegaMChart {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X U : Fin q → O → ℝ) (x : O) (s : SlotM n m) : ℝ :=
  deriv (fun τ : ℝ => omegaMChart pt m (fun r y => X r y + τ * U r y) x s) 0

def HasChartRightInversePsiM {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X : Fin q → O → ℝ) : Prop :=
  ∃ R : Fin q → List (ChartTerm pt (SlotM n m)),
    ∀ (h : SlotM n m → O → ℝ), (∀ s, RealChart.Smooth pt (h s)) →
      ∀ (x : O) (s : SlotM n m),
        linPsiMChart pt m X (fun r => evalRow pt (R r) h) x s = h s x

def HasChartRightInverseOmegaM {n q : ℕ} {O : Set (Space n)} (pt : O) (m : ℕ)
    (X : Fin q → O → ℝ) : Prop :=
  ∃ R : Fin q → List (ChartTerm pt (SlotM n m)),
    ∀ (h : SlotM n m → O → ℝ), (∀ s, RealChart.Smooth pt (h s)) →
      ∀ (x : O) (s : SlotM n m),
        linOmegaMChart pt m X (fun r => evalRow pt (R r) h) x s = h s x

def PeriodicMap {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R n → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (x : R n) (z : Fin n → ℤ), f (fun i => x i + (z i : ℝ)) = f x

def PeriodicGeneric {n q : ℕ} (U : Set (R n → R q)) : Prop :=
  (∀ X ∈ U, PeriodicMap X) ∧
  (∀ X ∈ U, ∃ (k : ℕ) (r : ℝ), 0 < r ∧
    ∀ Y : R n → R q, PeriodicMap Y → Gromov.Nash.Small k (Y - X) r → Y ∈ U) ∧
  (∀ X : R n → R q, PeriodicMap X → ∀ (k : ℕ) (r : ℝ), 0 < r →
    ∃ Y ∈ U, Gromov.Nash.Small k (Y - X) r)

def PeriodicOpen {n q m : ℕ}
    (Phi : (R n → R q) → (R n → TargetM n m)) (Y : R n → R q) : Prop :=
  ∀ (k : ℕ) (r : ℝ), 0 < r →
    ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ X : R n → R q, PeriodicMap X → Gromov.Nash.Small s (X - Y) ε →
        ∀ e : R n → TargetM n m, PeriodicMap e → Gromov.Nash.Small s e ε →
          ∃ u : R n → R q, PeriodicMap u ∧ Gromov.Nash.Small k u r ∧
            Phi (X + u) = Phi X + e

def TargetPsiMQuadratic : Prop :=
  ∀ {n q m : ℕ} {f u : R n → R q}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ u →
    PsiM m (f + u) = PsiM m f + linPsiM m f u + PsiM m u

def TargetPsiMLowerBound : Prop :=
  ∀ {n m q : ℕ}, 0 < n → 0 < m → q ≤ higherThreshold n m →
    ∀ {O : Set (Space n)}, IsOpen O → ∀ (pt : O) (X : Fin q → O → ℝ),
      (∀ r, RealChart.Smooth pt (X r)) → ¬ HasChartRightInversePsiM pt m X

def TargetOmegaMLowerBound : Prop :=
  ∀ {n m q : ℕ}, 0 < n → 0 < m → q ≤ higherThreshold n m →
    ∀ {O : Set (Space n)}, IsOpen O → ∀ (pt : O) (X : Fin q → O → ℝ),
      (∀ r, RealChart.Smooth pt (X r)) → (∀ x : O, ChartOscFree pt (m - 1) X x) →
      ¬ HasChartRightInverseOmegaM pt m X

def TargetPsiMAllPointsOpen : Prop :=
  ∀ {n m q : ℕ}, 0 < n → 0 < m → higherThreshold n m < q →
    ∃ (d : ℕ) (M : DiffRule n q d (TargetM n m)) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        (∀ x : R n, OsculatingFree m X x) ∧
        (∀ x : R n, jet d X x ∈ M.domain) ∧
        (∀ h : R n → TargetM n m, ContDiff ℝ ∞ h →
          linPsiM m X (fun y => M.coeff (jet d X y) (jet d h y)) = h) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (PsiM (n := n) (q := q) m) (fun _ => True) X K L

def TargetOmegaMAllPointsOpen : Prop :=
  ∀ {n m q : ℕ}, 0 < n → 0 < m → higherThreshold n m < q →
    ∃ U : Set (R n → R q),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        (∀ x : R n, OsculatingFree m X x) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (OmegaM (n := n) (q := q) m) (fun _ => True) X K L

def TargetPeriodicOpen : Prop :=
  ∀ {n m q : ℕ}, 0 < n → 0 < m → higherThreshold n m < q →
    ∃ U : Set (R n → R q),
      PeriodicGeneric U ∧
      ∀ Y ∈ U,
        (∀ x : R n, OsculatingFree m Y x) ∧
        PeriodicOpen (PsiM (n := n) (q := q) m) Y ∧
        PeriodicOpen (OmegaM (n := n) (q := q) m) Y

end HigherMetrics
end
