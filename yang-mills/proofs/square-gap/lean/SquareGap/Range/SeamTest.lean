module

public import SquareGap.Range.ThermalIteration
public import SurfaceGap

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Cut
variable {L t : ℕ}

def time {α : Type} (p : Site4 L t × α) : ℕ := p.1.2.2.2.val

def projectTime (i : Fin (2 * t)) : Fin t :=
  if h : i.val < t then ⟨i.val, h⟩ else ⟨i.val - t, by omega⟩

def project {α : Type} (q : Site4 L (2 * t) × α) : Site4 L t × α :=
  ((q.1.1, q.1.2.1, q.1.2.2.1, projectTime q.1.2.2.2), q.2)

def lift (A : Finset (Plaq L t)) : Finset (Plaq L (2 * t)) :=
  (plaqs L (2 * t)).filter fun q => project q ∈ A

def seam (L t r : ℕ) : Finset (Plaq L t) :=
  (plaqs L t).filter fun p => time p + 1 = r ∧ p.2.2 = 3

def logZ [NeZero L] [NeZero t] (b : ℝ) (A : Finset (Plaq L t)) : ℝ :=
  Real.log ((plaquettes L t b).Z A)

def variation [NeZero L] [NeZero t] (b : ℝ) (P Q : Finset (Plaq L t)) : ℝ :=
  let W := plaqs L t
  logZ b W + logZ b ((W \ P) \ Q) - logZ b (W \ P) - logZ b (W \ Q)

def change [NeZero L] [NeZero t] (b : ℝ) (p : Plaq L t) (A : Finset (Plaq L t)) : ℝ :=
  logZ b (insert p A) - logZ b A

def Stable [NeZero L] [NeZero t] (b : ℝ) (P Q : Finset (Plaq L t)) (d : ℝ) : Prop :=
  ∀ A ⊆ plaqs L t, plaqs L t \ P ⊆ A → ∀ p ∈ P, p ∉ A →
    |change b p A - change b p (A \ Q)| ≤ d

def FoldIdentity : Prop :=
  ∀ {t : ℕ} [NeZero t], 3 ≤ t → ∀ b : ℝ,
    let P := seam (2 * t) t t
    let Q := seam (2 * t) t (t / 2)
    shortFold t b = 2 * variation b P Q - variation b (lift P) (lift Q)

def SeamEstimate : Prop :=
  ∀ {t : ℕ} [NeZero t], 3 ≤ t → ∀ {b d : ℝ},
    let P := seam (2 * t) t t
    let Q := seam (2 * t) t (t / 2)
    Stable b P Q d → Stable b (lift P) (lift Q) d →
      |shortFold t b| ≤ 12 * (2 * (t : ℝ)) ^ 3 * d

def sparse (L t : ℕ) [NeZero L] [NeZero t] (b ε a : ℝ) :=
  (plaquettes L t b).Sparse (plaqs L t) ε a

def SparseGap : Prop :=
  ∀ {t : ℕ} [NeZero t], ∀ (_ht : 3 ≤ t) {b ε a a_time : ℝ}, 0 ≤ b → 0 < a_time →
    sparse (2 * t) t b ε a → sparse (2 * t) (2 * t) b ε a →
    24 * (2 * (t : ℝ)) ^ 3 * (1 - ε)⁻¹ * a⁻¹ ^ (t / 2) ≤ 1 / 24 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 1920 * t ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n b) (wilsonPhysVac n n n b) (wilsonTopEig n n n b) a_time m

end Results.YMSquareBound.Range.Cut
