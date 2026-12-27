module

public import SquareGap.Range.SeamDistance
public import SquareGap.Range.FaceJoining

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Activity
variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

def connected (g : Gas E P) (p : P) (X : Finset P) : ℝ :=
  haar (g.f p * g.all X) -
    ∑ Y ∈ (X.powerset.erase X).attach, connected g p Y.val * g.Z (X \ Y.val)
termination_by X.card
decreasing_by
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp (mem_erase.mp Y.property).2, (mem_erase.mp Y.property).1⟩)

structure Control (g : Gas E P) (W Q : Finset P) (s : ℝ) (v : P → ℝ) : Prop where
  scale : 1 ≤ s
  nonnegative : ∀ p ∈ W, 0 ≤ v p
  boundary : ∀ p ∈ Q, 1 ≤ v p
  negative : ∀ p ∈ W, (∑ X ∈ (W.erase p).powerset,
    max (-connected g p X) 0 * s ^ (X.card + 1)) ≤ s - 1
  response : ∀ p ∈ W, p ∉ Q → (∑ X ∈ (W.erase p).powerset,
    |connected g p X| * s ^ (X.card + 1) * (∑ q ∈ X, v q)) ≤ v p

open Cut

def Admissible {L T : ℕ} [NeZero L] [NeZero T]
    (b d : ℝ) (P Q : Finset (Plaq L T)) : Prop :=
  ∃ (s : ℝ) (v : Plaq L T → ℝ), Control (plaquettes L T b) (plaqs L T) Q s v ∧
    ∀ p ∈ P, v p ≤ d

def ActivityGap : Prop :=
  ∀ {t : ℕ} [NeZero t] (_ht : 3 ≤ t) {b d a_time : ℝ}, 0 ≤ b → 0 < a_time →
    let P := seam (2 * t) t t
    let Q := seam (2 * t) t (t / 2)
    Admissible b d P Q → Admissible b d (Cut.lift P) (Cut.lift Q) →
    12 * (2 * (t : ℝ)) ^ 3 * d ≤ 1 / 24 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 1920 * t ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n b) (wilsonPhysVac n n n b) (wilsonTopEig n n n b) a_time m

variable {L T : ℕ} [NeZero L] [NeZero T]

def touches (e : Link4 L T) (x : Site4 L T) := e.1 = x ∨ stepSite4 e.1 e.2 = x

def HasLeaves (S : Finset (Link4 L T)) : Prop :=
  ∀ R ⊆ S, R.Nonempty → ∃ (e : Link4 L T) (x : Site4 L T),
    e ∈ R ∧ touches e x ∧ ∀ d ∈ R, touches d x → d = e

def support (A : Finset (Plaq L T)) := A.biUnion edges

def ForestZero : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ (b : ℝ) (p : Plaq L T) (A B : Finset (Plaq L T)),
      p ∉ A → p ∉ B → Disjoint A B → B.Nonempty →
      HasLeaves (support (insert p A) ∩ support B) → connected (plaquettes L T b) p (A ∪ B) = 0

def SingleZero : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ (b : ℝ) (p : Plaq L T) (X : Finset (Plaq L T)), p ∉ X → insert p X ⊆ plaqs L T →
      (∃ e, Sheet.Single (insert p X) e) → connected (plaquettes L T b) p X = 0

def TreeValue : Prop :=
  ∀ {L T : ℕ} [NeZero L] [NeZero T], 2 ≤ L → 2 ≤ T →
    ∀ (b : ℝ) (p : Plaq L T) (X : Finset (Plaq L T)), p ∉ X → insert p X ⊆ plaqs L T →
      Sheet.Connected (insert p X) →
        connected (plaquettes L T b) p X = Sheet.weight b (insert p X)

end Results.YMSquareBound.Range.Activity
