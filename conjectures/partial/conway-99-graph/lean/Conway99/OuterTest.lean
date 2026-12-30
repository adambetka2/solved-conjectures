module

public import Conway99.NegativeColumns
public import Conway99.OuterTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T E F : Finset V} {X Y : Matrix V V ℚ}

def outerTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ signs G ∧
    (∀ i ∉ outerPoints G T, ∀ j, shift G X j i = 0) ∧
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j →
      ((G.adjMatrix ℚ + (4 : ℚ) • (1 : Matrix V V ℚ)) * shift G X) i j = 0) ∧
    ∀ i ∈ F, ∀ j, shift G X j i = 0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,
    fun i a j => by simp [p.2.1 i a j,q.2.1 i a j],
    fun i a j b n => by simp [Matrix.mul_add,p.2.2.1 i a j b n,q.2.2.1 i a j b n],
    fun i a j => by simp [p.2.2.2 i a j,q.2.2.2 i a j]⟩
  smul_mem' := fun c _ p => ⟨Submodule.smul_mem _ c p.1,
    fun i a j => by simp [p.2.1 i a j],
    fun i a j b n => by simp [Matrix.mul_smul,p.2.2.1 i a j b n],
    fun i a j => by simp [p.2.2.2 i a j]⟩

def OuterSamples (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T E F : Finset V) : Prop :=
  E ⊆ outerPoints G T ∧ F ⊆ outerPoints G T ∧ E.card = 18 ∧
    Function.Injective (siteValues (siteModes (eigenspaceE G) (outerPoints G T)) E) ∧
    F.card = finrank ℚ (fringeConstants G T) ∧
    Function.Surjective (siteValues (siteModes (eigenspaceF G) (outerPoints G T)) F)

def OuterTestBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T E F : Finset V, G.IsNClique 3 T → OuterSamples G T E F →
      finrank ℚ (outerTest G T E F) ≤ finrank ℚ (squareSpace G) + 15 ∧
      finrank ℚ (squareSpace G) ≤ finrank ℚ (outerTest G T E F)

def OuterTestCeiling (u : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ T E F : Finset V, G.IsNClique 3 T ∧ OuterSamples G T E F ∧
      finrank ℚ (outerTest G T E F) ≤ u

def OuterTestInterval : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ T E F : Finset V, G.IsNClique 3 T ∧ OuterSamples G T E F ∧
      465 ≤ finrank ℚ (outerTest G T E F) ∧ finrank ℚ (outerTest G T E F) ≤ 550

end Conway99.Correspondence
