module

public import Conway99.SquareSyzygyBlockReading

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ}

noncomputable def squareSyzygyBlockTest (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (↥(squareSyzygyFree h) → ℚ) →ₗ[ℚ] ((i : ↥H) → SquareSyzygyCokernel G i.val) :=
  LinearMap.pi fun i => ((squareSyzygyFilled G i.val).comap (squareSyzygyRaw G i.val).subtype).mkQ.comp
    (squareSyzygyFreeBlock h i.val)

theorem squareSyzygy_block_test (h : G.IsSRGWith 99 14 1 2) (H : Finset V)
    (f : ↥(squareSyzygyFree h) → ℚ) :
    f ∈ LinearMap.ker (squareSyzygyBlockTest h H) ↔
      ∀ i ∈ H, (squareSyzygyFreeBlock h i f).val ∈ squareSyzygyFilled G i := by
  rw [LinearMap.mem_ker,funext_iff]
  have z (i : ↥H) :
      squareSyzygyBlockTest h H f i = 0 ↔
        (squareSyzygyFreeBlock h i.val f).val ∈ squareSyzygyFilled G i.val := by
    let P := (squareSyzygyFilled G i.val).comap (squareSyzygyRaw G i.val).subtype
    change P.mkQ (squareSyzygyFreeBlock h i.val f) = 0 ↔ _
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    rfl
  exact ⟨fun p i m => (z ⟨i,m⟩).mp (p ⟨i,m⟩),fun p i => (z i).mpr (p _ i.2)⟩

theorem squareSyzygy_block_keep (h : G.IsSRGWith 99 14 1 2) (H : Finset V) (g : Ω) :
    squareSyzygyKeep h g ∈ LinearMap.ker (squareSyzygyBlockTest h H) ↔
      ∀ i ∈ H, ∃ X ∈ (M), squareSyzygyBlock G i X = squareSyzygyBlock G i ((G₀) g i) := by
  rw [squareSyzygy_block_test]
  simp_rw [squareSyzygy_keep_block h]
  rfl

theorem squareSyzygy_block_unique (h : G.IsSRGWith 99 14 1 2) (H : Finset V)
    (f : ↥(squareSyzygyFree h) → ℚ) :
    f ∈ LinearMap.ker (squareSyzygyBlockTest h H) ↔
      ∀ i ∈ H, ∃! X : Matrix V V ℚ, X ∈ M ∧
        squareSyzygyBlock G i X = (squareSyzygyFreeBlock h i f).val ∧
        ∀ a b, G.Adj i a → G.Adj i b → G.Adj a b → (X * (A)) a b = 0 := by
  rw [squareSyzygy_block_test]
  constructor
  · intro l i m
    obtain ⟨X,p,s⟩ := l i m
    rw [← s]
    exact squareSyzygy_star_extension h i p
  intro l i m
  obtain ⟨X,⟨p,s,_⟩,_⟩ := l i m
  exact ⟨X,p,s⟩

theorem squareSyzygy_block_dual (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (squareSyzygyDual G H).map (squareSyzygyKeep h) ≤
      LinearMap.ker (squareSyzygyBlockTest h H) := by
  rintro _ ⟨g,p,rfl⟩
  apply (squareSyzygy_block_keep h H g).mpr
  intro i m
  exact ⟨(G₀) g i,squareSyzygy_focus h p m,rfl⟩

end Conway99.Correspondence
