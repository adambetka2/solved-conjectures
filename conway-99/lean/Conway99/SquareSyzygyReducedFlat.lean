module

public import Conway99.SquareSyzygyPaddedEntries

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

theorem squareSyzygy_freeblock_zero (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) (x : V) :
    squareSyzygyFreeBlock h x f = 0 ↔ (G₀) (squareSyzygyPad h f) x = 0 := by
  let X := (G₀) (squareSyzygyPad h f) x
  have p : X ∈ signs G := (sign_proj h).map_mem _
  have s : (squareSyzygyFreeBlock h x f).val = squareSyzygyBlock G x X := rfl
  constructor
  · intro l
    obtain ⟨r⟩ := Cells.chart_exists h x (full := false) (by simp)
    have t : X ∈ (signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)) ⊓
        LinearMap.ker (squareSyzygyRead r) :=
      ⟨⟨p,LinearMap.mem_ker.mpr (by rw [← s,l]; rfl)⟩,
        LinearMap.mem_ker.mpr (squareSyzygy_pad_sites h f r)⟩
    rwa [squareSyzygy_raw_kernel r,Submodule.mem_bot] at t
  intro l
  apply Subtype.ext
  change (squareSyzygyFreeBlock h x f).val = 0
  rw [s,show X = 0 from l,map_zero]

theorem squareSyzygy_free_flat (h : G.IsSRGWith 99 14 1 2)
    (f : ↥(squareSyzygyFree h) → ℚ) :
    f ∈ LinearMap.ker (LinearMap.pi (squareSyzygyFreeBlock h)) ↔
      squareSyzygyPad h f ∈ LinearMap.ker (G₀) := by
  rw [LinearMap.mem_ker,LinearMap.mem_ker,funext_iff,funext_iff]
  exact forall_congr' (squareSyzygy_freeblock_zero h f)

theorem squareSyzygy_keep_flat (h : G.IsSRGWith 99 14 1 2) :
    (LinearMap.ker (G₀)).map (squareSyzygyKeep h) =
      LinearMap.ker (LinearMap.pi (squareSyzygyFreeBlock h)) := by
  apply le_antisymm
  · rintro _ ⟨g,p,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    apply Subtype.ext
    change (squareSyzygyFreeBlock h i (squareSyzygyKeep h g)).val = 0
    rw [squareSyzygy_keep_block h,LinearMap.mem_ker.mp p,Pi.zero_apply,map_zero]
  intro f p
  exact ⟨squareSyzygyPad h f,(squareSyzygy_free_flat h f).mp p,squareSyzygy_keep_pad h f⟩

noncomputable def squareSyzygyBlockChange (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  finrank ℚ ((LinearMap.ker (squareSyzygyBlockTest h H)).map
    (LinearMap.pi (squareSyzygyFreeBlock h)))

noncomputable def squareSyzygyFreeFlat (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ ((LinearMap.ker (squareSyzygyGradient G)).map (squareSyzygyKeep h))

theorem squareSyzygy_free_split (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyBlockFreedom h H = squareSyzygyFreeFlat h + squareSyzygyBlockChange h H := by
  have a := squareSyzygy_block_balance h H
  have b := squareSyzygy_block_split h H
  unfold squareSyzygyFreeFlat squareSyzygyBlockChange
  rw [squareSyzygy_keep_flat h]
  omega

theorem squareSyzygy_free_balance (h : G.IsSRGWith 99 14 1 2) :
    99 * finrank ℚ (M) + squareSyzygyBlockLoss h univ =
      49896 + squareSyzygyFreeFlat h + squareSyzygyBlockChange h univ := by
  rw [squareSyzygy_block_full h,squareSyzygy_free_split h,add_assoc]

end Conway99.Correspondence
