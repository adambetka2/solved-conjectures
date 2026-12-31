module

public import Conway99.SquareSyzygySingleTurn

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {c d e f w l : V}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

open scoped Classical

noncomputable def squareSyzygyTurnRows (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) (n : ℤ) :=
  (squareSyzygyRootPairs G g t i).filter (fun z => Diagonal.turn G i z.1 z.2 = n)

local notation "s₀" => squareSyzygyTurnRows G g t

lemma squareSyzygy_turn_row {n : ℤ} :
    (j,k) ∈ (s₀) i n ↔ (L₀) i j k ∧ (τ₀) i j k = n := by
  rw [squareSyzygyTurnRows,mem_filter,squareSyzygy_root_pair]

theorem squareSyzygy_turn_injection (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (i : V) :
    (((s₀) i 2).filter (fun z => ¬SquareSyzygyLocked G i z.1 z.2)).card ≤ ((s₀) i 1).card := by
  let U := ((s₀) i 2).filter (fun z => ¬SquareSyzygyLocked G i z.1 z.2)
  have f : ∀ z : V × V, z ∈ U → ∃ w ∈ (s₀) i 1, SquareSyzygyEscape G i z.1 z.2 w.1 w.2 := by
    rintro ⟨j,k⟩ m
    obtain ⟨v,l⟩ := mem_filter.mp m
    obtain ⟨s,t⟩ := squareSyzygy_turn_row.mp v
    obtain ⟨x,y,a,b,w⟩ := s.escape h p t l
    exact ⟨(x,y),squareSyzygy_turn_row.mpr ⟨a,b⟩,w⟩
  have : Nonempty V := ⟨i⟩
  choose! F a b using f
  apply card_le_card_of_injOn F
  · exact fun z m => a z m
  intro z m y n e
  have t := b z m
  rw [e] at t
  exact SquareSyzygyEscape.inverse h (mem_filter.mp (a y n)).2 t (b y n)

theorem squareSyzygy_turn_budget (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (i : V) :
    ((s₀) i 2).card ≤ 2 * ((s₀) i 1).card := by
  let U := ((s₀) i 2).filter (fun z => ¬SquareSyzygyLocked G i z.1 z.2)
  have r : (s₀) i 2 ⊆ U ∪ U.image Prod.swap := by
    rintro ⟨j,k⟩ m
    obtain ⟨s,v⟩ := squareSyzygy_turn_row.mp m
    rcases s.unlocked h q v with l|l
    · exact mem_union_left _ (mem_filter.mpr ⟨m,l⟩)
    rw [Diagonal.turn_symm h i j k] at v
    exact mem_union_right _ (mem_image.mpr
      ⟨(k,j),mem_filter.mpr ⟨squareSyzygy_turn_row.mpr ⟨s.swap,v⟩,l⟩,rfl⟩)
  have a : U.card ≤ ((s₀) i 1).card := squareSyzygy_turn_injection h p i
  have b : (U.image Prod.swap).card ≤ U.card := card_image_le
  have v := (card_le_card r).trans (card_union_le _ _)
  omega

end Conway99.Correspondence
