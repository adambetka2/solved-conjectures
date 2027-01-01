module

public import Conway99.NeighborModeBlock

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
variable {r s : ℚ}
local notation "M₀" => neighborModeRoot G
local notation "D₀" => neighborMode G
local notation "K" => neighborModeBlock G

lemma neighborMode_block_zero (x : V) (r : ℚ) : K x r ∅ = M₀ x := by
  ext X
  change (_ ∧ ∀ i ∈ (∅ : Finset V), ∀ j ∈ (∅ : Finset V), _) ↔ _
  simp

lemma neighborMode_block_step (h : G.IsSRGWith 99 14 1 2)
    (t : B ⊆ N x) (m : i ∈ N x) (r : ℚ) :
    finrank ℚ (K x r B) ≤ B.card + finrank ℚ (K x r (insert i B)) := by
  let f := (pairCutPointEval B).comp (columnShift G i r)
  have a : K x r B ⊓ LinearMap.ker f ≤ K x r (insert i B) := by
    intro X p
    have d (k : V) (n : k ∈ B) : columnShift G i r X k = 0 :=
      congrFun (show f X = 0 from p.2) ⟨k,n⟩
    refine ⟨p.1.1,fun j u k v => ?_⟩
    rcases mem_insert.mp u with rfl|b <;> rcases mem_insert.mp v with rfl|c
    · have z := neighborMode_skew h p.1.1 m m r
      linarith
    · exact d _ c
    · have z := neighborMode_skew h p.1.1 (t b) m r
      rwa [d _ b,add_zero] at z
    exact p.1.2 _ b _ c
  have b := restrict_rank (K x r B) f
  have c := Submodule.finrank_le ((K x r B).map f)
  rw [finrank_pi,Fintype.card_coe] at c
  have z := Submodule.finrank_mono a
  omega

lemma neighborMode_block_cost (h : G.IsSRGWith 99 14 1 2) (t : B ⊆ N x) (r : ℚ) :
    finrank ℚ (M₀ x) ≤ B.card.choose 2 + finrank ℚ (K x r B) := by
  induction B using Finset.induction_on with
  | empty => rw [neighborMode_block_zero]; exact Nat.le_add_left _ _
  | @insert i B n ih =>
    obtain ⟨m,l⟩ := insert_subset_iff.mp t
    have a := neighborMode_block_step h l m r
    have b := ih l
    rw [card_insert_of_notMem n,Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]
    omega

theorem neighborMode_skew_cost (h : G.IsSRGWith 99 14 1 2) (x : V) (r : ℚ) :
    finrank ℚ (M₀ x) ≤ 78 + finrank ℚ (K x r (N x)) := by
  obtain ⟨i,m⟩ := card_pos.mp (show 0 < (N x).card by rw [neighborMode_neighbors h]; decide)
  have a := neighborMode_block_cost h (erase_subset i (N x)) r
  rw [neighborMode_block_last h m,card_erase_of_mem m,neighborMode_neighbors h] at a
  exact a

end Conway99.Correspondence
