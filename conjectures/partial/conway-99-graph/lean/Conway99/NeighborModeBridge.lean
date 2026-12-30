module

public import Conway99.NeighborModeRank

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

def neighborModeSites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x a : V) :=
  (G.neighborFinset x ∪ G.neighborFinset a) \ {x,a}

local notation "T₀" => neighborModeSites G

lemma neighborMode_mem_sites : i ∈ T₀ x y ↔
    (G.Adj x i ∨ G.Adj y i) ∧ i ≠ x ∧ i ≠ y := by
  simp [neighborModeSites]

lemma neighborMode_size (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    (T₀ x y).card = 25 := by
  have t : ({x,y} : Finset V) ⊆ N x ∪ N y := by
    intro k q
    rcases mem_insert.mp q with rfl|a
    · simp [e.symm]
    rw [mem_singleton.mp a]
    simp [e]
  have b : N x ∩ N y = Diagonal.common G x y := by ext; simp
  have a := card_union_add_card_inter (N x) (N y)
  rw [b,Diagonal.one h e,neighborMode_neighbors h,neighborMode_neighbors h] at a
  unfold neighborModeSites
  rw [card_sdiff_of_subset t,card_insert_of_notMem (by simpa using e.ne),card_singleton]
  omega

lemma neighborMode_side_bound (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x i) (n : i ≠ y) :
    (N i ∩ T₀ x y).card ≤ 2 := by
  have d : x ∈ Diagonal.common G i y := Diagonal.mem_common.mpr ⟨a.symm,e.symm⟩
  have c : (Diagonal.common G i y).card ≤ 2 := by
    by_cases b : G.Adj i y
    · rw [Diagonal.one h b]; decide
    rw [Diagonal.two h (Diagonal.mem_across.mpr ⟨n,b⟩)]
  have t : N i ∩ T₀ x y ⊆ Diagonal.common G i x ∪ (Diagonal.common G i y).erase x := by
    intro j p
    have b := (G.mem_neighborFinset _ _).mp (mem_inter.mp p).1
    obtain ⟨u,v,_⟩ := neighborMode_mem_sites.mp (mem_inter.mp p).2
    exact mem_union.mpr (u.imp (fun l => Diagonal.mem_common.mpr ⟨b,l⟩)
      fun l => mem_erase.mpr ⟨v,Diagonal.mem_common.mpr ⟨b,l⟩⟩)
  apply (card_le_card t).trans
  apply (card_union_le _ _).trans
  rw [Diagonal.one h a.symm,card_erase_of_mem d]
  omega

lemma neighborMode_degree (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (m : i ∈ T₀ x y) : (N i ∩ T₀ x y).card ≤ 2 := by
  obtain ⟨a,b,c⟩ := neighborMode_mem_sites.mp m
  rcases a with t|t
  · exact neighborMode_side_bound h e t c
  rw [show T₀ x y = T₀ y x by unfold neighborModeSites; rw [union_comm,pair_comm]]
  exact neighborMode_side_bound h e.symm t b

lemma neighborMode_isolated (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    N z ∩ T₀ x y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i p
  have f := (G.mem_neighborFinset _ _).mp (mem_inter.mp p).1
  obtain ⟨w,n,m⟩ := neighborMode_mem_sites.mp (mem_inter.mp p).2
  rcases w with t|t
  · exact m (Diagonal.unique h a t f e b.symm)
  exact n (Diagonal.unique h b t f e.symm a.symm)

end Conway99.Correspondence
