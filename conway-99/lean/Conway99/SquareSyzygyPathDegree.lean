module

public import Conway99.SquareSyzygyPathFringe

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
local notation "A" => G.adjMatrix ℚ
local notation "𝓛" => G.neighborFinset
local notation "Ω" => eigenspaceE G
local notation "Γ" => triangleFringe G
local notation "𝓒" => fringeGraph G
variable {f : V → ℚ} {w : circuit G x u y v}

local notation "Λ" => triangleFringe G (insert x (insert u (singleton y)))


lemma squareSyzygy_fringe_link (h : G.IsSRGWith 99 14 1 2)
    (m : i ∈ (Γ) H) (n : j ∈ H) (a : G.Adj i j ∨ ∃ k ∈ H, G.Adj i k ∧ G.Adj j k) :
    (((Γ) H ∩ (𝓛) i) ∩ (𝓛) j).card ≤ 1 := by
  have b : i ≠ j := by rintro rfl; exact (fringe_mem.mp m).1 n
  have l := squareSyzygy_neighbor_links h (H:=(Γ) H ∩ (𝓛) i) inter_subset_right b
  rcases a with t|⟨k,w,r,s⟩
  · rw [ite_eq_left t] at l
    omega
  have q : ((Γ) H ∩ (𝓛) i) ∩ (𝓛) j ⊆ (common G i j).erase k := by
    intro z f
    obtain ⟨⟨p,u⟩,v⟩ := mem_inter.mp f |>.imp_left mem_inter.mp
    exact mem_erase.mpr ⟨by rintro rfl; exact (fringe_mem.mp p).1 w,mem_inter.mpr ⟨u,v⟩⟩
  have e := card_le_card q
  rw [card_erase_of_mem (mem_common.mpr ⟨r,s⟩)] at e
  have c := squareSyzygy_neighbor_links h (H:=(𝓛) i) (Subset.refl _) b
  rw [← common] at c
  omega

lemma squareSyzygy_path_link (m : i ∈ (Λ)) :
    G.Adj i u ∨ G.Adj i x ∨ G.Adj i y := by
  obtain ⟨_,j,n,t⟩ := fringe_mem.mp m
  simp only [mem_insert,mem_singleton] at n
  rcases n with rfl|rfl|rfl <;> tauto

lemma squareSyzygy_path_cover (i : V) :
    ((((Λ) ∩ (𝓛) i)).card) ≤
      (((Λ) ∩ (𝓛) i) ∩ (𝓛) x).card + (((Λ) ∩ (𝓛) i) ∩ (𝓛) y).card + (((Λ) ∩ (𝓛) i) ∩ (𝓛) u).card := by
  let B := ((Λ) ∩ (𝓛) i)
  have a : B ⊆ (B ∩ (𝓛) x) ∪ (B ∩ (𝓛) y) ∪ (B ∩ (𝓛) u) := by
    intro j n
    obtain ⟨_,k,s,t⟩ := fringe_mem.mp (mem_inter.mp n).1
    simp only [mem_insert,mem_singleton] at s
    simp only [mem_union,mem_inter,_root_.SimpleGraph.mem_neighborFinset]
    have b := t.symm
    rcases s with rfl|rfl|rfl <;> tauto
  exact (card_le_card a).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

end Conway99.Correspondence
