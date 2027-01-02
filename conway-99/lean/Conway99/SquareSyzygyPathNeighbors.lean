module

public import Conway99.SquareSyzygyPathDegree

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

lemma squareSyzygy_middle_degree (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) (m : i ∈ (Λ)) (p : G.Adj i u) :
    (((Λ) ∩ (𝓛) i)).card ≤ 3 := by
  have a := squareSyzygy_fringe_link h m (j:=u) (by simp) (.inl p)
  have b := squareSyzygy_fringe_link h m (j:=x) (by simp)
    (.inr ⟨u,by simp,p,w.2.2.1⟩)
  have c := squareSyzygy_fringe_link h m (j:=y) (by simp)
    (.inr ⟨u,by simp,p,w.2.2.2.1.symm⟩)
  have s := squareSyzygy_path_cover (G:=G) (x:=x) (u:=u) (y:=y) i
  omega

theorem squareSyzygy_path_degree (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) (m : i ∈ (Λ)) :
    (((Λ) ∩ (𝓛) i)).card ≤ 4 ∧
      ((((Λ) ∩ (𝓛) i)).card = 4 → ∃ j ∈ ((Λ) ∩ (𝓛) i), (((Λ) ∩ (𝓛) j)).card ≤ 3) := by
  by_cases a : G.Adj i u
  · have l := squareSyzygy_middle_degree h w m a
    exact ⟨by omega,by omega⟩
  have l := (squareSyzygy_path_link m).resolve_left a
  have d := squareSyzygy_fringe_link h m (j:=u) (by simp) (Or.inr (by
    rcases l with r|r
    · exact ⟨x,by simp,r,w.2.2.1.symm⟩
    exact ⟨y,by simp,r,w.2.2.2.1⟩))
  have b := squareSyzygy_neighbor_links h (H:=((Λ) ∩ (𝓛) i)) inter_subset_right
    (show i ≠ x by rintro rfl; exact (fringe_mem.mp m).1 (by simp))
  have c := squareSyzygy_neighbor_links h (H:=((Λ) ∩ (𝓛) i)) inter_subset_right
    (show i ≠ y by rintro rfl; exact (fringe_mem.mp m).1 (by simp))
  have s := squareSyzygy_path_cover (G:=G) (x:=x) (u:=u) (y:=y) i
  have q : (((Λ) ∩ (𝓛) i) ∩ (𝓛) x).card + (((Λ) ∩ (𝓛) i) ∩ (𝓛) y).card ≤ 3 := by
    rcases l with r|r
    · rw [ite_eq_left r] at b
      omega
    rw [ite_eq_left r] at c
    omega
  refine ⟨by omega,fun e => ?_⟩
  obtain ⟨j,t⟩ := card_pos.mp (show 0 < (((Λ) ∩ (𝓛) i) ∩ (𝓛) u).card by omega)
  obtain ⟨p,z⟩ := mem_inter.mp t
  exact ⟨j,p,squareSyzygy_middle_degree h w (mem_inter.mp p).1
    ((G.mem_neighborFinset _ _).mp z).symm⟩

end Conway99.Correspondence
