module

public import Conway99.SquareSyzygyPathNeighbors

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

def SquareSyzygyThin (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (H : Finset V) :=
  ∀ i ∈ H, (H ∩ G.neighborFinset i).card ≤ 4 ∧
    ((H ∩ G.neighborFinset i).card = 4 → ∃ j ∈ H ∩ G.neighborFinset i,
      (H ∩ G.neighborFinset j).card ≤ 3)

theorem squareSyzygy_thin_maximum (p : SquareSyzygyThin G H)
    (a : ∀ i ∈ H, 4 * f i ≤ ∑ j ∈ H ∩ (𝓛) i, f j) :
    ∀ i ∈ H, f i ≤ 0 := by
  intro i m
  by_contra! r
  obtain ⟨j,n,b⟩ := exists_max_image H f ⟨i,m⟩
  have v := r.trans_le (b i m)
  have c (k : V) (u : k ∈ H) (q : f k = f j) :
      (H ∩ (𝓛) k).card = 4 ∧ ∀ l ∈ H ∩ (𝓛) k, f l = f j := by
    have d := a k u
    rw [q] at d
    have z := (p k u).1
    have s : ∀ l ∈ H ∩ (𝓛) k, f l ≤ f j := fun l w => b l (mem_inter.mp w).1
    have l := sum_le_sum s
    rw [sum_const,nsmul_eq_mul] at l
    have e : (H ∩ (𝓛) k).card = 4 := by
      have g := le_of_mul_le_mul_right (d.trans l) v
      exact le_antisymm z (by exact_mod_cast g)
    refine ⟨e,?_⟩
    refine (sum_eq_sum_iff_of_le s).mp (le_antisymm (sum_le_sum s) ?_)
    rw [sum_const,nsmul_eq_mul,e,Nat.cast_ofNat]
    exact d
  obtain ⟨e,z⟩ := c j n rfl
  obtain ⟨k,w,d⟩ := (p j n).2 e
  have l := (c k (mem_inter.mp w).1 (z k w)).1
  omega

end Conway99.Correspondence
