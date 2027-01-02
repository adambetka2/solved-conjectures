module

public import Conway99.NeighborModeRoot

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

lemma neighborMode_root_entry (p : X ∈ M₀ x) (j : V) : X j x = 0 :=
  congrFun (show pairCutColumn x X = 0 from p.2) j

lemma neighborMode_root_sum (p : X ∈ M₀ x) (j : V) : (X * A) j x = 0 := by
  have t := neighborMode_mixed p.1 j x
  have a : (A * X) j x = 0 := by
    rw [_root_.SimpleGraph.adjMatrix_mul_apply]
    exact sum_eq_zero fun i _ => neighborMode_root_entry p i
  have m : X ∈ mixed G := p.1.2
  rwa [a,neighborMode_root_entry p,zero_add,add_zero,symm_adj m.1 j x] at t

lemma neighborMode_shift_sum (p : X ∈ M₀ x) (r : ℚ) (j : V) :
    ∑ i ∈ N x, columnShift G i r X j = 0 := by
  have t : ((A * X - r • X) * A) j x = 0 := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.sub_apply,Matrix.smul_apply,
      neighborMode_root_sum p,smul_zero,sub_zero,_root_.SimpleGraph.adjMatrix_mul_apply]
    exact sum_eq_zero fun i _ => neighborMode_root_sum p i
  rw [_root_.SimpleGraph.mul_adjMatrix_apply] at t
  exact t

lemma neighborMode_zero_block (h : G.IsSRGWith 99 14 1 2) (p : X ∈ M₀ x)
    (m : i ∈ N x) (n : j ∈ N x) : X i j = 0 := by
  obtain ⟨s,d,_,b⟩ := neighborMode_extended h p.1
  have e := (G.mem_neighborFinset _ _).mp m
  have a := (G.mem_neighborFinset _ _).mp n
  by_cases k : i = j
  · rw [k,d]
  by_cases z : G.Adj i j
  · have c := pairCut_extended_triangle h p.1 e a z
    rwa [s.apply i x,neighborMode_root_entry p,neighborMode_root_entry p,zero_add,add_zero] at c
  have t := Diagonal.two h (Diagonal.mem_across.mpr ⟨k,z⟩)
  obtain ⟨v,u,w⟩ := Finset.exists_mem_ne (s := Diagonal.common G i j)
    (show 1 < (Diagonal.common G i j).card by omega) x
  obtain ⟨f,g⟩ := Diagonal.mem_common.mp u
  have c : circuit G i v j x := ⟨k,w,f,g.symm,a.symm,e⟩
  rw [b c,neighborMode_root_entry p,neg_zero]

lemma neighborMode_skew (h : G.IsSRGWith 99 14 1 2) (p : X ∈ M₀ x)
    (m : i ∈ N x) (n : j ∈ N x) (r : ℚ) :
    columnShift G i r X j + columnShift G j r X i = 0 := by
  change (A * X - r • X) j i + (A * X - r • X) i j = 0
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    neighborMode_zero_block h p m n,neighborMode_zero_block h p n m,smul_zero,sub_zero,sub_zero]
  have z := neighborMode_mixed p.1 j i
  rwa [neighborMode_zero_block h p n m,add_zero] at z

def neighborModeBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (r : ℚ) (B : Finset V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ neighborModeRoot G x ∧
    ∀ i ∈ B, ∀ j ∈ B, columnShift G i r X j = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun i _ j _ => by rw [map_zero,Pi.zero_apply]⟩
  add_mem' := fun p q => ⟨Submodule.add_mem _ p.1 q.1,fun i m j n => by
    rw [map_add,Pi.add_apply,p.2 i m j n,q.2 i m j n,add_zero]⟩
  smul_mem' := fun a _ p => ⟨Submodule.smul_mem _ a p.1,fun i m j n => by
    rw [map_smul,Pi.smul_apply,p.2 i m j n,smul_zero]⟩

local notation "K" => neighborModeBlock G

lemma neighborMode_block_mono (d : S ⊆ B) : K x r B ≤ K x r S :=
  fun _ p => ⟨p.1,fun i m j n => p.2 i (d m) j (d n)⟩

lemma neighborMode_block_last (h : G.IsSRGWith 99 14 1 2) (m : i ∈ N x) (r : ℚ) :
    K x r ((N x).erase i) = K x r (N x) := by
  refine le_antisymm ?_ (neighborMode_block_mono (erase_subset _ _))
  intro X p
  have q (j : V) (n : j ∈ (N x).erase i) : ∀ k ∈ N x, columnShift G k r X j = 0 :=
    neighborMode_erase m (neighborMode_shift_sum p.1 r j) (fun k a => p.2 k a j n)
  refine ⟨p.1,fun j n k a => ?_⟩
  have e : ∀ l ∈ N x, columnShift G l r X j = 0 :=
    neighborMode_erase m (neighborMode_shift_sum p.1 r j) fun l u => by
      have d := neighborMode_skew h p.1 (mem_erase.mp u).2 n r
      rwa [q l u j n,add_zero] at d
  have c := neighborMode_skew h p.1 n a r
  rwa [e k a,add_zero] at c

end Conway99.Correspondence
