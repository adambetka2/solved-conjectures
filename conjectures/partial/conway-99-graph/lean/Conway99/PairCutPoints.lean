module

public import Conway99.PairCutColumns
public import Conway99.LocalColumns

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
local notation "P" => pairCutPinned G
local notation "d₊" => fun S : Finset V => finrank ℚ (pairCutPinned G S)

lemma pairCut_one_friend (h : G.IsSRGWith 99 14 1 2) (t : S.card ≤ 7) (m : i ∈ S) :
    ∃ y ∉ S, ∃ z ∉ S, ∀ j ∈ S,
      (G.Adj j y ↔ j = i) ∧ ¬ G.Adj j z := by
  let W := (S.erase i).biUnion fun j => N i \ U j i
  have g : (N i).card = 14 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  have f : W.card ≤ 12 := by
    apply card_biUnion_le.trans
    have d (j : V) (w : j ∈ S.erase i) : (N i \ U j i).card = 2 := by
      have a : U j i ⊆ N i := fun _ p => (G.mem_neighborFinset _ _).mpr (mem_advances.mp p).1
      rw [card_sdiff_of_subset a,pairCut_advance_card h (mem_erase.mp w).1,g]
    rw [sum_congr rfl d,sum_const,smul_eq_mul,card_erase_of_mem m]
    omega
  obtain ⟨y,a,b⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show W.card < (N i).card by omega)
  have e := (G.mem_neighborFinset _ _).mp a
  have d (j : V) (n : j ∈ S) (k : j ≠ i) : j ≠ y ∧ ¬ G.Adj j y := by
    have c : y ∈ U j i := by
      by_contra v
      exact b (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨k,n⟩,mem_sdiff.mpr ⟨a,v⟩⟩)
    exact Diagonal.mem_across.mp (mem_advances.mp c).2
  have outside : ∃ w ∉ S, ∀ j ∈ S, ¬ G.Adj j w := by
    let B := (S.erase i).biUnion fun j => U i j ∪ {j}
    have k : B.card ≤ 78 := by
      apply card_biUnion_le.trans
      have k' (j : V) (n : j ∈ S.erase i) : (U i j ∪ {j}).card ≤ 13 := by
        apply (card_union_le _ _).trans
        rw [pairCut_advance_card h (mem_erase.mp n).1.symm,card_singleton]
      apply (sum_le_sum k').trans
      rw [sum_const,smul_eq_mul,card_erase_of_mem m]
      omega
    obtain ⟨w,p,q'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show B.card < (O i).card by rw [Diagonal.count_across h]; omega)
    have nw := Diagonal.mem_across.mp p
    refine ⟨w,fun v => q' (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨nw.1.symm,v⟩,
      mem_union_right _ (mem_singleton_self w)⟩),fun j n g' => ?_⟩
    have v : j ≠ i := fun r => nw.2 (r ▸ g')
    exact q' (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨v,n⟩,
      mem_union_left _ (mem_advances.mpr ⟨g',p⟩)⟩)
  obtain ⟨w,v,rw'⟩ := outside
  exact ⟨y,fun n => (d y n e.ne.symm).1 rfl,w,v,fun j n =>
    ⟨⟨fun g' => by_contra fun k => (d _ n k).2 g',fun u => u.symm ▸ e⟩,rw' _ n⟩⟩

def pairCutPointEval (S : Finset V) : (V → ℚ) →ₗ[ℚ] (↥S → ℚ) where
  toFun w i := w i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pairCut_point_modes (h : G.IsSRGWith 99 14 1 2) (t : S.card ≤ 7)
    {r s : ℚ} (l : r + s = -1) (k : r * s = -12) :
    (Module.End.eigenspace (A).mulVecLin s).map (pairCutPointEval S) = ⊤ := by
  apply restrict_full
  intro i
  obtain ⟨y,ny,z,nz,q⟩ := pairCut_one_friend h t i.property
  let w := (A).col y - (A).col z - r • (δ y - δ z)
  refine ⟨w,?_,?_⟩
  · apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ w = s • w
    have m : A * (A - r • (1 : Matrix V V ℚ)) =
        s • (A - r • (1 : Matrix V V ℚ)) + (2 : ℚ) • J := by
      rw [Matrix.mul_sub,adjMatrix_sq_rat h,Matrix.mul_smul,Matrix.mul_one,
        smul_sub,smul_smul,mul_comm s r,k,show s = -1-r by linarith]
      module
    have we : w = (A - r • (1 : Matrix V V ℚ)) *ᵥ (δ y - δ z) := by
      rw [sub_mulVec,smul_mulVec,one_mulVec,mulVec_sub,mulVec_single_one,mulVec_single_one]
    have hj : J *ᵥ (δ y - δ z) = 0 := by
      rw [mulVec_sub,mulVec_single_one,mulVec_single_one,show (J).col y = (J).col z from rfl,sub_self]
    rw [we,mulVec_mulVec,m,add_mulVec,smul_mulVec,smul_mulVec,hj,smul_zero,add_zero]
  · funext j
    have n : j.val ≠ y := fun e => ny (e ▸ j.property)
    have p : j.val ≠ z := fun e => nz (e ▸ j.property)
    have d := q j.val j.property
    change w j.val = (Pi.single i (1 : ℚ) : ↥S → ℚ) j
    simp only [w,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,
      _root_.SimpleGraph.adjMatrix_apply,Pi.single_apply,d.1,d.2,n,p,Subtype.ext_iff]
    split_ifs <;> norm_num <;> grind

theorem pairCut_point_cost (h : G.IsSRGWith 99 14 1 2) (t : S.card ≤ 7) :
    S.card + finrank ℚ ↥(eigenspaceF G ⊓ LinearMap.ker (pairCutPointEval S)) = 44 ∧
    S.card + finrank ℚ ↥(eigenspaceE G ⊓ LinearMap.ker (pairCutPointEval S)) = 54 := by
  have a := restrict_rank (eigenspaceF G) (pairCutPointEval S)
  have b := restrict_rank (eigenspaceE G) (pairCutPointEval S)
  have c : (eigenspaceF G).map (pairCutPointEval S) = ⊤ :=
    pairCut_point_modes h t (r := 3) (s := -4) (by norm_num) (by norm_num)
  have d : (eigenspaceE G).map (pairCutPointEval S) = ⊤ :=
    pairCut_point_modes h t (r := -4) (s := 3) (by norm_num) (by norm_num)
  rw [c,finrank_top,finrank_pi,Fintype.card_coe,finrank_eigenspaceF h] at a
  rw [d,finrank_top,finrank_pi,Fintype.card_coe,finrank_eigenspaceE h] at b
  exact ⟨a,b⟩

end Conway99.Correspondence
