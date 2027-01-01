module

public import Conway99.PairCutSites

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

def pairCutPinned (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Submodule ℚ (Matrix V V ℚ) where
  carrier := {X | X ∈ pairCutFiber G 33 ∧ ∀ i ∈ S, ∀ j, X i j = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨p,q⟩ ⟨r,s⟩
    exact ⟨Submodule.add_mem _ p r,fun i m j => by
      rw [Matrix.add_apply,q i m,s i m,zero_add]⟩
  smul_mem' := by
    rintro t X ⟨p,q⟩
    exact ⟨Submodule.smul_mem _ t p,fun i m j => by rw [Matrix.smul_apply,q i m,smul_zero]⟩

local notation "P" => pairCutPinned G

lemma pairCut_pinned_empty : P ∅ = L₊ := by
  ext X
  change (_ ∧ ∀ i ∈ (∅ : Finset V), ∀ j, X i j = 0) ↔ _
  simp

lemma pairCut_square_entry (h : G.IsSRGWith 99 14 1 2) (p : X ∈ L₊) (q : circuit G i u j v) :
    X i j = -X u v :=
  ((pairCut_positive_iff h p.1).mp (Module.End.mem_eigenspace_iff.mp p.2)).2 q

lemma pairCut_pin_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P S) (m : k ∈ S) (i : V) :
    ∑ y ∈ N k, X i y = 0 := by
  have t : PairCutLocal G X := p.1.1
  have d := ((pairCut_positive_iff h t).mp (Module.End.mem_eigenspace_iff.mp p.1.2)).1
  have a : (X * A) k i = 0 := by
    rw [_root_.SimpleGraph.mul_adjMatrix_apply]
    exact sum_eq_zero fun j _ => p.2 k m j
  have c := congrArg (fun M => M k i) d
  rwa [shift_apply,Matrix.add_apply,Matrix.add_apply,p.2 k m,a,add_zero,add_zero,
    symm_adj t.symm i k,_root_.SimpleGraph.mul_adjMatrix_apply,Matrix.zero_apply] at c

lemma pairCut_advance_sum (p : PairCutLocal G X) (i j : V) :
    (X * A) i j = (∑ y ∈ U i j, X i y) +
      ∑ y ∈ Diagonal.common G i j, X i y := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply]
  have e : U i j ∪ Diagonal.common G i j = (N j).erase i := by
    ext x
    simp [mem_advances,ne_comm]
    have d : G.Adj i x → i ≠ x := fun e => e.ne
    tauto
  have f : Disjoint (U i j) (Diagonal.common G i j) := by
    rw [disjoint_left]
    exact fun y m n => (Diagonal.mem_across.mp (mem_advances.mp m).2).2
      (Diagonal.mem_common.mp n).1
  rw [← sum_union f,e]
  by_cases z : i ∈ N j
  · rw [← add_sum_erase (N j) (fun y => X i y) z,p.diag,zero_add]
  rw [erase_eq_of_notMem z]

lemma pairCut_site_total (p : PairCutLocal G X) (i : V) : ∑ y ∈ O i, X i y = 0 := by
  have a := p.near (i := i) (.inl rfl)
  unfold pairCutFrame at a
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,p.diag,pairCut_advance_sum p,show Diagonal.common G i i = N i from
      inter_self _,show U i i = ∅ by ext y; simp [mem_advances]; tauto,sum_empty] at a
  have d : ∑ y, X i y = 0 := by
    simpa [Matrix.mulVec,dotProduct] using congrFun p.centered i
  have b : O i = (univ \ N i).erase i := by ext y; simp [ne_comm]
  have m : i ∈ univ \ N i := by simp
  have c := sum_sdiff (f := fun y => X i y) (subset_univ (N i))
  rw [← add_sum_erase _ _ m,p.diag,d] at c
  rw [b]
  linarith

lemma pairCut_row_rule (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    (e : G.Adj i j) (a : G.Adj i k) (b : G.Adj j k) :
    X i j + 2 * ((∑ y ∈ U i j, X i y) + X i k) = 0 := by
  have t := p.near (.inr e)
  unfold pairCutFrame at t
  rwa [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,pairCut_advance_sum p,triangle_common h e a b,sum_singleton] at t

lemma pairCut_pin_advances (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P S)
    (e : G.Adj i j) (m : j ∈ S) (w : y ∈ U i j) : X i y = 0 := by
  obtain ⟨a,b⟩ := mem_advances.mp w
  obtain ⟨v,f,g⟩ := Finset.exists_mem_ne (s := Diagonal.common G i y)
    (show 1 < (Diagonal.common G i y).card by rw [Diagonal.two h b]; decide) j
  obtain ⟨c,d⟩ := Diagonal.mem_common.mp f
  have q : circuit G i j y v := ⟨(Diagonal.mem_across.mp b).1,g.symm,e,a,d,c.symm⟩
  rw [pairCut_square_entry h p.1 q,p.2 j m,neg_zero]

lemma pairCut_full_row (h : G.IsSRGWith 99 14 1 2) (p : PairCutLocal G X)
    (z : ∀ y ∈ O i, X i y = 0) (j : V) : X i j = 0 := by
  by_cases n : i = j
  · subst j
    exact p.diag i
  by_cases e : G.Adj i j
  · obtain ⟨k,w⟩ := Finset.card_eq_one.mp (Diagonal.one h e)
    obtain ⟨a,b⟩ := Diagonal.mem_common.mp (show k ∈ Diagonal.common G i j by rw [w]; simp)
    have c := pairCut_row_rule h p e a b
    have d := pairCut_row_rule h p a e b.symm
    rw [sum_eq_zero (s := U i j) fun l f => z l (mem_advances.mp f).2] at c
    rw [sum_eq_zero (s := U i k) fun l f => z l (mem_advances.mp f).2] at d
    linarith
  exact z _ (Diagonal.mem_across.mpr ⟨n,e⟩)

end Conway99.Correspondence
