module

public import Conway99.LinkIncidence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "N" => G.neighborFinset
local notation "Λ" => linkMatrix G
local notation "S" => linkSites G

lemma overlap_impulse (Y : Matrix V V ℚ) (x y u v : V) :
    overlap G (impulse x y u v) Y =
      (A * Y * (A+1)) y x + (A * Y * (A+1)) x y -
      (A * Y * (A+1)) v u - (A * Y * (A+1)) u v := by
  rw [overlap,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A]
  simp only [impulse,Matrix.sub_mul,Matrix.add_mul,trace_add,trace_sub,trace_single_mul,
    one_smul]

lemma link_source (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (A * Λ x y * A) y x = 2 := by
  rw [link_walk_root]
  have z (i : V) (w : i ∈ common G x y) : ((S x y i).card : ℚ) = 1 := by
    rw [link_parent_degree h m (mem_common.mp w).1 (mem_common.mp w).2,Nat.cast_one]
  rw [sum_congr rfl z,sum_const,two h m]
  norm_num

lemma link_walk_floor (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    4 ≤ (A * Λ x y * (A+1)) y x + (A * Λ x y * (A+1)) x y := by
  have f (i j : V) : 0 ≤ (A * Λ x y) i j := by
    rw [symm_adj (link_symm x y)]
    exact link_adj_pos _ _ _ _
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,Matrix.add_apply,
    (link_walk_symm x y).apply y x,link_source h m]
  linarith only [f x y,f y x]

lemma link_sink (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (A * Λ x y * (A+1)) u v ≤ 1 := by
  have t (i : V) : (Λ x y * (A+1)) i v = ∑ j ∈ S x y i, (A+1) j v := by
    simp only [Matrix.mul_apply,link_apply,ite_mul,one_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
  have e : (A * Λ x y * (A+1)) u v =
      ∑ i ∈ common G x u, ∑ j ∈ S x y i, (A+1) j v := by
    rw [Matrix.mul_assoc, _root_.SimpleGraph.adjMatrix_mul_apply]
    simp only [t]
    refine (sum_subset (show common G x u ⊆ N u from inter_subset_right) ?_).symm
    intro i p n
    have z : ¬ G.Adj x i := fun f => n (mem_common.mpr ⟨f,by simpa using p⟩)
    rw [link_empty z,sum_empty]
  rw [e]
  have b (i : V) (p : i ∈ common G x u) : ∑ j ∈ S x y i, (A+1) j v ≤ 1 := by
    have a := mem_common.mp p
    have m := mem_across.mpr ⟨q.1,q.missing h⟩
    have w : i ∈ tips G x y :=
      mem_tips.mpr ⟨a.1,u,mem_common.mpr ⟨q.2.2.1,q.2.2.2.1.symm⟩,a.2.symm⟩
    refine le_trans (b := ∑ _j ∈ S x y i, (1 : ℚ)) (sum_le_sum fun j _ => ?_) ?_
    · by_cases s : j = v
      · subst j; simp
      rw [Matrix.add_apply, Matrix.one_apply_ne s,add_zero]
      exact (adj_zero_one _ _ _).2
    rw [sum_const,link_tip_degree h m w,one_smul]
  refine (sum_le_sum b).trans ?_
  rw [sum_const,Diagonal.one h q.2.2.1,one_smul]

lemma link_impulse (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    2 ≤ overlap G (impulse x y u v) (Λ x y) := by
  rw [overlap_impulse]
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  linarith only [link_sink h q,link_sink h q.rev,link_walk_floor h m]

lemma impulse_overlap_root (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (A * impulse x y u v * (A+1)) x y = -2 := by
  have e : (A * impulse x y u v) x y = 0 := by
    rw [impulse,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_apply,Matrix.sub_apply,
      Matrix.add_apply,Matrix.mul_single_apply_same,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ q.1.symm,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ q.2.2.2.2.1.ne,
      Matrix.mul_single_apply_of_ne _ _ _ _ _ q.2.2.2.1.ne.symm]
    simp
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,sandwich_impulse,e]
  norm_num [q.missing h,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1.symm,q.2.2.2.2.2.symm]

omit [Fintype V] in
lemma impulse_rotate (x y u v : V) : impulse y x v u = impulse x y u v := by
  unfold impulse
  abel

lemma impulse_overlap (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    overlap G (impulse x y u v) (impulse x y u v) = -8 := by
  have a := impulse_overlap_root h q.rot.rot
  have b := impulse_overlap_root h q.rot
  have c := impulse_overlap_root h q.rot.rot.rot
  rw [impulse_rotate] at a
  rw [impulse_turn,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply] at b
  rw [impulse_rotate,impulse_turn,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_apply] at c
  rw [overlap_impulse]
  linarith only [a,b,c,impulse_overlap_root h q]

end Conway99.Correspondence
