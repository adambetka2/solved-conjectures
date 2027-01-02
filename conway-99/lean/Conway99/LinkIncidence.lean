module

public import Conway99.LinkBounds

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

lemma link_nonempty (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (a : G.Adj x i) :
    1 ≤ (S x y i).card := by
  by_cases b : G.Adj y i
  · rw [link_parent_degree h m a b]
  have z : i ∈ across G y := mem_across.mpr ⟨fun n => (mem_across.mp m).2 (n.symm ▸ a),b⟩
  have t : common G y i \ common G x i ⊆ advances G x y ∩ N i := by
    intro j e
    obtain ⟨l,r⟩ := mem_sdiff.mp e
    obtain ⟨n,k⟩ := mem_common.mp l
    exact mem_inter.mpr ⟨mem_advances.mpr ⟨n,mem_across.mpr ⟨
      fun d => (mem_across.mp m).2 (d.symm ▸ n.symm),
      fun d => r (mem_common.mpr ⟨d,k⟩)⟩⟩,by simpa using k⟩
  rw [link_card h a]
  have g : (common G y i).card - (common G x i).card ≤ (advances G x y ∩ N i).card :=
    le_trans (le_card_sdiff _ _) (card_le_card t)
  rw [two h z,Diagonal.one h a] at g
  exact g

lemma link_walk (x y i j : V) :
    (A * Λ x y * A) i j = ∑ a ∈ N i, (Λ x y * A) a j := by
  rw [Matrix.mul_assoc,_root_.SimpleGraph.adjMatrix_mul_apply]

lemma link_walk_symm (x y : V) : (A * Λ x y * A).IsSymm := by
  change (A * Λ x y * A)ᵀ = _
  rw [transpose_mul,transpose_mul,TriangleForest.adjMatrix_transpose,(link_symm x y).eq,
    Matrix.mul_assoc]

lemma link_walk_pos (x y i j : V) : 0 ≤ (A * Λ x y * A) i j := by
  rw [link_walk]
  exact sum_nonneg fun _ _ => link_adj_pos _ _ _ _

lemma link_weight (x y i : V) :
    (Λ x y * A) i x = (S x y i).card := by
  rw [link_adj]
  have f (j : V) (m : j ∈ S x y i) : A j x = 1 :=
    (_root_.SimpleGraph.adjMatrix_apply _ _ _).trans (ite_eq_left (link_last m).symm)
  rw [sum_congr rfl f,sum_const,nsmul_eq_mul,mul_one]

lemma link_walk_root (x y i : V) :
    (A * Λ x y * A) i x = ∑ a ∈ common G x i, ((S x y a).card : ℚ) := by
  rw [link_walk]
  simp only [link_weight]
  refine (sum_subset (show common G x i ⊆ N i from inter_subset_right) ?_).symm
  intro a k t
  have n : ¬ G.Adj x a := fun e => t (mem_common.mpr ⟨e,by simpa using k⟩)
  rw [link_empty n,card_empty,Nat.cast_zero]

lemma link_trace (Y : Matrix V V ℚ) (x y : V) :
    (Λ x y * Y).trace = ∑ i, ∑ j ∈ S x y i, Y j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,link_apply,ite_mul,
    one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma link_adjacent (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    4 ≤ overlap G (Λ x y) (Λ u v) := by
  let R := A * Λ u v * A
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  have t := mem_across.mpr ⟨q.2.1,q.rot.missing h⟩
  obtain ⟨a,r⟩ := card_eq_one.mp (link_parent_degree h m q.2.2.1 q.2.2.2.1.symm)
  have e : a ∈ S x y u := r.symm ▸ mem_singleton_self _
  have f : 2 ≤ R a u := by
    unfold R
    rw [link_walk_root]
    refine le_trans (b := ∑ _i ∈ common G u a, (1 : ℚ)) ?_ ?_
    · rw [sum_const,two h (link_across h e)]
      norm_num
    exact sum_le_sum fun i k => by exact_mod_cast link_nonempty h t (mem_common.mp k).1
  have b : 4 ≤ (Λ x y * A * Λ u v * A).trace := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc A,link_trace]
    have n (i : V) (_ : i ∈ univ) : 0 ≤ ∑ j ∈ S x y i, R j i :=
      sum_nonneg fun _ _ => link_walk_pos _ _ _ _
    have w := sum_le_sum_of_subset_of_nonneg (subset_univ ({u,a} : Finset V))
      (fun i l _ => n i l)
    rw [sum_pair (link_ne e)] at w
    have d := single_le_sum (f := fun j => R j u) (fun _ _ => link_walk_pos _ _ _ _) e
    have g := single_le_sum (f := fun j => R j a) (fun _ _ => link_walk_pos _ _ _ _) (link_swap e)
    have z : R u a = R a u := (link_walk_symm u v).apply _ _
    change 4 ≤ ∑ i, ∑ j ∈ S x y i, R j i
    linarith only [f,w,d,g,z]
  rw [overlap,Matrix.mul_add,Matrix.mul_one,trace_add,link_overlap_linear]
  exact le_add_of_le_of_nonneg b (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => (adj_zero_one _ _ _).1)

end Conway99.Correspondence
