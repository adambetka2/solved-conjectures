module

public import Conway99.LinkDegrees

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

lemma overlap_symm (s : X.IsSymm) (t : Y.IsSymm) :
    overlap G X Y = overlap G Y X := by
  have a : (X * A * Y).trace = (Y * A * X).trace := by
    conv_lhs => rw [← trace_transpose,transpose_mul,transpose_mul,
      TriangleForest.adjMatrix_transpose,s.eq,t.eq,← Matrix.mul_assoc]
  rw [overlap,overlap,Matrix.mul_add,Matrix.mul_add,Matrix.mul_one,Matrix.mul_one,trace_add,
    trace_add,a,Matrix.mul_assoc (X * A) Y A, Matrix.mul_assoc (Y * A) X A,trace_mul_comm (X * A)]

lemma overlap_add (X Y W : Matrix V V ℚ) :
    overlap G (X+Y) W = overlap G X W + overlap G Y W := by
  simp only [overlap,Matrix.add_mul,trace_add]

lemma overlap_sub (X Y W : Matrix V V ℚ) :
    overlap G (X-Y) W = overlap G X W - overlap G Y W := by
  simp only [overlap,Matrix.sub_mul,trace_sub]

lemma overlap_add_right (X Y W : Matrix V V ℚ) :
    overlap G X (Y+W) = overlap G X Y + overlap G X W := by
  simp only [overlap, Matrix.mul_add (X*A),Matrix.add_mul,trace_add]

lemma overlap_sub_right (X Y W : Matrix V V ℚ) :
    overlap G X (Y-W) = overlap G X Y - overlap G X W := by
  simp only [overlap,Matrix.mul_sub,Matrix.sub_mul,trace_sub]

omit [Fintype V] [DecidableEq V] in
lemma adj_zero_one (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ G.adjMatrix ℚ i j ∧ G.adjMatrix ℚ i j ≤ 1 := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  split <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma adj_cross (x y : V) : A x y = A y x :=
  congrArg (fun M => M y x) (TriangleForest.adjMatrix_transpose (G := G))

lemma link_adj (x y i j : V) :
    (Λ x y * A) i j = ∑ a ∈ S x y i, A a j := by
  simp only [Matrix.mul_apply,link_apply,ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter]

lemma link_adj_pos (x y i j : V) : 0 ≤ (Λ x y * A) i j := by
  rw [link_adj]
  exact sum_nonneg fun _ _ => (adj_zero_one _ _ _).1

lemma link_adj_out (p : ¬G.Adj x i) (y j : V) : (Λ x y * A) i j = 0 := by
  rw [link_adj,link_empty p,sum_empty]

lemma link_overlap_square (x y u v : V) :
    (Λ x y * A * Λ u v * A).trace =
      ∑ i ∈ N x, ∑ j ∈ N u, (Λ x y * A) i j * (Λ u v * A) j i := by
  rw [Matrix.mul_assoc (Λ x y * A) (Λ u v) A, Matrix.trace]
  refine Eq.trans (sum_subset (subset_univ (N x)) ?_).symm ?_
  · intro i _ n
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have f : ¬ G.Adj x i := by simpa using n
    exact sum_eq_zero fun j _ => by rw [link_adj_out f, zero_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine (sum_subset (subset_univ (N u)) ?_).symm
  intro j _ n
  have f : ¬ G.Adj u j := by simpa using n
  rw [link_adj_out f,mul_zero]

lemma link_overlap_linear (x y u v : V) :
    (Λ x y * A * Λ u v).trace =
      ∑ i ∈ common G x u, ∑ j ∈ S u v i, ∑ a ∈ S x y i, A a j := by
  have e (i : V) : (Λ x y * A * Λ u v) i i =
      ∑ j ∈ S u v i, ∑ a ∈ S x y i, A a j := by
    rw [Matrix.mul_apply]
    simp only [link_adj,(link_symm u v (G := G)).apply i,link_apply,mul_ite,mul_one,mul_zero,
      ← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [Matrix.trace, Matrix.diag_apply,e]
  refine (sum_subset (subset_univ _) ?_).symm
  intro i _ n
  by_cases a : G.Adj x i
  · rw [link_empty (show ¬ G.Adj u i from fun f => n (mem_common.mpr ⟨a,f⟩)),sum_empty]
  simp only [link_empty a,sum_empty,sum_const_zero]

lemma link_overlap (x y u v : V) :
    overlap G (Λ x y) (Λ u v) =
      (∑ i ∈ N x, ∑ j ∈ N u, (Λ x y * A) i j * (Λ u v * A) j i) +
      (∑ i ∈ common G x u, ∑ j ∈ S u v i, ∑ a ∈ S x y i, A a j) := by
  rw [overlap, Matrix.mul_add, Matrix.mul_one,trace_add,link_overlap_square,link_overlap_linear]

lemma link_square_bound (x y u v : V) (w : ℚ)
    (s : (∑ i ∈ N x, ∑ j ∈ N u, ((Λ x y * A) i j)^2) ≤ w)
    (t : (∑ j ∈ N u, ∑ i ∈ N x, ((Λ u v * A) j i)^2) ≤ w) :
    (Λ x y * A * Λ u v * A).trace ≤ w := by
  have f (i j : V) : 2 * ((Λ x y * A) i j * (Λ u v * A) j i) ≤
      ((Λ x y * A) i j)^2 + ((Λ u v * A) j i)^2 := by
    linarith only [sq_nonneg ((Λ x y * A) i j - (Λ u v * A) j i)]
  have l := sum_le_sum (s := N x) (fun i _ =>
    sum_le_sum (s := N u) (fun j _ => f i j))
  simp only [← mul_sum,sum_add_distrib] at l
  rw [sum_comm] at t
  rw [link_overlap_square]
  linarith only [s,t,l]

lemma link_row_square (x y i z : V) :
    ∑ j ∈ N z, ((Λ x y * A) i j)^2 =
      ∑ a ∈ S x y i, ∑ b ∈ S x y i, (((N z ∩ common G a b).card) : ℚ) := by
  have e (a b : V) : ∑ j ∈ N z, A a j * A b j = ((N z ∩ common G a b).card : ℚ) := by
    have r (j : V) : A a j * A b j = if j ∈ common G a b then 1 else 0 := by
      rw [_root_.SimpleGraph.adjMatrix_apply,_root_.SimpleGraph.adjMatrix_apply]
      by_cases u : G.Adj a j <;> simp [u]
    simp only [r,← sum_filter,filter_mem_eq_inter,sum_const, nsmul_eq_mul,mul_one]
  simp only [link_adj,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simpa only [mul_comm (A b _) (A a _)] using e a b

lemma link_diagonal_cap (h : G.IsSRGWith 99 14 1 2)
    (a : G.Adj x i) (b : G.Adj x j) :
    ((N x ∩ common G i j).card : ℚ) ≤ if i = j then 1 else 0 := by
  by_cases n : i = j
  · subst j
    rw [ite_eq_left rfl,common,inter_self,← show common G x i = N x ∩ N i from rfl,Diagonal.one h a]
    simp
  rw [ite_eq_right n]
  have z : N x ∩ common G i j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun k m => ?_
    obtain ⟨l,r⟩ := mem_inter.mp m
    obtain ⟨e,f⟩ := mem_common.mp r
    exact n (Diagonal.unique h (by simpa using l : G.Adj x k) a e.symm b f.symm)
  simp [z]

lemma link_opposite_cap (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x)
    (a : G.Adj x i) (b : G.Adj x j) :
    ((N y ∩ common G i j).card : ℚ) ≤ 1 + if i = j then 1 else 0 := by
  by_cases n : i = j
  · subst j
    have r : y ≠ i := fun t => (mem_across.mp m).2 (t.symm ▸ a)
    rw [ite_eq_left rfl,common,inter_self]
    norm_num
    exact common_two h r
  rw [ite_eq_right n,add_zero]
  have t : N y ∩ common G i j ⊆ (common G i j).erase x := by
    intro k s
    obtain ⟨e,r⟩ := mem_inter.mp s
    refine mem_erase.mpr ⟨fun p => (mem_across.mp m).2 ?_,r⟩
    exact p ▸ ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp e).symm
  have l := card_le_card t
  rw [card_erase_of_mem (mem_common.mpr ⟨a.symm,b.symm⟩)] at l
  exact_mod_cast (show (N y ∩ common G i j).card ≤ 1 by have := common_two h n; omega)

end Conway99.Correspondence
