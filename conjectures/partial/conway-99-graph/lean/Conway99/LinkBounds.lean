module

public import Conway99.LinkOverlap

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

lemma row_self (h : G.IsSRGWith 99 14 1 2) (x y i : V) :
    ∑ j ∈ N x, ((Λ x y * A) i j)^2 ≤ (S x y i).card := by
  rw [link_row_square]
  refine (sum_le_sum (s := S x y i) fun a k => sum_le_sum (s := S x y i)
    fun b t => link_diagonal_cap h (link_last k) (link_last t)).trans ?_
  simp only [sum_ite_eq]
  rw [sum_ite_mem _ _ (fun _ => (1 : ℚ)), inter_self, sum_const,nsmul_eq_mul,mul_one]

lemma row_opposite (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) (i : V) :
    ∑ j ∈ N y, ((Λ x y * A) i j)^2 ≤ ((S x y i).card : ℚ)^2 + (S x y i).card := by
  rw [link_row_square]
  refine (sum_le_sum (s := S x y i) fun a k => sum_le_sum (s := S x y i)
    fun b t => link_opposite_cap h m (link_last k) (link_last t)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq]
  rw [sum_ite_mem _ _ (fun _ => (1 : ℚ)),inter_self,sum_const,nsmul_eq_mul,mul_one,sq]

lemma row_self_adj (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ∑ i ∈ N x, ∑ j ∈ N x, ((Λ x y * A) i j)^2 ≤ 24 := by
  refine (sum_le_sum (s := N x) fun i _ => row_self h x y i).trans ?_
  rw [← Nat.cast_sum,link_mass h m]
  norm_num

lemma row_opposite_adj (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    ∑ i ∈ N x, ∑ j ∈ N y, ((Λ x y * A) i j)^2 ≤ 68 := by
  refine (sum_le_sum (s := N x) fun i _ => row_opposite h m i).trans ?_
  rw [sum_add_distrib,← Nat.cast_sum,link_mass h m]
  norm_num
  linarith only [link_score h m]

omit [Fintype V] in
lemma row_simple (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) :
    ∑ j ∈ R, ∑ a ∈ R, G.adjMatrix ℚ a j ≤ (R.card : ℚ)^2 - R.card := by
  have t (j a : V) : G.adjMatrix ℚ a j ≤ 1 - if j = a then 1 else 0 := by
    split
    next n => subst a; simp
    rw [sub_zero]
    exact (adj_zero_one _ _ _).2
  refine (sum_le_sum (s := R) fun j _ => sum_le_sum (s := R) fun a _ => t j a).trans ?_
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq]
  rw [sum_ite_mem _ _ (fun _ => (1 : ℚ)),inter_self,sum_const,nsmul_eq_mul,mul_one,sq]

lemma link_self (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    overlap G (Λ x y) (Λ x y) ≤ 44 := by
  have b := row_self_adj h m
  have t := link_square_bound x y x y 24 b b
  have f := sum_le_sum (s := N x) fun i _ => row_simple G (S x y i)
  rw [sum_sub_distrib,← Nat.cast_sum,link_mass h m] at f
  norm_num only [Nat.cast_ofNat] at f
  rw [overlap,Matrix.mul_add,Matrix.mul_one,trace_add,link_overlap_linear, common,inter_self]
  linarith only [t,f,link_score h m]

lemma link_opposite (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    overlap G (Λ x y) (Λ y x) ≤ 70 := by
  have t := link_square_bound x y y x 68 (row_opposite_adj h m)
    (row_opposite_adj h (Diagonal.reverse m))
  have b (i : V) (w : i ∈ common G x y) :
      ∑ j ∈ S y x i, ∑ a ∈ S x y i, A a j ≤ 1 := by
    obtain ⟨p,q⟩ := mem_common.mp w
    refine (sum_le_sum (s := S y x i) fun j _ => sum_le_sum (s := S x y i) fun a _ =>
      (adj_zero_one G a j).2).trans ?_
    rw [sum_const,sum_const,link_parent_degree h m p q,
      link_parent_degree h (Diagonal.reverse m) q p,one_smul, one_smul]
  have v := sum_le_sum b
  rw [sum_const,two h m] at v
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at v
  rw [overlap,Matrix.mul_add,Matrix.mul_one,trace_add,link_overlap_linear]
  linarith only [t,v]

end Conway99.Correspondence
