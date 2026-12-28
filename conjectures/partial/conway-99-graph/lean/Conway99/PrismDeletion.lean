module

public import Conway99.ExteriorRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma seidel_sum (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ y, seidel G x y = 0 := by
  simp only [seidel,of_apply,sum_sub_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),
    ← mul_sum,← Int.cast_sum,degree h,sum_const,card_univ,h.card]
  rw [nsmul_eq_mul,mul_one]; decide

lemma seidel_square (h : G.IsSRGWith 99 14 1 2) : seidel G * seidel G = 0 := by
  ext x y
  have k := congrArg (fun M => M x y) (scaled h)
  simp only [Matrix.mul_apply,incidence_product h,Matrix.smul_apply,smul_eq_mul] at k
  have s : ∑ z, seidel G z y = 0 := by
    rw [sum_congr rfl fun z _ => show seidel G z y = seidel G y z from
      congrFun (congrFun (seidel_symm G) y) z,seidel_sum h]
  rw [Matrix.mul_apply,Matrix.zero_apply]
  simp_rw [show ∀ z, seidel G x z = (if x = z then 1 else 0) +
      2 * (edge G x z : ZMod 7) - 1 from fun _ => rfl,
    sub_mul,add_mul,ite_mul,one_mul,zero_mul,mul_assoc]
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),← mul_sum,k,s]
  have hz : (7 : ZMod 7) = 0 := by decide
  linear_combination (seidel G x y) * hz

theorem gram_square (h : G.IsSRGWith 99 14 1 2) : gram G * gram G = 0 := by
  let B := incidence G
  let S := seidel G
  calc
    _ = B * (S * ((Bᵀ * B) * S)) * Bᵀ := by simp only [gram,B,S,Matrix.mul_assoc]
    _ = 0 := by
      dsimp only [B,S]
      rw [scaled h,Matrix.mul_smul,seidel_square h,smul_zero,Matrix.mul_zero,Matrix.zero_mul]

abbrev Rest (L : Lines G) := {M : Lines G // gram G L M ≠ 4}
abbrev Partners (L : Lines G) := {M : Lines G // gram G L M = 4}

def residual (L : Lines G) : Matrix (Rest L) (Rest L) (ZMod 7) :=
  (gram G).submatrix Subtype.val Subtype.val

lemma keep_rest (h : G.IsSRGWith 99 14 1 2) {L M : Lines G} (k : keep G L.val M) :
    gram G L M ≠ 4 := by
  obtain ⟨x,m,_,z⟩ := k
  intro t
  have := base_hit h (bases_swap ((prism_iff h L M).mp t)) m
  omega

theorem residual_rank (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L).rank = (seidel G).rank := by
  let f : Exterior G L.val → Rest L := fun M => ⟨M.val,keep_rest h M.property⟩
  have lo := rank_submatrix_le (residual L) f f
  have hi := rank_submatrix_le (gram G) (fun M : Rest L => M.val) (fun M : Rest L => M.val)
  rw [rank_eq h] at hi
  refine le_antisymm hi ?_
  rw [← exterior_rank h (show L.val.card ≤ 3 from (triangle L).card_eq.le)]
  exact lo

theorem square_rank (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L ^ 2).rank ≤ Fintype.card (Partners L) := by
  let X : Matrix (Rest L) (Partners L) (ZMod 7) := (gram G).submatrix Subtype.val Subtype.val
  let Y : Matrix (Partners L) (Rest L) (ZMod 7) := (gram G).submatrix Subtype.val Subtype.val
  have e : residual L ^ 2 = X * -Y := by
    rw [pow_two, Matrix.mul_neg,eq_neg_iff_add_eq_zero]
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.zero_apply,add_comm]
    have k := Fintype.sum_subtype_add_sum_subtype (fun M => gram G L M = 4)
      (fun M => gram G i.val M * gram G M j.val)
    exact k.trans (by rw [← Matrix.mul_apply,gram_square h,Matrix.zero_apply])
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem square_budget (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, (residual L ^ 2).rank ≤ 2 * (prismPairs G).card := by
  refine (sum_le_sum fun L _ => square_rank h L).trans ?_
  rw [← four_count h,fours,card_filter,Fintype.sum_prod_type]
  apply le_of_eq
  refine sum_congr rfl fun L _ => ?_
  rw [← card_filter]
  exact Fintype.card_subtype _

lemma line_lower (h : G.IsSRGWith 99 14 1 2) : 231 ≤ Fintype.card (Lines G) := by
  let f (x y : V) (L : Lines G) := if x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y then (1 : ℤ) else 0
  have b (x y : V) : edge G x y ≤ ∑ L : Lines G, f x y L := by
    have nonneg (L : Lines G) (_ : L ∈ univ) : 0 ≤ f x y L := by unfold f; split <;> norm_num
    by_cases xy : G.Adj x y
    · obtain ⟨z,xz,yz⟩ := Diagonal.triangle h xy
      let L : Lines G := ⟨{x,y,z},SimpleGraph.mem_cliqueFinset_iff.mpr
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩)⟩
      exact le_trans (show edge G x y ≤ f x y L by simp [edge,xy,f,L,xy.ne])
        (single_le_sum nonneg (mem_univ L))
    · rw [edge,ite_eq_right xy]
      exact sum_nonneg nonneg
  have t (L : Lines G) : ∑ x, ∑ y, f x y L = 6 := by
    have r (x : V) : ∑ y, f x y L = if x ∈ L.val then 2 else 0 := by
      by_cases m : x ∈ L.val
      · have d : univ.filter (fun y => x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y) = L.val.erase x := by
          ext y
          simp [m,ne_comm,and_comm]
        rw [ite_eq_left m]
        unfold f
        rw [sum_boole,d,card_erase_of_mem m,(triangle L).card_eq]
        norm_num
      · simp [f,m]
    simp_rw [r,← sum_filter]
    simp [(triangle L).card_eq]
  have z := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => b x y
  simp_rw [degree h, sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Lines G)))] at z
  simp only [t,sum_const,card_univ,h.card,nsmul_eq_mul] at z
  omega

noncomputable def lowRoots (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun L : Lines G => (residual L ^ 2).rank ≤ 7

theorem many_roots (h : G.IsSRGWith 99 14 1 2) :
    2772 + (uncovered G).card ≤ 156 * (lowRoots G).card := by
  have b (L : Lines G) : 8 ≤ (residual L ^ 2).rank +
      (if (residual L ^ 2).rank ≤ 7 then 8 else 0) := by
    split <;> omega
  have z := sum_le_sum (s := univ) fun L _ => b L
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul] at z
  have := line_lower h
  have := square_budget h
  have := prism_uncovered_bound h
  unfold lowRoots
  omega

theorem small_square (h : G.IsSRGWith 99 14 1 2) :
    ∃ L : Lines G, (residual L).rank = (seidel G).rank ∧ (residual L ^ 2).rank ≤ 7 := by
  have := many_roots h
  obtain ⟨L,m⟩ := card_pos.mp (show 0 < (lowRoots G).card by omega)
  exact ⟨L,residual_rank h L,(mem_filter.mp m).2⟩

end Conway99.PrismRank
