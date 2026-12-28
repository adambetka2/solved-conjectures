module

public import Conway99.PrismBounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev Lines (G : SimpleGraph V) [DecidableRel G.Adj] := ↥(G.cliqueFinset 3)

def incidence (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix (Lines G) V (ZMod 7) :=
  Matrix.of fun L x => if x ∈ L.val then 1 else 0

def seidel (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 7) :=
  Matrix.of fun x y => (if x = y then 1 else 0) + 2 * (edge G x y : ZMod 7) - 1

def gram (G : SimpleGraph V) [DecidableRel G.Adj] :=
  incidence G * seidel G * (incidence G)ᵀ

lemma triangle (L : Lines G) : G.IsNClique 3 L.val :=
  SimpleGraph.mem_cliqueFinset_iff.mp L.property

lemma off_diag (h : G.IsSRGWith 99 14 1 2) {x y : V} (ne : x ≠ y) :
    ((incidence G)ᵀ * incidence G) x y = (edge G x y : ZMod 7) := by
  rw [Matrix.mul_apply]
  by_cases a : G.Adj x y
  · obtain ⟨z,hz⟩ := card_eq_one.mp (one h a)
    obtain ⟨xz,yz⟩ := mem_common.mp (show z ∈ common G x y by simp [hz])
    let L : Lines G := ⟨{x,y,z},SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,xz,yz⟩)⟩
    rw [sum_eq_single L]
    · simp [incidence,L,edge,a]
    · intro M _ m
      by_cases p : x ∈ M.val
      · have q : y ∉ M.val := by
          intro q
          obtain ⟨u,xu,yu,E⟩ := line_triple (triangle M) p q ne
          have e := unique h a xu yu xz yz
          exact m (Subtype.ext (by rw [E,e]))
        simp [incidence,q]
      · simp [incidence,p]
    · simp
  · rw [edge,ite_eq_right a,Int.cast_zero]
    apply sum_eq_zero
    intro L _
    by_cases p : x ∈ L.val
    · have q : y ∉ L.val := fun q => a ((triangle L).isClique p q ne)
      simp [incidence,q]
    · simp [incidence,p]

lemma incidence_total (L : Lines G) : ∑ y, incidence G L y = 3 := by
  simp only [incidence,of_apply,← sum_filter]
  rw [show univ.filter (fun y => y ∈ L.val) = L.val by ext; simp,
    sum_const,(triangle L).card_eq]
  norm_num

lemma incidence_product (h : G.IsSRGWith 99 14 1 2) (x y : V) :
    ((incidence G)ᵀ * incidence G) x y = (edge G x y : ZMod 7) := by
  by_cases e : x = y
  · subst y
    let B := incidence G
    have d : ∑ y, (Bᵀ * B) x y = 3 * (Bᵀ * B) x x := by
      simp only [Matrix.mul_apply,transpose_apply]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun L _ => ?_
      rw [← mul_sum,incidence_total]
      simp only [B,incidence,of_apply]
      split <;> ring
    have v : ∑ y, (Bᵀ * B) x y = (Bᵀ * B) x x := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      have k : ∑ y ∈ univ.erase x, (Bᵀ * B) x y = 0 := by
        rw [sum_congr rfl fun y m => off_diag h (mem_erase.mp m).1.symm,
          ← Int.cast_sum,sum_erase_eq_sub (mem_univ x),degree h]
        simp only [edge,ite_eq_right (G.loopless.irrefl x)]
        decide
      rw [k,add_zero]
    have z : (Bᵀ * B) x x = 0 := by
      apply (mul_eq_zero.mp (show (2 : ZMod 7) * (Bᵀ * B) x x = 0 by
        linear_combination v - d)).resolve_left (by decide)
    simpa [B,edge] using z
  · exact off_diag h e

lemma scaled (h : G.IsSRGWith 99 14 1 2) :
    ((incidence G)ᵀ * incidence G) * seidel G = (3 : ZMod 7) • seidel G := by
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul]
  simp only [Matrix.mul_apply,incidence_product h,seidel,of_apply]
  have k : ∑ z, (edge G x z : ZMod 7) * (edge G z y : ZMod 7) =
      (if x = y then 12 else 0) + 2 - (edge G x y : ZMod 7) := by
    simp_rw [← Int.cast_mul]
    rw [← Int.cast_sum, sum_congr rfl fun z _ => by rw [Rigidity.symm (G := G) x z],pair h]
    simp
  simp_rw [mul_sub,mul_add,mul_ite,mul_one,mul_zero,
    show ∀ a b : ZMod 7, a * (2 * b) = 2 * (a * b) by intros; ring]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,k,← Int.cast_sum,degree h,
    sum_ite_eq',ite_eq_left (mem_univ _)]
  have hz : (7 : ZMod 7) = 0 := by decide
  by_cases e : x = y
  · simp only [ite_eq_left e, Int.cast_ofNat]
    linear_combination (2 - (edge G x y : ZMod 7)) * hz
  · simp only [ite_eq_right e, Int.cast_ofNat]
    linear_combination (-1 - (edge G x y : ZMod 7)) * hz

omit [Fintype V] in
lemma seidel_symm (G : SimpleGraph V) [DecidableRel G.Adj] : (seidel G)ᵀ = seidel G := by
  ext x y
  simp [seidel,eq_comm,Rigidity.symm (G := G) y x]

theorem recover (h : G.IsSRGWith 99 14 1 2) :
    (incidence G)ᵀ * gram G * incidence G = (2 : ZMod 7) • seidel G := by
  have k := congrArg Matrix.transpose (scaled h)
  simp only [transpose_mul,transpose_transpose,transpose_smul,seidel_symm] at k
  rw [gram,← Matrix.mul_assoc,← Matrix.mul_assoc,scaled h,Matrix.mul_assoc,smul_mul,
    k,smul_smul,show (3 : ZMod 7) * 3 = 2 by decide]

theorem rank_eq (h : G.IsSRGWith 99 14 1 2) : (gram G).rank = (seidel G).rank := by
  apply le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  have b := (rank_mul_le_left ((incidence G)ᵀ * gram G) (incidence G)).trans
    (rank_mul_le_right _ _)
  rw [recover h,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (by decide : (2 : ZMod 7) ≠ 0))] at b
  exact b

lemma gram_sum (L M : Lines G) : gram G L M = ∑ x ∈ L.val, ∑ y ∈ M.val, seidel G x y := by
  simp only [gram,Matrix.mul_apply,transpose_apply,incidence,of_apply,ite_mul,one_mul,
    zero_mul,mul_ite,mul_one,mul_zero,← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  rw [sum_comm]

lemma row_sum (M : Lines G) (x : V) :
    ∑ y ∈ M.val, seidel G x y =
      (if x ∈ M.val then 1 else 0) + 2 * (hit G M.val x : ZMod 7) - 3 := by
  simp only [seidel,of_apply,sum_sub_distrib,sum_add_distrib,sum_ite_eq,← mul_sum,
    hit,Int.cast_sum,sum_const,(triangle M).card_eq]
  norm_num

lemma inside (M : Lines G) {x : V} (m : x ∈ M.val) : hit G M.val x = 2 := by
  rw [hit,← add_sum_erase _ _ m]
  have k : ∑ y ∈ M.val.erase x, edge G x y = ∑ _y ∈ M.val.erase x, (1 : ℤ) := by
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨n,q⟩ := mem_erase.mp hy
    exact ite_eq_left ((triangle M).isClique m q n.symm)
  rw [k,sum_const,card_erase_of_mem m,(triangle M).card_eq]
  simp [edge]

lemma diagonal (L : Lines G) : gram G L L = 6 := by
  rw [gram_sum]
  have a : ∑ x ∈ L.val, ∑ y ∈ L.val, seidel G x y = ∑ _x ∈ L.val, (2 : ZMod 7) := by
    refine sum_congr rfl fun x m => ?_
    rw [row_sum,ite_eq_left m,inside L m]
    decide
  rw [a,sum_const,(triangle L).card_eq]
  decide

lemma intersect (h : G.IsSRGWith 99 14 1 2) {L M : Lines G} (ne : L ≠ M)
    {x : V} (p : x ∈ L.val) (q : x ∈ M.val) : gram G L M = 0 := by
  rw [gram_sum,← add_sum_erase _ _ p,row_sum,ite_eq_left q,inside M q]
  have a : ∑ z ∈ L.val.erase x, ∑ y ∈ M.val, seidel G z y =
      ∑ _z ∈ L.val.erase x, (-1 : ZMod 7) := by
    refine sum_congr rfl fun z m => ?_
    obtain ⟨n,t⟩ := mem_erase.mp m
    have zx := (triangle L).isClique t p n
    have out : z ∉ M.val := by
      intro r
      obtain ⟨u,zu,xu,E⟩ := line_triple (triangle L) t p n
      obtain ⟨v,zv,xv,F⟩ := line_triple (triangle M) r q n
      exact ne (Subtype.ext (by rw [E,F,unique h zx zu xu zv xv]))
    have b := outsider h (triangle M) out
    have c := hit_pos.mpr (show ∃ y ∈ M.val, G.Adj z y from ⟨x,q,zx⟩)
    rw [row_sum,ite_eq_right out,show hit G M.val z = 1 by omega]
    decide
  rw [a,sum_const,card_erase_of_mem p,(triangle L).card_eq]
  decide

lemma separated {L M : Lines G} (d : Disjoint L.val M.val) :
    gram G L M = 2 * (mass G L.val M.val : ZMod 7) - 9 := by
  rw [gram_sum,sum_congr rfl fun x m => (row_sum M x).trans
    (by rw [ite_eq_right (disjoint_left.mp d m),zero_add] : _ = 2 * (hit G M.val x : ZMod 7) - 3)]
  rw [sum_sub_distrib,← mul_sum,sum_const,(triangle L).card_eq,mass,Int.cast_sum]
  norm_num

lemma mass_bound (h : G.IsSRGWith 99 14 1 2) {L M : Lines G}
    (d : Disjoint L.val M.val) : mass G L.val M.val ≤ 3 := by
  have b := sum_le_sum (s := L.val) fun _ p => outsider h (triangle M) (disjoint_left.mp d p)
  simpa [mass,(triangle L).card_eq] using b

theorem prism_iff (h : G.IsSRGWith 99 14 1 2) (L M : Lines G) :
    gram G L M = 4 ↔ (L.val,M.val) ∈ bases G := by
  rw [mem_bases,and_iff_right (triangle L),and_iff_right (triangle M)]
  by_cases d : Disjoint L.val M.val
  · rw [separated d,and_iff_right d]
    constructor
    · intro k
      have z : ((mass G L.val M.val : ℤ) : ZMod 7) = 3 := by
        have q : (7 : ZMod 7) = 0 := by decide
        linear_combination 4 * k + (7 - (mass G L.val M.val : ZMod 7)) * q
      have b := mass_bound h d
      have a := mass_nonneg (G := G) L.val M.val
      have e : (mass G L.val M.val).toNat = 3 := by
        have c : ((mass G L.val M.val).toNat : ZMod 7) = ((3 : ℕ) : ZMod 7) := by
          rw [← Int.cast_natCast,Int.toNat_of_nonneg a,z]
          norm_num
        have t := congrArg ZMod.val c
        rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)] at t
        exact t
      omega
    · intro k
      rw [k]
      decide
  · rw [iff_false_intro (not_and_of_not_left _ d),iff_false]
    by_cases ne : L = M
    · subst M
      rw [diagonal]
      decide
    obtain ⟨x,p,q⟩ := not_disjoint_iff.mp d
    rw [intersect h ne p q]
    decide

def fours (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun p : Lines G × Lines G => gram G p.1 p.2 = 4

theorem four_count (h : G.IsSRGWith 99 14 1 2) :
    (fours G).card = 2 * (prismPairs G).card := by
  rw [← bases_count]
  apply card_bij (fun p _ => (p.1.val,p.2.val))
  · exact fun p m => (prism_iff h _ _).mp (mem_filter.mp m).2
  · intro p _ q _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  · rintro ⟨L,M⟩ m
    obtain ⟨l,r,_⟩ := mem_bases.mp m
    exact ⟨(⟨L,SimpleGraph.mem_cliqueFinset_iff.mpr l⟩,⟨M,SimpleGraph.mem_cliqueFinset_iff.mpr r⟩),
      mem_filter.mpr ⟨mem_univ _,(prism_iff h _ _).mpr m⟩,rfl⟩

theorem four_bound (h : G.IsSRGWith 99 14 1 2) :
    39 * (fours G).card + 2 * (uncovered G).card ≤ 66528 := by
  rw [four_count h]
  have := prism_uncovered_bound h
  omega

end Conway99.PrismRank
