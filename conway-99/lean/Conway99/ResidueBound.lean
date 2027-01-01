module

public import Conway99.ResidueLattice
public import Conway99.ResidueEdges

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽

omit [DecidableEq V] in
lemma residue_adj_sum (h : G.IsSRGWith 99 14 1 2) (u : V → 𝔽) : ∑ i, (A₇ *ᵥ u) i = 0 := by
  simp only [Matrix.mulVec,dotProduct]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have e : (∑ i, G.adjMatrix 𝔽 i j) = 0 := by
    have d : (∑ i, G.adjMatrix 𝔽 i j) = (G.adjMatrix 𝔽 *ᵥ (fun _ => 1)) j := by
      simp [Matrix.mulVec,dotProduct,_root_.SimpleGraph.adjMatrix_apply,G.adj_comm]
    rw [d,_root_.SimpleGraph.adjMatrix_mulVec_apply,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
    decide
  rw [← sum_mul,e,zero_mul]

lemma residue_seidel_apply (u : V → 𝔽) (i : V) :
    (S₇ *ᵥ u) i = u i + 2 * (A₇ *ᵥ u) i - ∑ j, u j := by
  simp only [Matrix.mulVec,dotProduct,PrismRank.seidel,Matrix.of_apply,Rigidity.edge,
    _root_.SimpleGraph.adjMatrix_apply,Int.cast_ite,Int.cast_one,Int.cast_zero,sub_mul,add_mul,
    one_mul,ite_mul,zero_mul,sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    mul_assoc,mul_sum]

omit [DecidableEq V] in
lemma residue_centered (h : G.IsSRGWith 99 14 1 2) {u : V → 𝔽}
    (e : A₇ *ᵥ u = (3 : 𝔽) • u) : ∑ i, u i = 0 := by
  have t := residue_adj_sum h u
  rw [e] at t
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at t
  exact (mul_eq_zero.mp t).resolve_left (by decide)

omit [DecidableEq V] in
lemma residue_overlap_shift {u : V → 𝔽} (a : u ∈ residueOverlap G) :
    ∃ z : V → 𝔽, A₇ *ᵥ z = (3 : 𝔽) • z + u := by
  obtain ⟨⟨e,m,q⟩,⟨f,n,r⟩⟩ := a
  have c (i : V) : (7 : ℤ) ∣ e i - f i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 7).mp ((r i).trans (q i).symm)
  choose w hw using c
  have ew : e = f + (7 : ℤ) • w := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith [hw i]
  have s := residue_integer_equation (G := G) (z := e) (b := 3) (by simpa [eigenspaceE] using m)
  have t := residue_integer_equation (G := G) (z := f) (b := -4) (by simpa [eigenspaceF] using n)
  rw [ew,Matrix.mulVec_add,Matrix.mulVec_smul,t] at s
  refine ⟨fun i => (w i : 𝔽),?_⟩
  funext i
  have b : (G.adjMatrix ℤ *ᵥ w) i = 3 * w i + f i := by
    have l := congrFun s i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at l
    linarith
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply] at b
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← r]
  exact_mod_cast congrArg (Int.cast : ℤ → 𝔽) b

theorem residue_overlap_le (h : G.IsSRGWith 99 14 1 2) :
    residueOverlap G ≤ LinearMap.range (S₇).mulVecLin := by
  intro u a
  obtain ⟨z,e⟩ := residue_overlap_shift a
  have f := residue_centered h (residue_plus_three a.1)
  have g : ∑ i, z i = 0 := by
    have t := residue_adj_sum h z
    rw [e] at t
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,f,add_zero] at t
    exact (mul_eq_zero.mp t).resolve_left (by decide)
  refine ⟨(4 : 𝔽) • z,?_⟩
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_smul]
  funext i
  rw [Pi.smul_apply,smul_eq_mul,residue_seidel_apply,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,g]
  have t : (7 : 𝔽) = 0 := by decide
  linear_combination (4 * z i + u i) * t

theorem residue_overlap_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (residueOverlap G) ≤ 42 := by
  have t := Submodule.finrank_mono (residue_overlap_le h)
  rw [Matrix.finrank_range_mulVecLin] at t
  exact t.trans (residue_seidel_bound h)

theorem residue_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 497 + finrank 𝔽 T₇ := by
  have t := residue_rank h
  have b := Nat.choose_le_choose 2 (residue_overlap_bound h)
  rw [Nat.choose_two_right 42] at b
  omega

theorem residue_limit (h : G.IsSRGWith 99 14 1 2) (t : finrank 𝔽 T₇ ≤ 53) :
    finrank ℚ (squareSpace G) ≤ 550 := residue_target h (residue_overlap_bound h) t

end Conway99.Correspondence
