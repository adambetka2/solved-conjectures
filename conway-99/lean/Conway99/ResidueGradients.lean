module

public import Conway99.ResidueSpan
public import Conway99.ChangeLaw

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
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

lemma residue_adj_square (h : G.IsSRGWith 99 14 1 2) :
    A₇ * A₇ = (12 : 𝔽) • (1 : Matrix V V 𝔽) +
      (2 : 𝔽) • Matrix.of (fun _ _ : V => (1 : 𝔽)) - A₇ := by
  let f := Int.castRingHom 𝔽
  have a : f.mapMatrix (Matrix.of (Rigidity.edge G)) = A₇ := by
    ext i j
    simp [f,_root_.SimpleGraph.adjMatrix_apply,Rigidity.edge]
  have b : f.mapMatrix (constantMatrix V) = Matrix.of (fun _ _ : V => (1 : 𝔽)) := by
    ext i j
    simp [constantMatrix]
  rw [← a,← map_mul,Transport.adj_square h,map_sub,map_add,map_nsmul,map_nsmul,map_one,b]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]

lemma residue_adj_double (h : G.IsSRGWith 99 14 1 2) (z : V → 𝔽) (i : V) :
    (A₇ *ᵥ (A₇ *ᵥ z)) i = 12 * z i + 2 * ∑ j, z j - (A₇ *ᵥ z) i := by
  rw [Matrix.mulVec_mulVec,residue_adj_square h,Matrix.sub_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp [Matrix.mulVec,dotProduct]

theorem residue_adj_constant (h : G.IsSRGWith 99 14 1 2) {z : V → 𝔽}
    (p : A₇ *ᵥ z = 0) (i : V) : z i = ∑ j, z j := by
  have t := residue_adj_double h z i
  rw [p,Matrix.mulVec_zero,Pi.zero_apply] at t
  have e : (7 : 𝔽) = 0 := by decide
  linear_combination -3 * t - (5 * z i + ∑ j, z j) * e

def residueGradient (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (z : V → 𝔽) :
    Matrix V V 𝔽 := Matrix.of fun i j => if G.Adj i j then z i - z j else 0

def residueChange (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V 𝔽) :
    Matrix V V 𝔽 := G.adjMatrix 𝔽 * W - W * G.adjMatrix 𝔽

omit [DecidableEq V] [Fintype V] in
lemma residue_gradient_skew (z : V → 𝔽) : (residueGradient G z)ᵀ = -residueGradient G z := by
  ext i j
  by_cases a : G.Adj i j <;> simp [residueGradient,a,G.adj_comm j i]

omit [DecidableEq V] in
lemma residue_gradient_load (h : G.IsSRGWith 99 14 1 2) (z : V → 𝔽) (i : V) :
    ∑ j, residueGradient G z i j = -(A₇ *ᵥ z) i := by
  simp only [residueGradient,Matrix.of_apply,← sum_filter]
  rw [show univ.filter (G.Adj i) = G.neighborFinset i by ext; simp,
    sum_sub_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular,
    _root_.SimpleGraph.adjMatrix_mulVec_apply,nsmul_eq_mul,
    show ((14 : ℕ) : 𝔽) = 0 by decide,zero_mul,zero_sub]

omit [DecidableEq V] in
lemma residue_gradient_diag (h : G.IsSRGWith 99 14 1 2) (z : V → 𝔽) (i : V) :
    residueChange G (residueGradient G z) i i = 2 * (A₇ *ᵥ z) i := by
  rw [residueChange,Matrix.sub_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply]
  have a : ∑ j ∈ G.neighborFinset i, residueGradient G z i j = -(A₇ *ᵥ z) i := by
    rw [← residue_gradient_load h]
    refine sum_subset (subset_univ _) ?_
    intro j _ n
    exact ite_eq_right (fun e => n ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e))
  have b : ∑ j ∈ G.neighborFinset i, residueGradient G z j i = (A₇ *ᵥ z) i := by
    rw [← neg_neg ((A₇ *ᵥ z) i),← a,← sum_neg_distrib]
    exact sum_congr rfl fun j _ =>
      congrArg (fun M => M i j) (residue_gradient_skew (G := G) z)
  rw [a,b]
  ring

theorem residue_gradient_vanish (h : G.IsSRGWith 99 14 1 2) {z : V → 𝔽}
    (p : residueChange G (residueGradient G z) ∈ T₇) :
    residueGradient G z = 0 ∧ residueChange G (residueGradient G z) = 0 := by
  have a : A₇ *ᵥ z = 0 := by
    funext i
    have d := (residue_law h p).diagonal h i
    rw [residue_gradient_diag h] at d
    exact (mul_eq_zero.mp d).resolve_left (by decide)
  have f : residueGradient G z = 0 := by
    ext i j
    rw [residueGradient,Matrix.of_apply,residue_adj_constant h a i,
      residue_adj_constant h a j,sub_self,ite_self,Matrix.zero_apply]
  exact ⟨f,by simp [f,residueChange]⟩

end Conway99.Correspondence
