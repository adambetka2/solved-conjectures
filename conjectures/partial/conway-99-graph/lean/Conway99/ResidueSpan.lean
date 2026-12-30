module

public import Conway99.ResidueBound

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

def residueMerged (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  Module.End.eigenspace (G.adjMatrix 𝔽).mulVecLin 3

local notation "H₇" => residueMerged G

omit [DecidableEq V] in
lemma residue_merged_mem {u : V → 𝔽} : u ∈ H₇ ↔ A₇ *ᵥ u = (3 : 𝔽) • u :=
  Module.End.mem_eigenspace_iff

omit [DecidableEq V] in
lemma residue_sup_le : E₇ ⊔ F₇ ≤ H₇ :=
  sup_le (fun _ p => residue_merged_mem.mpr (residue_plus_three p))
    (fun _ p => residue_merged_mem.mpr (residue_minus_three p))

lemma residue_ker_lt (h : G.IsSRGWith 99 14 1 2) :
    H₇ < LinearMap.ker (S₇).mulVecLin := by
  refine lt_of_le_of_ne ?_ ?_
  · intro u a
    have e := residue_merged_mem.mp a
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
    funext i
    rw [residue_seidel_apply,e,Pi.smul_apply,smul_eq_mul,residue_centered h e,Pi.zero_apply]
    have s : (7 : 𝔽) = 0 := by decide
    linear_combination u i * s
  intro t
  let w : V → 𝔽 := fun _ => 1
  have b : ∑ i, w i = 1 := by
    rw [sum_const,card_univ,h.card,nsmul_eq_mul]
    decide
  have m : w ∈ H₇ := by
    rw [t,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    funext i
    rw [residue_seidel_apply,b,_root_.SimpleGraph.adjMatrix_mulVec_apply,sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular,Pi.zero_apply]
    change (1 : 𝔽) + 2 * (14 • (1 : 𝔽)) - 1 = 0
    decide
  exact one_ne_zero (b.symm.trans (residue_centered h (residue_merged_mem.mp m)))

theorem residue_dimensions (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 E₇ = 54 ∧ finrank 𝔽 F₇ = 44 ∧
    finrank 𝔽 (residueOverlap G) = (S₇).rank ∧ finrank 𝔽 H₇ + (S₇).rank = 98 ∧
    finrank 𝔽 ↥(E₇ ⊔ F₇) = finrank 𝔽 H₇ := by
  have a := Submodule.finrank_lt_finrank_of_lt (residue_ker_lt h)
  have b := Submodule.finrank_mono (residue_sup_le (G := G))
  have c := Submodule.finrank_mono (residue_overlap_le h)
  rw [Matrix.finrank_range_mulVecLin] at c
  have d := Submodule.finrank_sup_add_finrank_inf_eq E₇ F₇
  have e := LinearMap.finrank_range_add_finrank_ker (S₇).mulVecLin
  rw [Matrix.finrank_range_mulVecLin,finrank_pi,h.card] at e
  have f := residue_mode_lower h
  unfold residueOverlap at c ⊢
  omega

theorem residue_overlap_eq (h : G.IsSRGWith 99 14 1 2) :
    residueOverlap G = LinearMap.range (S₇).mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_le (residue_overlap_le h) ?_
  rw [Matrix.finrank_range_mulVecLin,(residue_dimensions h).2.2.1]

theorem residue_merged_eq (h : G.IsSRGWith 99 14 1 2) : E₇ ⊔ F₇ = H₇ :=
  Submodule.eq_of_le_of_finrank_le residue_sup_le (residue_dimensions h).2.2.2.2.ge

omit [DecidableEq V] in
lemma residue_column_mem (p : X ∈ P₇) (j : V) : (fun i => X i j) ∈ H₇ :=
  residue_merged_mem.mpr (residue_column p j)

end Conway99.Correspondence
