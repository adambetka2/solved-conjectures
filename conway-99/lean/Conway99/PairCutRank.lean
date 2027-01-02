module

public import Conway99.PairCutExtensions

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

lemma pairCut_probe_range (h : G.IsSRGWith 99 14 1 2) :
    (E₀).map (pairCutProbe G) ≤ circulating G := by
  rintro _ ⟨X,p,rfl⟩
  have m : X ∈ mixed G := p.2
  have x : X ∈ LinearMap.range (residueExtension G) := by rw [pairCut_extension_eq h]; exact p
  have d := (residue_extension_law h x).2.1
  have w : pairCutProbe G X ∈ skewEdges G := skew_proj.map_mem (C₀ X)
  refine ⟨w,LinearMap.mem_ker.mpr ?_⟩
  ext i
  have e : loads V (pairCutProbe G X) i = (C₀ X * A) i i := by
    rw [loads_apply,Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    by_cases g : G.Adj i j
    · rw [pairCut_commute_edge m.1 g,_root_.SimpleGraph.adjMatrix_apply,
        ite_eq_left g.symm,mul_one]
    rw [w.2 g,_root_.SimpleGraph.adjMatrix_apply,
      ite_eq_right (show ¬ G.Adj j i from fun f => g f.symm),mul_zero]
  have z : (C₀ X * R) i i = 0 := by
    rw [pairCut_mixed_eq m,Matrix.neg_mul,
      pairCut_frame_twice h ((pairCut_center _).mpr (shift_centered h m.2)),
      Matrix.neg_apply,Matrix.smul_apply,d,smul_zero,neg_zero]
  have a : C₀ X i i = 0 := by
    rw [pairCut_mixed_eq m,Matrix.neg_apply,pairCut_mixed_diag m,neg_zero]
  unfold pairCutFrame at z
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_apply,a,Matrix.smul_apply,
    smul_eq_mul] at z
  rw [e,Pi.zero_apply]
  linarith

omit [DecidableEq V] in
lemma pairCut_bracket_pair (X W : Matrix V V ℚ) :
    H (C₀ X) W = H X (C₀ W) := by
  have a := pairCut_pair_left A X W
  have b := pairCut_pair_right A X W
  rw [TriangleForest.adjMatrix_transpose] at a b
  rw [commutator_apply,commutator_apply]
  unfold pairCutPair at *
  simp only [Matrix.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  rw [a,b]

lemma pairCut_probe_faithful (h : G.IsSRGWith 99 14 1 2) (w : W ∈ skewEdges G)
    (t : pairCutProbe G (C₀ W) = 0) : W = 0 := by
  apply skew_commuting_zero h w
  apply pairCut_faithful
  rw [← pairCut_bracket_pair (G := G)]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases e : G.Adj i j
  · rw [(pairCut_probe_zero (commutator_symm w)).mp t e,zero_mul]
  rw [w.2 e,mul_zero]

lemma pairCut_bracket_mem (h : G.IsSRGWith 99 14 1 2) (w : W ∈ circulating G) :
    C₀ W ∈ E₀ := by
  have z : W * J = 0 := (pairCut_center _).mp w.2
  have b : boundary G W ∈ signs G := boundary_signs h _
  exact ⟨Submodule.mem_sup.mpr ⟨_,b,_,boundary_close h w.1,add_sub_cancel _ _⟩,
    commutator_symm w.1,commutator_shift h w.1 z⟩

theorem pairCut_probe_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ ((E₀).map (pairCutProbe G)) = 595 := by
  let T := (pairCutProbe G).comp (C₀)
  have f : Function.Injective (T.domRestrict (circulating G)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro W p
    exact Subtype.ext (pairCut_probe_faithful h W.property.1 p)
  have e := LinearMap.finrank_range_of_inj f
  rw [LinearMap.range_domRestrict,circulating_rank h] at e
  have z : (circulating G).map T ≤ (E₀).map (pairCutProbe G) := by
    rintro _ ⟨W,w,rfl⟩
    exact ⟨C₀ W,pairCut_bracket_mem h w,rfl⟩
  have v := Submodule.finrank_mono (pairCut_probe_range h)
  rw [circulating_rank h] at v
  exact le_antisymm v (e ▸ Submodule.finrank_mono z)

theorem pairCut_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (pairCutFiber G 33) + 231 = finrank ℚ (squareSpace G) := by
  have t := restrict_rank (E₀) (pairCutProbe G)
  rw [pairCut_probe_rank h,← pairCut_positive_eq h,dual_dimension h,dual_square_identity h] at t
  omega

theorem pairCut_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ finrank ℚ (squareSpace G) ↔ 219 ≤ finrank ℚ (pairCutFiber G 33)) ∧
    (finrank ℚ (squareSpace G) ≤ 550 ↔ finrank ℚ (pairCutFiber G 33) ≤ 319) := by
  have a := pairCut_dimension h
  omega

theorem pairCut_upper (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 231 + finrank ℚ (pairCutEigen G 33) := by
  have a := pairCut_dimension h
  have b := Submodule.finrank_mono (pairCut_fiber_le (G := G) 33)
  omega

end Conway99.Correspondence
