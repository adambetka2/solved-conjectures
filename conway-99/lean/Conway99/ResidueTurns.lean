module

public import Conway99.ResidueProducts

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

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

variable {W : Matrix V V 𝔽}

omit [DecidableEq V] in
lemma residue_dots_left (Z X : Matrix V V 𝔽) :
    (∑ i, ∑ j, (A₇ * Z) i j * X i j) = ∑ i, ∑ j, Z i j * (A₇ * X) i j := by
  rw [sum_comm,sum_comm (f := fun i j => Z i j * (A₇ * X) i j)]
  refine sum_congr rfl fun j _ => ?_
  change (A₇ *ᵥ Z.col j) ⬝ᵥ X.col j = Z.col j ⬝ᵥ (A₇ *ᵥ X.col j)
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,residue_adj_transpose,
    dotProduct_comm]

omit [DecidableEq V] in
lemma residue_dots_right (Z X : Matrix V V 𝔽) :
    (∑ i, ∑ j, (Z * A₇) i j * X i j) = ∑ i, ∑ j, Z i j * (X * A₇) i j := by
  have t := residue_dots_left (G := G) Zᵀ Xᵀ
  have ds (M : Matrix V V 𝔽) : A₇ * Mᵀ = (M * A₇)ᵀ := by
    rw [transpose_mul,residue_adj_transpose]
  rw [ds,ds] at t
  rw [sum_comm,sum_comm (f := fun i j => Z i j * (X * A₇) i j)]
  exact t

omit [DecidableEq V] in
lemma residue_dots_change (Z X : Matrix V V 𝔽) :
    (∑ i, ∑ j, residueChange G Z i j * X i j) = ∑ i, ∑ j, Z i j * residueChange G X i j := by
  simp only [residueChange,Matrix.sub_apply,sub_mul,mul_sub,sum_sub_distrib,
    residue_dots_left,residue_dots_right]

lemma residue_edge_read (h : G.IsSRGWith 99 14 1 2)
    (b : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) : residueRead G (residueChange G W) = 0 := by
  apply LinearMap.ext
  intro z
  change (∑ i, ∑ j, residueChange G W i j * residueMatrix G z i j) = 0
  rw [residue_dots_change]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases a : G.Adj i j
  · rw [residueChange,Matrix.sub_apply,(residue_equal h z).adjacent h a,sub_self,mul_zero]
  rw [b a,zero_mul]

omit [DecidableEq V] in
lemma residue_skew_load (s : Wᵀ = -W) (b : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) (i : V) :
    residueChange G W i i = -2 * residueLoad W i := by
  have a : ∑ j ∈ G.neighborFinset i, W i j = residueLoad W i := by
    refine sum_subset (subset_univ _) ?_
    intro j _ n
    exact b (fun e => n ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e))
  have d : ∑ j ∈ G.neighborFinset i, W j i = -residueLoad W i := by
    rw [← a,← sum_neg_distrib]
    exact sum_congr rfl fun j _ => congrArg (fun M => M i j) s
  rw [residueChange,Matrix.sub_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,d,a]
  ring

theorem residue_turn_iff (h : G.IsSRGWith 99 14 1 2) (s : Wᵀ = -W)
    (b : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0) :
    residueChange G W ∈ T₇ ↔ residueLoad W = 0 ∧ S₇ * W * S₇ = 0 := by
  constructor
  · intro p
    have c : residueLoad W = 0 := by
      funext i
      have t := (residue_law h p).diagonal h i
      rw [residue_skew_load s b] at t
      exact (mul_eq_zero.mp t).resolve_left (by decide)
    exact ⟨c,(residue_turn_forms h s c).mp p.1⟩
  rintro ⟨c,d⟩
  exact ⟨(residue_turn_forms h s c).mpr d,LinearMap.mem_ker.mpr (residue_edge_read h b)⟩

end Conway99.Correspondence
