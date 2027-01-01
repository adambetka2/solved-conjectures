module

public import Conway99.BalancedCancellation
public import Conway99.BalancedContact

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Z : Matrix V V ℚ} {T : Submodule ℚ (Matrix V V ℚ)}

local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G

def blockRemainder (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (T : Submodule ℚ (Matrix V V ℚ)) : Submodule ℚ (Matrix V V ℚ) :=
  (positiveBlock G ⊔ T) ⊓ LinearMap.ker (signProjection G)

lemma block_disjoint : positiveBlock G ⊓ negativeBlock G = ⊥ := by
  refine bot_unique fun X m => (Submodule.mem_bot ℚ).mpr ?_
  have a := (positive_iff_block.mp m.1).2
  have b := (negative_iff_block.mp m.2).2
  rw [a] at b
  have c : (7 : ℚ) • X = 0 := by
    have d : (3 : ℚ) • X - (-4 : ℚ) • X = 0 := by rw [b,sub_self]
    rw [← d]
    module
  exact (smul_eq_zero.mp c).resolve_left (by norm_num)

lemma block_symm (t : T ≤ negativeBlock G) : positiveBlock G ⊔ T ≤ symSpace V :=
  sup_le (fun _ m => (positive_iff_block.mp m).1) fun _ m => (negative_iff_block.mp (t m)).1

lemma block_dimension (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G) :
    finrank ℚ ↥(positiveBlock G ⊔ T) = 1485 + finrank ℚ T := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (positiveBlock G) T
  have b : positiveBlock G ⊓ T = ⊥ := bot_unique ((inf_le_inf le_rfl t).trans block_disjoint.le)
  rw [b,finrank_bot,positive_block_rank h] at a
  omega

lemma block_test_zero (t : T ≤ negativeBlock G) (x : X ∈ squareSpace G)
    (z : Z ∈ positiveBlock G ⊔ T) : (Z * X).trace = 0 := by
  obtain ⟨U,u,W,w,rfl⟩ := Submodule.mem_sup.mp z
  obtain ⟨a,b⟩ := positive_iff_block.mp u
  obtain ⟨c,d⟩ := negative_iff_block.mp (t w)
  rw [Matrix.add_mul,trace_add,shift_orthogonal x.2 a b (by norm_num),
    shift_orthogonal x.2 c d (by norm_num),add_zero]

theorem block_bound (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G) :
    finrank ℚ (squareSpace G) + finrank ℚ T ≤ 594 + finrank ℚ (blockRemainder G T) := by
  let B := positiveBlock G ⊔ T
  have i : B.map P ≤ signs G := by
    rintro _ ⟨Z,_,rfl⟩
    exact (sign_proj h).map_mem Z
  have a := trace_complement_dim i (show signs G ≤ symSpace V from fun _ p => p.symm)
  have b := restrict_rank B P
  have c : squareSpace G ≤ signs G ⊓ LinearMap.ker (pairing (B.map P)) := by
    intro X x
    refine ⟨x.1,LinearMap.mem_ker.mpr (LinearMap.ext ?_)⟩
    rintro ⟨_,Z,z,rfl⟩
    change (X * P Z).trace = 0
    rw [trace_mul_comm,sign_test h x.1]
    exact block_test_zero t x z
  have d := Submodule.finrank_mono c
  have e := block_dimension h t
  rw [signs_dimension h] at a
  change finrank ℚ ↥(B.map P) + finrank ℚ (blockRemainder G T) = finrank ℚ B at b
  change finrank ℚ B = _ at e
  omega

theorem single_block_bound (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) ≤ 594 + finrank ℚ (blockRemainder G ⊥) := by
  have a := block_bound h (show (⊥ : Submodule ℚ (Matrix V V ℚ)) ≤ negativeBlock G from bot_le)
  rwa [finrank_bot,add_zero] at a

lemma equal_projection_zero (h : G.IsSRGWith 99 14 1 2) (s : X.IsSymm)
    (e : ∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b) : P X = 0 := by
  ext i j
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨a,b,c⟩ := circuit_of_across h m
    rw [sign_circuit h _ c,s.apply i j,s.apply a b,e c,Matrix.zero_apply]
    ring
  rw [sign_apply,ite_eq_right m,Matrix.zero_apply]

theorem remainder_iff (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G) :
    X ∈ blockRemainder G T ↔ X ∈ positiveBlock G ⊔ T ∧
      ∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b := by
  refine ⟨fun p => ⟨p.1,fun _ _ _ _ => zero_projection_equal h (block_symm t p.1) p.2⟩,?_⟩
  exact fun p => ⟨p.1,equal_projection_zero h (block_symm t p.1) p.2⟩

theorem single_block_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ blockRemainder G ⊥ ↔ X.IsSymm ∧ X * A = (3 : ℚ) • X ∧
      ∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b := by
  rw [remainder_iff h bot_le,sup_bot_eq,positive_iff_block,and_assoc]

theorem projector_remainder (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G) :
    projE G ∈ blockRemainder G T := by
  refine (remainder_iff h t).mpr ⟨Submodule.mem_sup_left
    (positive_iff_block.mpr ⟨projE_transpose,projE_mul_adjMatrix h⟩),?_⟩
  have v {i j : V} (n : i ≠ j) (a : ¬ G.Adj i j) : projE G i j = -(2/77 : ℚ) := by
    simp only [projE,Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,
      _root_.SimpleGraph.adjMatrix_apply,ite_eq_right a,Matrix.one_apply_ne n,onesMatrix,
      Matrix.of_apply,smul_eq_mul]
    norm_num
  intro i a j b c
  rw [v c.1 (c.missing h),v c.2.1 (c.rot.missing h)]

theorem remainder_positive (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G) :
    1 ≤ finrank ℚ (blockRemainder G T) := by
  have n : projE G ≠ 0 := by
    intro z
    have a := trace_projE h
    rw [z,trace_zero] at a
    norm_num at a
  have a : ℚ ∙ projE G ≤ blockRemainder G T :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (projector_remainder h t)
  have b := Submodule.finrank_mono a
  rwa [finrank_span_singleton n] at b

theorem block_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + 990 =
      594 + finrank ℚ (blockRemainder G (negativeBlock G)) := by
  let B := positiveBlock G ⊔ negativeBlock G
  have i : B.map P ≤ signs G := by
    rintro _ ⟨Z,_,rfl⟩
    exact (sign_proj h).map_mem Z
  have a := trace_complement_dim i (show signs G ≤ symSpace V from fun _ p => p.symm)
  have b := restrict_rank B P
  have m : modeImage G ≤ B.map P := by
    refine sup_le (Submodule.map_mono ?_) (Submodule.map_mono le_sup_right)
    intro X p
    obtain ⟨s,_,_,e⟩ := far_mode_iff.mp p
    exact Submodule.mem_sup_left (positive_iff_block.mpr ⟨s,e⟩)
  have c : signs G ⊓ LinearMap.ker (pairing (B.map P)) ≤ squareSpace G := by
    rw [← mode_orthogonal h]
    refine inf_le_inf le_rfl fun X p => LinearMap.mem_ker.mpr (LinearMap.ext ?_)
    rintro ⟨Y,y⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp p) ⟨Y,m y⟩
  have d := Submodule.finrank_mono c
  have e := block_dimension h (le_refl (negativeBlock G))
  have f := block_bound h (le_refl (negativeBlock G))
  rw [negative_block_rank h] at e f
  rw [signs_dimension h] at a
  change finrank ℚ ↥(B.map P) + finrank ℚ (blockRemainder G (negativeBlock G)) = finrank ℚ B at b
  change finrank ℚ B = _ at e
  omega

theorem block_complete (h : G.IsSRGWith 99 14 1 2) (M : ℕ) :
    finrank ℚ (squareSpace G) ≤ M ↔ ∃ T ≤ negativeBlock G,
      594 + finrank ℚ (blockRemainder G T) ≤ M + finrank ℚ T := by
  constructor
  · intro m
    refine ⟨negativeBlock G,le_rfl,?_⟩
    have a := block_exact h
    rw [negative_block_rank h]
    omega
  rintro ⟨T,t,m⟩
  have a := block_bound h t
  omega

theorem block_reach (h : G.IsSRGWith 99 14 1 2) (t : T ≤ negativeBlock G)
    (d : 145 ≤ finrank ℚ T) (r : finrank ℚ (blockRemainder G T) ≤ 1) :
    finrank ℚ (squareSpace G) ≤ 450 := by
  have a := block_bound h t
  omega

end Conway99.Correspondence
