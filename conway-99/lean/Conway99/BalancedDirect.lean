module

public import Conway99.BalancedRepresentatives

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

lemma match_forms_tests (h : G.IsSRGWith 99 14 1 2) : matchForms G ≤ squareTests G := by
  intro W w
  have z : P W = 0 := w.2
  obtain ⟨X,p,Y,q,_,rfl⟩ := match_form_iff.mp w
  obtain ⟨s,_,_,e⟩ := far_mode_iff.mp p
  obtain ⟨t,f⟩ := negative_iff_block.mp q.1
  refine ⟨s.sub t,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨U,u⟩
  change ((X - Y) * U).trace = 0
  obtain ⟨D,d,R,r,rfl⟩ := Submodule.mem_sup.mp u
  rw [Matrix.mul_add,trace_add,← sign_test h (show Opposed G D from d),z,Matrix.zero_mul,
    trace_zero,zero_add,Matrix.sub_mul,trace_sub,shift_orthogonal r s e (by norm_num),
    shift_orthogonal r t f (by norm_num),sub_zero]

lemma extended_square_tests (h : G.IsSRGWith 99 14 1 2) : extendedTests G ≤ squareTests G :=
  fun _ p => ⟨extended_tests_symm p,LinearMap.mem_ker.mpr
    (LinearMap.ext fun Y => orthogonal_tests h p Y.2)⟩

lemma positive_old_pair (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (t : Y ∈ tests G) : (X * Y).trace = 0 := by
  obtain ⟨_,⟨Z,z,rfl⟩,_,w,rfl⟩ := Submodule.mem_sup.mp t
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  have d := shift_total h X
  rw [positive_far_shift p,Matrix.smul_mul,trace_smul,smul_eq_mul] at d
  have u : (X * J).trace = 0 := by linarith
  obtain ⟨_,g,a,_⟩ := far_mode_iff.mp p
  rw [Matrix.mul_add,trace_add,← shift_pairing,positive_far_shift p,Matrix.smul_mul,
    trace_smul,vanishing_pair g a z,Matrix.mul_smul,trace_smul,u,smul_zero,smul_zero,add_zero]

theorem match_forms_disjoint (h : G.IsSRGWith 99 14 1 2) :
    tests G ⊓ matchForms G = ⊥ := by
  refine bot_unique ?_
  rintro W ⟨t,w⟩
  have d : W ∈ negativeTests G := by
    rw [← match_form_kernel]
    refine ⟨w,LinearMap.mem_ker.mpr ?_⟩
    obtain ⟨X,p,Y,q,_,rfl⟩ := match_form_iff.mp w
    have e := positive_old_pair h p t
    rw [Matrix.mul_sub,trace_sub,block_orthogonal p q.1,sub_zero] at e
    rw [first_part_apply p q.1]
    apply eq_zero_of_trace_squares
    rwa [(far_mode_iff.mp p).1.eq]
  exact (Submodule.mem_bot ℚ).mpr (negative_old h d t)

theorem match_forms_split (h : G.IsSRGWith 99 14 1 2) :
    tests G ⊔ matchForms G = squareTests G := by
  have a : tests G ≤ extendedTests G := le_sup_left
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le (le_trans a (extended_square_tests h)) (match_forms_tests h))
  have b := trace_complement_dim (square_symm (G := G)) le_rfl
  change Module.finrank ℚ (squareTests G) + _ = _ at b
  rw [sym_dimension h] at b
  have d := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [signs_dimension h,mixed_dimension h] at d
  have e := Submodule.finrank_sup_add_finrank_inf_eq (tests G) (matchForms G)
  rw [match_forms_disjoint h,finrank_bot,match_form_rank h] at e
  have t := tests_dimension h
  have f := period_rank h
  unfold squareSpace at f
  omega

lemma lift_forms_sum (h : G.IsSRGWith 99 14 1 2) :
    tests G ⊔ liftedForms G = extendedTests G := by
  have a : tests G ≤ extendedTests G := le_sup_left
  refine le_antisymm (sup_le a inf_le_right) ?_
  intro W p
  have z := extended_square_tests h p
  rw [← match_forms_split h] at z
  obtain ⟨X,t,Y,y,rfl⟩ := Submodule.mem_sup.mp z
  exact Submodule.mem_sup.mpr ⟨X,t,Y,⟨y,by simpa using (extendedTests G).sub_mem p (a t)⟩,rfl⟩

theorem lifted_form_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (liftedForms G) = Module.finrank ℚ (periodRadical G) := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq (tests G) (liftedForms G)
  have b : tests G ⊓ liftedForms G = ⊥ := by
    rw [liftedForms,← inf_assoc,match_forms_disjoint h,bot_inf_eq]
  rw [lift_forms_sum h,b,finrank_bot,extended_rank h] at a
  omega

theorem lifted_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (liftedMatches G) = Module.finrank ℚ (periodRadical G) := by
  have a := restrict_rank (liftedForms G) (firstPart G)
  have b : liftedForms G ⊓ LinearMap.ker (firstPart G) = ⊥ := by
    rw [liftedForms,inf_right_comm,match_form_kernel,negative_disjoint h]
  rw [b,finrank_bot,add_zero,lifted_form_rank h] at a
  exact a

theorem lifted_matching (h : G.IsSRGWith 99 14 1 2) :
    liftedMatches G ≤ matchingSpace G := by
  rw [← match_form_image h]
  exact Submodule.map_mono inf_le_left

lemma lifted_iff : X ∈ liftedMatches G ↔ X ∈ farMode G 3 ∧
    ∃ Y ∈ tracelessNegative G, P X = P Y ∧ X - Y ∈ extendedTests G := by
  constructor
  · rintro ⟨W,⟨w,t⟩,rfl⟩
    obtain ⟨X,p,Y,q,d,rfl⟩ := match_form_iff.mp w
    rw [first_part_apply p q.1]
    exact ⟨p,Y,q,d,t⟩
  rintro ⟨p,Y,q,d,t⟩
  exact ⟨X-Y,⟨match_form_iff.mpr ⟨_,p,_,q,d,rfl⟩,t⟩,first_part_apply p q.1⟩

end Conway99.Correspondence
