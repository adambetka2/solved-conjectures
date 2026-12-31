module

public import Conway99.EdgeStars
public import Conway99.BalancedPeriods
public import Conway99.DistantRank
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {a b d : G.Dart} {i j : V}

local notation "P" => _root_.SimpleGraph.adjMatrix ℚ (parallel G)
local notation "E" => flipSum G
local notation "A" => G.adjMatrix ℚ
local notation "M" => endSum G
local notation "J" => onesMatrix V

lemma fold_ends (N : Matrix V G.Dart ℚ) : foldTrace E (Mᵀ * N) = 2 * (N * Mᵀ).trace := by
  rw [foldTrace,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,flip_ends,Matrix.mul_smul,
    trace_smul,smul_eq_mul]

lemma fold_transpose (X : Matrix G.Dart G.Dart ℚ) : foldTrace E Xᵀ = foldTrace E X := by
  rw [foldTrace,foldTrace,← trace_transpose,transpose_mul,transpose_transpose,flip_transpose,
    trace_mul_comm]

noncomputable def vertexTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  (3 : ℚ) • G.adjMatrix ℚ - (6 : ℚ) • 1

noncomputable def starTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix G.Dart G.Dart ℚ :=
  (1/2 : ℚ) • ((endSum G)ᵀ * (vertexTest G * endSum G))

local notation "Q" => vertexTest G
local notation "S" => starTest G
local notation "W" => ((12 : ℚ) • (1 : Matrix G.Dart G.Dart ℚ) - P)

omit [Fintype V] in
lemma vertex_transpose : Qᵀ = Q := by
  rw [vertexTest,transpose_sub,transpose_smul,transpose_smul,transpose_one,
    TriangleForest.adjMatrix_transpose]

lemma test_transpose : Sᵀ = S := by
  rw [starTest,transpose_smul,transpose_mul,transpose_mul,transpose_transpose,vertex_transpose,
    Matrix.mul_assoc]

lemma test_flip : S * E = E * S := by
  rw [starTest,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.mul_assoc,ends_flip,
    ← Matrix.mul_assoc E,flip_ends]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

omit [Fintype V] in
lemma gap_transpose : Wᵀ = W := by
  rw [transpose_sub,transpose_smul,transpose_one,parallel_transpose]

lemma gap_star (h : G.IsSRGWith 99 14 1 2) : W * S =
    (1/2 : ℚ) • (Mᵀ * (((12 : ℚ) • 1 - A) * (Q * M))) +
      (1/2 : ℚ) • (turnSum h * (Mᵀ * (Q * M))) := by
  rw [starTest,Matrix.mul_smul,← smul_add]
  congr 1
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,← Matrix.mul_assoc P,parallel_ends h]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_assoc]
  module

lemma star_cross_trace (h : G.IsSRGWith 99 14 1 2) (X : Matrix G.Dart G.Dart ℚ)
    (p : X * E = E * X) : foldTrace E (X * (W * S)) =
      (((12 : ℚ) • 1 - A) * (Q * (M * (X * Mᵀ)))).trace +
        (Q * (M * (X * (turnSum h * Mᵀ)))).trace := by
  have c : (W * S) * E = E * (W * S) := by
    rw [Matrix.mul_assoc,test_flip,← Matrix.mul_assoc,← Matrix.mul_assoc]
    congr 1
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  rw [← fold_cycle p,gap_star h,Matrix.add_mul,fold_add,Matrix.smul_mul,Matrix.smul_mul,fold_smul,
    fold_smul,Matrix.mul_assoc Mᵀ,fold_ends,Matrix.mul_assoc (turnSum h),
    ← fold_cycle (turn_flip h),Matrix.mul_assoc Mᵀ,Matrix.mul_assoc Mᵀ,fold_ends]
  simp only [Matrix.mul_assoc]
  ring

lemma ends_dual (h : G.IsSRGWith 99 14 1 2) : M * edgeDual P (turnSum h) =
    (16 : ℚ) • (A * (A * M)) - (24 : ℚ) • (A * M) - (156 : ℚ) • M +
      (8 : ℚ) • (M * turnSum h) + (4 : ℚ) • (M * (turnSum h * P)) := by
  have r (X : Matrix G.Dart G.Dart ℚ) : M * (P * X) = A * (M * X) - M * (turnSum h * X) := by
    rw [← Matrix.mul_assoc,ends_parallel h,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  simp only [edgeDual,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,r,
    ends_parallel h,turn_square h]
  module

lemma turned_twice (h : G.IsSRGWith 99 14 1 2) :
    M * (turnSum h * (turnSum h * Mᵀ)) = (84 : ℚ) • 1 + (10 : ℚ) • A := by
  rw [← Matrix.mul_assoc (turnSum h),turn_square h,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_smul,ends_gram h,← Matrix.mul_assoc M,turned_gram h]
  module

lemma turned_cross (h : G.IsSRGWith 99 14 1 2) : M * (turnSum h * (P * Mᵀ)) =
    ((28 : ℚ) • 1 + (6 : ℚ) • A) * A - (84 : ℚ) • 1 - (10 : ℚ) • A := by
  rw [parallel_ends h,Matrix.mul_sub,Matrix.mul_sub,turned_twice h,← Matrix.mul_assoc (turnSum h),
    ← Matrix.mul_assoc M,← Matrix.mul_assoc M,turned_gram h]
  module

lemma dual_ends (h : G.IsSRGWith 99 14 1 2) : M * (edgeDual P (turnSum h) * Mᵀ) =
    ((16 : ℚ) • (A * A) - (24 : ℚ) • A - (156 : ℚ) • 1) * ((28 : ℚ) • 1 + (2 : ℚ) • A) +
      (8 : ℚ) • ((28 : ℚ) • 1 + (6 : ℚ) • A) +
      (4 : ℚ) • (((28 : ℚ) • 1 + (6 : ℚ) • A) * A - (84 : ℚ) • 1 - (10 : ℚ) • A) := by
  rw [← turned_cross h,← ends_gram h,← turned_gram h,← Matrix.mul_assoc,ends_dual h]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]

lemma dual_turned (h : G.IsSRGWith 99 14 1 2) :
    M * (edgeDual P (turnSum h) * (turnSum h * Mᵀ)) =
    ((16 : ℚ) • (A * A) - (24 : ℚ) • A - (156 : ℚ) • 1) * ((28 : ℚ) • 1 + (6 : ℚ) • A) +
      (8 : ℚ) • ((84 : ℚ) • 1 + (10 : ℚ) • A) + (4 : ℚ) • tripleTrace h := by
  have t : tripleTrace h = M * (turnSum h * (P * (turnSum h * Mᵀ))) := by
    rw [tripleTrace,tripleSum,transpose_mul,turn_transpose,Matrix.mul_assoc]
  rw [t,← turned_twice h,← turned_gram h,← Matrix.mul_assoc,ends_dual h]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]

lemma test_ends (h : G.IsSRGWith 99 14 1 2) : M * (S * Mᵀ) =
    (1/2 : ℚ) • (((28 : ℚ) • 1 + (2 : ℚ) • A) * (Q * ((28 : ℚ) • 1 + (2 : ℚ) • A))) := by
  rw [← ends_gram h,starTest,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

lemma test_turned (h : G.IsSRGWith 99 14 1 2) : M * (S * (turnSum h * Mᵀ)) =
    (1/2 : ℚ) • (((28 : ℚ) • 1 + (2 : ℚ) • A) * (Q * ((28 : ℚ) • 1 + (6 : ℚ) • A))) := by
  rw [← ends_gram h,← turned_gram h,starTest,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq V] in
lemma ones_adj_mul (h : G.IsSRGWith 99 14 1 2) : J * A = (14 : ℚ) • J := by
  have t := congrArg transpose (adjMatrix_mul_ones h)
  have j : Jᵀ = J := rfl
  rwa [transpose_mul,transpose_smul,j,TriangleForest.adjMatrix_transpose] at t

lemma star_total_trace (h : G.IsSRGWith 99 14 1 2) :
    2 * foldTrace E (edgeDual P (turnSum h) * (W * S)) + foldTrace E (S * (W * S)) =
      48 * returnMass G - 54686016 := by
  have k : edgeDual P (turnSum h) * E = E * edgeDual P (turnSum h) := by
    have c {X Y : Matrix G.Dart G.Dart ℚ} (p : X * E = E * X) (q : Y * E = E * Y) :
        (X * Y) * E = E * (X * Y) := by
      rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,Matrix.mul_assoc]
    simp only [edgeDual,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,c parallel_flip parallel_flip,parallel_flip,
      c parallel_flip (turn_flip h),c (turn_flip h) parallel_flip]
  rw [star_cross_trace h _ k,star_cross_trace h _ test_flip,dual_ends h,dual_turned h,
    test_ends h,test_turned h]
  have o : (1 : Matrix V V ℚ).trace = 99 := by rw [trace_one,h.card]; norm_num
  have y := triple_trace h
  have z := triple_adjacent h
  simp only [vertexTest,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,adjMatrix_sq_rat h,
    adjMatrix_mul_ones h,ones_adj_mul h,trace_add,trace_sub,trace_smul,smul_eq_mul,
    o,y,z,adjMatrix_trace,onesMatrix_trace h]
  ring

lemma gap_nonneg (h : G.IsSRGWith 99 14 1 2) (x : G.Dart → ℚ) : 0 ≤ x ⬝ᵥ (W *ᵥ x) := by
  have e : W = (parallel G).lapMatrix ℚ := by
    rw [_root_.SimpleGraph.lapMatrix,_root_.SimpleGraph.degMatrix]
    congr 1
    ext a b
    simp [Matrix.diagonal_apply,Matrix.one_apply,parallel_degree h]
  have t := (parallel G).lapMatrix_toLinearMap₂' ℚ x
  rw [toLinearMap₂'_apply'] at t
  rw [e,t]
  refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) (by norm_num)
  split_ifs
  · exact sq_nonneg _
  exact le_rfl

noncomputable def edgeTest (h : G.IsSRGWith 99 14 1 2) : Matrix G.Dart G.Dart ℚ :=
  edgeDual P (turnSum h) + S

lemma test_expansion (h : G.IsSRGWith 99 14 1 2) :
    (edgeTest h * E * W * (edgeTest h * E)ᵀ).trace ≤ 4 * 1534867488 := by
  let D := edgeDual P (turnSum h)
  let C := edgeCore P (turnSum h)
  have dc : Dᵀ = C := by
    simp only [D,C,edgeDual,edgeCore,transpose_add,transpose_sub,transpose_smul,transpose_mul,
      transpose_one,parallel_transpose,turn_transpose]
  have g : W * E = E * W := by
    rw [Matrix.sub_mul,Matrix.mul_sub,parallel_flip,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
  have t : (edgeTest h * E * W * (edgeTest h * E)ᵀ).trace =
      2 * foldTrace E ((D + S) * (W * (C + S))) := by
    rw [transpose_mul,flip_transpose,edgeTest,transpose_add,test_transpose]
    change ((D + S) * E * W * (E * (Dᵀ + S))).trace = _
    rw [dc,Matrix.mul_assoc (D + S),← g,Matrix.mul_assoc (D + S),Matrix.mul_assoc W,
      ← Matrix.mul_assoc E,flip_twice,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,trace_smul,
      smul_eq_mul]
    congr 1
    have q : (C + S) * E = E * (C + S) := by
      have c {X Y : Matrix G.Dart G.Dart ℚ} (p : X * E = E * X) (q : Y * E = E * Y) :
          (X * Y) * E = E * (X * Y) := by
        rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,p,Matrix.mul_assoc]
      simp only [C,edgeCore,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,c parallel_flip parallel_flip,
        parallel_flip,c parallel_flip (turn_flip h),c (turn_flip h) parallel_flip,test_flip]
    rw [foldTrace,Matrix.mul_assoc,Matrix.mul_assoc,q]
  have s : foldTrace E (S * (W * C)) = foldTrace E (D * (W * S)) := by
    rw [← fold_transpose,transpose_mul,transpose_mul,gap_transpose,test_transpose,← dc,
      transpose_transpose,Matrix.mul_assoc]
  have m := core_words (parallel_flip (G := G)) (turn_flip h) (turn_square h)
  change foldTrace E (D * (W * C)) = _ at m
  have u := star_total_trace h
  change 2 * foldTrace E (D * (W * S)) + _ = _ at u
  rw [t,Matrix.add_mul,Matrix.mul_add W,Matrix.mul_add D,Matrix.mul_add S,fold_add,fold_add,
    fold_add,s,m,fold_one h,fold_parallel h,fold_turned h,fold_square h,fold_square_turned h,
    fold_cube h,fold_cube_turned h,fold_turned_square h]
  linarith only [u,fold_fourth h,fold_fifth h,fourth_turned_nonneg h,split_turned_nonneg h,
    turn_budget h,return_nonneg G h,
    show 0 ≤ bendMass h from by
      rw [← bend_mass_right]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (twice_nonneg h _ _)
        (add_nonneg (once_nonneg _ _) (once_nonneg _ _))]

lemma test_action (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℚ} (p : X ∈ edgeKernel G) :
    (edgeTest h * E) *ᵥ onDarts G X = (4944 : ℚ) • onDarts G X := by
  let w := onDarts G X
  have e : E *ᵥ w = (2 : ℚ) • w := by
    funext a
    have s : w a.symm = w a := Matrix.IsSymm.apply p.1.1 a.fst a.snd
    simp only [mulVec,dotProduct,flipSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul,s]
    ring
  have q : P *ᵥ w = (-11 : ℚ) • w := edge_action h p
  have r : turnSum h *ᵥ w = (-1 : ℚ) • w := by
    funext a
    have s : w a + w (turn h a) + w (turn h (turn h a)) = 0 := edge_turn h p a
    simp only [mulVec,dotProduct,turnSum,of_apply,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
    linarith
  have m : M *ᵥ w = 0 := by
    funext i
    have u : (∑ b : G.Dart, (if i = b.fst then (1 : ℚ) else 0) * w b) = 0 := by
      change (∑ b : G.Dart, (if i = b.fst then (1 : ℚ) else 0) * X b.fst b.snd) = 0
      rw [dart_totals G (fun x y => (if i = x then (1 : ℚ) else 0) * X x y)]
      exact sum_eq_zero fun x _ => by rw [← mul_sum,(edge_diagonal h p x).2,mul_zero]
    have v := reverse_sum (fun b : G.Dart => (if i = b.fst then (1 : ℚ) else 0) * w b)
    have s (b : G.Dart) : w b.symm = w b := Matrix.IsSymm.apply p.1.1 b.fst b.snd
    simp only [s,u] at v
    change (∑ b : G.Dart, (if i = b.snd then (1 : ℚ) else 0) * w b) = 0 at v
    simp only [mulVec,dotProduct,endSum,of_apply,add_mul,sum_add_distrib,u,v,Pi.zero_apply,add_zero]
  have z : S *ᵥ w = 0 := by
    rw [starTest,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,m,mulVec_zero,mulVec_zero,smul_zero]
  change (edgeTest h * E) *ᵥ w = (4944 : ℚ) • w
  rw [← mulVec_mulVec,e,mulVec_smul,edgeTest,add_mulVec,z,add_zero,edgeDual]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,← mulVec_mulVec,q,r,mulVec_smul,one_mulVec]
  module

theorem edge_gap (h : G.IsSRGWith 99 14 1 2) :
    23 * 4944^2 * (Module.finrank ℚ (edgeKernel G) : ℚ) ≤ 4 * 1534867488 := by
  refine (weighted_multiplicity (edgeTest h * E) W 4944 23 gap_transpose (gap_nonneg h)
    ((onDarts G).domRestrict (edgeKernel G)) (edge_injection h)
    (fun w => test_action h w.property) ?_).trans (test_expansion h)
  intro w
  change W *ᵥ onDarts G w.val = _
  rw [sub_mulVec,smul_mulVec,one_mulVec,edge_action h w.property]
  change _ = (23 : ℚ) • onDarts G w.val
  module

theorem edge_ten (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (edgeKernel G) ≤ 10 := by
  by_contra! p
  have q : (11 : ℚ) ≤ Module.finrank ℚ (edgeKernel G) := by exact_mod_cast p
  linarith only [q,edge_gap h]

theorem edge_gap_bounds (h : G.IsSRGWith 99 14 1 2) :
    47 + Module.finrank ℚ (silent G) ≤ Module.finrank ℚ (balancedSpace G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 848 + Module.finrank ℚ (silent G) ∧
    Module.finrank ℚ (balancedSpace G) ≤ 858 ∧ 288 ≤ Module.finrank ℚ (squareSpace G) := by
  have t := balanced_periods h
  have u := (distant_upper h).1
  have b := boundary_kernel h
  have k := edge_ten h
  have q := dimension_sum h
  unfold silent at t u ⊢
  omega

end Conway99.Correspondence
