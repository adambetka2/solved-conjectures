module

public import Conway99.BalancedDirect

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

variable {B : Matrix V V ℚ}

omit [DecidableEq V] in
lemma eigen_center (h : G.IsSRGWith 99 14 1 2) {r : ℚ}
    (p : X * A = r • X) (n : r ≠ 14) : X * J = 0 := by
  have a := congrArg (fun M => M * J) p
  rw [Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_mul] at a
  have b : (r - 14) • (X * J) = 0 := by rw [sub_smul,← a,sub_self]
  exact (smul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr n)

lemma matched_center (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) :
    X * J = 0 ∧ Y * J = 0 :=
  ⟨eigen_center h (far_mode_iff.mp p).2.2.2 (by norm_num),
    eigen_center h (negative_iff_block.mp q.1).2 (by norm_num)⟩

lemma matched_preimage (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) (a : X - Y ∈ extendedTests G) :
    ∃ B, Balanced G B ∧ ∃ W ∈ closeSpace G, L W = X - Y - L B := by
  obtain ⟨T,t,_,⟨B,m,rfl⟩,e⟩ := Submodule.mem_sup.mp a
  have v := (show Balanced G B from m).toOpposed
  have g : X - Y - L B ∈ tests G := by rw [← e,add_sub_cancel_right]; exact t
  refine ⟨B,m,shift_without_constant h g ?_ ?_ ?_⟩
  · have d := (far_mode_iff.mp p).2.1
    rw [trace_sub,trace_sub,show X.trace = 0 by simp [Matrix.trace,d],
      show Y.trace = 0 from q.2,show (L B).trace = 0 by simp [Matrix.trace,v.shift_diag]]
    simp
  · rw [Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,
      vanishing_adj (far_mode_iff.mp p).2.2.1,vanishing_adj (Y := L B) (fun _ _ => v.shift_edge h),
      (negative_iff_block.mp q.1).2,trace_smul,show Y.trace = 0 from q.2,smul_zero]
    simp
  obtain ⟨d,r⟩ := matched_center h p q
  rw [Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,d,r,trace_zero,shift_total h,
    v.total h,mul_zero,sub_zero,sub_zero]

lemma matched_shift (p : X ∈ farMode G 3) (q : Y ∈ tracelessNegative G) :
    L (X + Y) = (7 : ℚ) • (X - Y) := by
  rw [map_add,positive_far_shift p,negative_block_shift q.1]
  module

lemma matched_triangle (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) (m : Balanced G B) (z : W ∈ closeSpace G)
    (e : L W = X - Y - L B) : 0 ≤ (W * L W).trace := by
  obtain ⟨c,d⟩ := matched_center h p q
  have v := m.toOpposed
  have r : W * J = 0 := by
    have t := shift_centered h (X := W + B - (1/7 : ℚ) • (X + Y)) (by
      rw [map_sub,map_add,map_smul,e,matched_shift p q]
      module)
    rwa [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,c,d,
      v.balanced h m.edge_sum,add_zero,add_zero,smul_zero,sub_zero] at t
  have u := triangle_squares h z r (by
    intro i
    have g : (L B * A) i i = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun j b => v.shift_edge h (by simpa using b)
    rw [e,Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_apply,Matrix.sub_apply,g,
      (far_mode_iff.mp p).2.2.2,(negative_iff_block.mp q.1).2,Matrix.smul_apply,Matrix.smul_apply,
      Matrix.sub_apply,Matrix.sub_apply,(far_mode_iff.mp p).2.1,v.shift_diag]
    simp [smul_eq_mul])
  have t : 0 ≤ 6 * (W * L W).trace := by
    rw [u]
    exact sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

lemma matched_trace (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) (s : P X = P Y) (m : Balanced G B)
    (z : W ∈ closeSpace G) (e : L W = X - Y - L B) :
    (X * X).trace - (Y * Y).trace = 7 * (W * L W).trace := by
  have d : ((X - Y) * B).trace = 0 := by
    rw [← sign_test h m.toOpposed,map_sub,s,sub_self,Matrix.zero_mul,trace_zero]
  have u : ((X - Y) * W).trace = (W * L W).trace := by
    rw [e,Matrix.mul_sub,trace_sub,trace_mul_comm W (L B),
      vanishing_pair m.shift_diag (fun _ _ => m.shift_edge h) z,sub_zero,trace_mul_comm]
  have g := shift_pairing (G := G) (X + Y) (W + B)
  rw [matched_shift p q,Matrix.smul_mul,trace_smul,smul_eq_mul,Matrix.mul_add,trace_add,u,d,
    add_zero,show L (W + B) = X - Y by rw [map_add,e,sub_add_cancel],
    Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,trace_add,
    trace_sub,trace_sub,trace_mul_comm Y X] at g
  linarith

theorem lifted_norm (h : G.IsSRGWith 99 14 1 2) (p : X ∈ farMode G 3)
    (q : Y ∈ tracelessNegative G) (s : P X = P Y) (a : X - Y ∈ extendedTests G) :
    (Y * Y).trace ≤ (X * X).trace := by
  obtain ⟨B,m,W,z,e⟩ := matched_preimage h p q a
  have d := matched_trace h p q s m z e
  have t := matched_triangle h p q m z e
  linarith

end Conway99.Correspondence
