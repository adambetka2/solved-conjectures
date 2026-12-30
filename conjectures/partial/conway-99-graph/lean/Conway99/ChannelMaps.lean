module

public import Conway99.QuietPeriods
public import Conway99.ThinRank
public import Conway99.DartSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal Module

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ} {i j u v : V}

local notation "End'" => Module.End ℚ (Matrix V V ℚ)
local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V

def channelFar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  symmetrize V - closeProjection G

def channelSwap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  channelFar G - (2 : ℚ) • signProjection G

def channelRoot (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℚ :=
  projE G - projF G

def channelTurn (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' where
  toFun X := channelRoot G * X * channelRoot G
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def squareChannel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  channelSwap G ∘ₗ channelTurn G

def ChannelDimension : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 →
    finrank ℚ (LinearMap.ker (squareChannel G - LinearMap.id)) =
      2 * finrank ℚ (squareSpace G) + 66

local notation "R" => channelRoot G
local notation "S" => channelSwap G
local notation "W" => channelTurn G
local notation "P" => channelFar G
local notation "F" => squareChannel G

lemma channel_far_apply (X : Matrix V V ℚ) (i j : V) :
    P X i j = if j ∈ across G i then (X i j + X j i) / 2 else 0 := by
  simp only [channelFar, LinearMap.sub_apply, Matrix.sub_apply, close_apply, symmetrize_apply,
    mem_across]
  by_cases a : i = j ∨ G.Adj i j
  · rw [ite_eq_left a, sub_self, ite_eq_right (by tauto)]
  rw [ite_eq_right a, sub_zero, ite_eq_left (by tauto)]

lemma channel_far_fix (s : X.IsSymm) (d : ∀ i, X i i = 0)
    (e : ∀ ⦃i j⦄, G.Adj i j → X i j = 0) : P X = X := by
  ext i j
  rw [channel_far_apply,s.apply i j]
  by_cases a : i = j
  · subst j
    simp [d]
  by_cases b : G.Adj i j
  · simp [e b, b]
  rw [ite_eq_left (mem_across.mpr ⟨a,b⟩)]
  ring

lemma channel_far_props (X : Matrix V V ℚ) :
    (P X).IsSymm ∧ (∀ i, P X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → P X i j = 0) := by
  refine ⟨?_,fun i => by simp [channel_far_apply],fun i j e => by simp [channel_far_apply,e]⟩
  change (P X)ᵀ = _
  ext i j
  simp only [transpose_apply,channel_far_apply,mem_across, ne_comm (a := j), G.adj_comm j i,
    add_comm (X j i)]

lemma channel_far_pair (X Y : Matrix V V ℚ) : entryPair (P X) Y = entryPair X (P Y) := by
  have t (X Y : Matrix V V ℚ) :
      entryPair (P X) Y = (∑ i, ∑ j, if j ∈ across G i then X i j * Y i j / 2 else 0) +
        (∑ i, ∑ j, if j ∈ across G i then X j i * Y i j / 2 else 0) := by
    simp only [entryPair,channel_far_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [entry_comm X (P Y),t,t]
  congr 1
  · simp only [mul_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mem_across,ne_comm (a := j),G.adj_comm j i,mul_comm]

lemma channel_swap_pair (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    entryPair (S X) Y = entryPair X (S Y) := by
  simp only [channelSwap,LinearMap.sub_apply,LinearMap.smul_apply,entry_sub,entry_smul,
    entry_sub_right,entry_smul_right,channel_far_pair,sign_dual h]

lemma channel_swap_circuit (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (q : circuit G i u j v) : S X i j = (X u v + X v u) / 2 := by
  simp only [channelSwap, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply,
    Matrix.smul_apply, channel_far_apply, ite_eq_left (mem_across.mpr ⟨q.1,q.missing h⟩),
    sign_circuit h X q, smul_eq_mul]
  ring

lemma channel_swap_close (X : Matrix V V ℚ) (m : j ∉ across G i) : S X i j = 0 := by
  simp only [channelSwap,LinearMap.sub_apply,LinearMap.smul_apply,Matrix.sub_apply,
    Matrix.smul_apply,channel_far_apply,sign_apply,ite_eq_right m,smul_zero,sub_zero]

lemma channel_swap_sq (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : S (S X) = P X := by
  ext i j
  by_cases m : j ∈ across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    rw [channel_swap_circuit h _ q, channel_swap_circuit h _ q.rot,
      channel_swap_circuit h _ q.rev.rot,channel_far_apply,ite_eq_left m]
    ring
  rw [channel_swap_close _ m,channel_far_apply,ite_eq_right m]

lemma channel_far_swap (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : P (S X) = S X := by
  obtain ⟨s,d,e⟩ := channel_far_props (G := G) X
  have t : Opposed G (signProjection G X) := (sign_proj h).map_mem X
  simp only [channelSwap, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    channel_far_fix s d e, channel_far_fix t.symm t.diag t.edge]

lemma channel_root_sq (h : G.IsSRGWith 99 14 1 2) : R * R = 1 - projOne V := by
  rw [channelRoot,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,projE_mul_self h,projF_mul_self h,
    projE_mul_projF h,projF_mul_projE h,← projOne_add_projE_add_projF (G := G)]
  abel

omit [Fintype V] in
lemma channel_root_formula :
    R = (2/7 : ℚ) • A + (1/7 : ℚ) • (1 : Matrix V V ℚ) - (29/693 : ℚ) • J := by
  rw [channelRoot,projE,projF]
  module

lemma channel_root_zero (h : G.IsSRGWith 99 14 1 2) : R * J = 0 := by
  rw [channel_root_formula,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.one_mul,adjMatrix_mul_ones h,ones_mul_ones h]
  module

omit [Fintype V] in
lemma channel_root_transpose : Rᵀ = R := by
  rw [channelRoot,transpose_sub,projE_transpose,projF_transpose]

lemma channel_turn_apply (X : Matrix V V ℚ) : W X = R * X * R := rfl

lemma channel_turn_pair (X Y : Matrix V V ℚ) : entryPair (W X) Y = entryPair X (W Y) := by
  rw [channel_turn_apply,channel_turn_apply,entry_right,entry_left,channel_root_transpose,
    Matrix.mul_assoc]

lemma channel_turn_square (X : Matrix V V ℚ) : W (W X) = R * R * X * (R * R) := by
  simp only [channel_turn_apply, Matrix.mul_assoc]

lemma channel_turn_cube (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : W (W (W X)) = W X := by
  have t : R * (R * R) = R := by
    rw [channel_root_sq h,Matrix.mul_sub,Matrix.mul_one,projOne,Matrix.mul_smul,channel_root_zero h,
      smul_zero,sub_zero]
  have u : R * R * R = R := by rwa [Matrix.mul_assoc]
  rw [channel_turn_square,channel_turn_apply,← Matrix.mul_assoc (R * R),
    ← Matrix.mul_assoc (R * R),u,Matrix.mul_assoc (R * X),t]

omit [DecidableEq V] in
lemma channel_loss (B : End') (p : ∀ X Y, entryPair (B X) Y = entryPair X (B Y))
    (q : ∀ X, B (B (B X)) = B X) (X : Matrix V V ℚ) :
    entryPair (B X) (B X) + entryPair (X - B (B X)) (X - B (B X)) = entryPair X X := by
  rw [entry_sub,entry_sub_right,entry_sub_right,entry_comm (B (B X)) X,
    p (B X) (B (B X)),q,p X (B X)]
  ring

lemma channel_swap_cube (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : S (S (S X)) = S X := by
  rw [channel_swap_sq h,channel_far_swap h]

theorem channel_contraction (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    entryPair (F X) (F X) ≤ entryPair X X := by
  change entryPair (S (W X)) (S (W X)) ≤ _
  have s := channel_loss S (channel_swap_pair h) (channel_swap_cube h) (W X)
  have w := channel_loss W channel_turn_pair (channel_turn_cube h) X
  linarith only [s, w, entry_nonneg (W X - S (S (W X))), entry_nonneg (X - W (W X))]

theorem channel_fixed (h : G.IsSRGWith 99 14 1 2) (p : F X = X) :
    W (W X) = X ∧ S X = W X ∧ P X = X := by
  change S (W X) = X at p
  have s := channel_loss S (channel_swap_pair h) (channel_swap_cube h) (W X)
  rw [p] at s
  have w := channel_loss W channel_turn_pair (channel_turn_cube h) X
  have a := entry_nonneg (W X - S X)
  have b := entry_nonneg (X - W (W X))
  exact ⟨(sub_eq_zero.mp (entry_zero (X := X - W (W X)) (by linarith only [s,w,a,b]))).symm,
    (sub_eq_zero.mp (entry_zero (X := W X - S X) (by linarith only [s,w,a,b]))).symm,
    by rw [← p,channel_far_swap h]⟩

end Conway99.Correspondence
