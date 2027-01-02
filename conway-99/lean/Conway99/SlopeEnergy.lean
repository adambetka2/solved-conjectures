module

public import Conway99.JointRank
public import Conway99.BalancedDual

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G
local notation "U" => reduced G
local notation "B" => potential G
local notation "H" => halfLaplacian G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

local notation "Z" => doubleMove G
local notation "F" => projF G
local notation "D" => negativeLayer G

local notation "K" => commutator G
local notation "W₀" => slope G
local notation "ℓ" => loads V

omit [DecidableEq V] in
lemma skew_zero_total (w : Wᵀ = -W) : J * W * J = 0 := by
  have a : ∑ i, ∑ j, W i j = 0 := by
    have t : ∑ i, ∑ j, W i j = ∑ i, ∑ j, Wᵀ i j :=
      sum_comm
    rw [w] at t
    simp only [Matrix.neg_apply,sum_neg_distrib] at t
    linarith
  ext i j
  simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,mul_one,Matrix.zero_apply]
  rw [sum_comm]
  exact a

omit [DecidableEq V] in
lemma slope_square (f : V → ℚ) :
    (W₀ f * W₀ f).trace = -(f ⬝ᵥ ℓ (W₀ f)) := by
  have w : (W₀ f)ᵀ = -W₀ f := (slope_mem G f).1
  have a : ∑ i, ∑ j, f j * W₀ f j i = f ⬝ᵥ ℓ (W₀ f) := by
    rw [sum_comm]
    simp only [← mul_sum,← loads_apply,dotProduct]
  have b : ∑ i, ∑ j, f i * W₀ f j i = -(f ⬝ᵥ ℓ (W₀ f)) := by
    change ∑ i, ∑ j, f i * (W₀ f)ᵀ i j = _
    rw [w]
    simp only [Matrix.neg_apply,mul_neg,sum_neg_distrib,← mul_sum,← loads_apply,dotProduct]
  have t (i j : V) :
      2 * (W₀ f i j * W₀ f j i) = f i * W₀ f j i - f j * W₀ f j i := by
    simp only [slope,Matrix.of_apply,G.adj_comm j i]
    split <;> ring
  have r := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => t i j
  simp only [← mul_sum,sum_sub_distrib] at r b
  rw [a,b] at r
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply]
  linarith only [r]

lemma slope_correlation (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (f : V → ℚ) :
    (K X * W₀ f).trace = 4 * (f ⬝ᵥ ℓ X) := by
  have a := potential_pair h p f
  rw [← slope_boundary h,boundary,LinearMap.comp_apply,sign_test h p,
    trace_mul_comm,bracket_pair] at a
  linarith only [a]

lemma slope_bound (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (e : A *ᵥ ℓ X = (-4 : ℚ) • ℓ X) :
    81 * (K X * K X).trace ≤ -536 * (ℓ X ⬝ᵥ ℓ X) := by
  have a : ℓ (W₀ (ℓ X)) = (9 : ℚ) • ℓ X := by
    rw [slope_load h,halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,
      smul_mulVec,e,smul_smul,← sub_smul]
    norm_num
  have w : (K X)ᵀ = -K X := by
    rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,p.symm.eq,adjMatrix_transpose,
      neg_sub]
  have z : (K X + (8/81 : ℚ) • W₀ (ℓ X))ᵀ = -(K X + (8/81 : ℚ) • W₀ (ℓ X)) := by
    rw [transpose_add,transpose_smul,w,(slope_mem _ _).1,smul_neg,neg_add]
  have n := skew_load_bound h z (skew_zero_total z)
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    trace_mul_comm (W₀ (ℓ X)) (K X),slope_correlation h p,slope_square,map_add,map_smul,
    bracket_load h,e,a,dotProduct_sub,dotProduct_add,sub_dotProduct,add_dotProduct,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at n
  linarith only [n]

lemma slope_rayleigh (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (e : A *ᵥ ℓ X = (-4 : ℚ) • ℓ X)
    (t : T X = (9 : ℚ) • X) (w : 4 * (ℓ X ⬝ᵥ ℓ X) = 135 * (X * X).trace) :
    (X * Z X).trace ≤ (-217/6) * (X * X).trace := by
  have n := slope_bound h p e
  have r := contact_overlap h p p
  rw [t,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (Z X)] at r
  rw [bracket_overlap h p.symm] at n
  linarith only [n,w,r]

theorem slope_trace (h : G.IsSRGWith 99 14 1 2) :
    tr (D ∘ₗ Z) ≤ -4774/3 := by
  have t : tr (D ∘ₗ Z) ≤ (-217/6) * Module.finrank ℚ (LinearMap.range D) := by
    apply symmetric_range_bound _ _ (fun X => (negative_signs h X).symm)
    intro X p
    have w : D X = X := (negative_proj h).map_id _ p
    have a := LinearMap.congr_fun (contact_negative h) X
    rw [LinearMap.comp_apply,LinearMap.smul_apply,w] at a
    obtain ⟨f,rfl⟩ := negative_range p
    rw [← negative_adjoint h (potential_signs h _) (double_signs h _),w]
    apply slope_rayleigh h (potential_signs h _) _ a
    · rw [potential_pair h (potential_signs h _),load_negative h,smul_dotProduct,smul_eq_mul]
      ring
    · rw [load_negative h,mulVec_smul,mulVec_mulVec,adjMatrix_mul_projF h,smul_mulVec,smul_comm]
  rw [negative_dimension h] at t
  exact t.trans (by norm_num)

theorem slope_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareSpace G) ≤ 865 := by
  have t := joint_rank_test h (f := 3) (g := 1) (l := 121)
    (by norm_num) (by norm_num) 58
  by_contra! e
  have d : (866 : ℚ) ≤ Module.finrank ℚ (squareSpace G) := by
    exact_mod_cast Nat.succ_le_of_lt e
  linarith only [t,d,double_moment h,slope_trace h]

end Conway99.Correspondence
