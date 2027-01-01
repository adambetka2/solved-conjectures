module

public import Conway99.CubicResidual
public import Conway99.BalancedPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G
local notation "P" => signProjection G
local notation "Q_H" => harmonicProjection G
local notation "Q_R" => symCrossProjection G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "End'" => Module.End ℚ (Matrix V V ℚ)

def harmonicReflection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (2 : ℚ) • harmonicProjection G - symmetrize V

def swapReflectionAvg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (1/2 : ℚ) • (squareSwap G ∘ₗ harmonicReflection G + harmonicReflection G ∘ₗ squareSwap G)

omit [DecidableEq V] in
lemma tr_cube_sandwich_comm (P_0 H_0 : End') (hP : P_0 ∘ₗ P_0 = P_0) (hH : H_0 ∘ₗ H_0 = H_0) :
    tr ((P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0)) =
      tr ((H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0)) := by
  have lhs_eq : (P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0) =
      (P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ P_0 := by
    calc
      (P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0) =
          P_0 ∘ₗ H_0 ∘ₗ (P_0 ∘ₗ P_0) ∘ₗ H_0 ∘ₗ (P_0 ∘ₗ P_0) ∘ₗ H_0 ∘ₗ P_0 := by
            simp only [LinearMap.comp_assoc]
      _ = (P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ P_0 := by
            rw [hP]; simp only [LinearMap.comp_assoc]
  have rhs_eq : (H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0) =
      (H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ H_0 := by
    calc
      (H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0) =
          H_0 ∘ₗ P_0 ∘ₗ (H_0 ∘ₗ H_0) ∘ₗ P_0 ∘ₗ (H_0 ∘ₗ H_0) ∘ₗ P_0 ∘ₗ H_0 := by
            simp only [LinearMap.comp_assoc]
      _ = (H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ H_0 := by
            rw [hH]; simp only [LinearMap.comp_assoc]
  rw [lhs_eq,rhs_eq]
  calc
    tr ((P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ P_0) =
        tr (P_0 ∘ₗ (P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0)) := LinearMap.trace_comp_comm' _ _
    _ = tr (P_0 ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0)) := by rw [← LinearMap.comp_assoc,hP]
    _ = tr ((H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0) ∘ₗ P_0) := LinearMap.trace_comp_comm' _ _
    _ = tr ((H_0 ∘ₗ H_0) ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0) := by
          rw [hH]; simp only [LinearMap.comp_assoc]
    _ = tr (H_0 ∘ₗ (H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0)) := by rw [LinearMap.comp_assoc]
    _ = tr ((H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0 ∘ₗ H_0 ∘ₗ P_0) ∘ₗ H_0) := LinearMap.trace_comp_comm' _ _

omit [DecidableEq V] in
lemma tr_cube_sub (B_0 A_0 : End') :
    tr ((B_0 - A_0) ∘ₗ (B_0 - A_0) ∘ₗ (B_0 - A_0)) =
      tr (B_0 ∘ₗ B_0 ∘ₗ B_0) - 3 * tr (B_0 ∘ₗ B_0 ∘ₗ A_0) +
        3 * tr (A_0 ∘ₗ B_0 ∘ₗ A_0) - tr (A_0 ∘ₗ A_0 ∘ₗ A_0) := by
  have c1 : tr (B_0 ∘ₗ A_0 ∘ₗ B_0) = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (B_0 ∘ₗ A_0 ∘ₗ B_0) = tr ((B_0 ∘ₗ A_0) ∘ₗ B_0) := by rw [LinearMap.comp_assoc]
      _ = tr (B_0 ∘ₗ (B_0 ∘ₗ A_0)) := LinearMap.trace_comp_comm' _ _
  have c2 : tr (A_0 ∘ₗ B_0 ∘ₗ B_0) = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (A_0 ∘ₗ B_0 ∘ₗ B_0) = tr ((B_0 ∘ₗ B_0) ∘ₗ A_0) := LinearMap.trace_comp_comm' _ _
      _ = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
  have c3 : tr (B_0 ∘ₗ A_0 ∘ₗ A_0) = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (B_0 ∘ₗ A_0 ∘ₗ A_0) = tr ((B_0 ∘ₗ A_0) ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
      _ = tr (A_0 ∘ₗ (B_0 ∘ₗ A_0)) := LinearMap.trace_comp_comm' _ _
  have c4 : tr (A_0 ∘ₗ A_0 ∘ₗ B_0) = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (A_0 ∘ₗ A_0 ∘ₗ B_0) = tr ((A_0 ∘ₗ B_0) ∘ₗ A_0) := LinearMap.trace_comp_comm' _ _
      _ = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
  simp only [LinearMap.sub_comp,LinearMap.comp_sub,map_sub,c1,c2,c3,c4]
  ring

omit [DecidableEq V] in
lemma tr_cube_add (B_0 A_0 : End') :
    tr ((B_0 + A_0) ∘ₗ (B_0 + A_0) ∘ₗ (B_0 + A_0)) =
      tr (B_0 ∘ₗ B_0 ∘ₗ B_0) + 3 * tr (B_0 ∘ₗ B_0 ∘ₗ A_0) +
        3 * tr (A_0 ∘ₗ B_0 ∘ₗ A_0) + tr (A_0 ∘ₗ A_0 ∘ₗ A_0) := by
  have c1 : tr (B_0 ∘ₗ A_0 ∘ₗ B_0) = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (B_0 ∘ₗ A_0 ∘ₗ B_0) = tr ((B_0 ∘ₗ A_0) ∘ₗ B_0) := by rw [LinearMap.comp_assoc]
      _ = tr (B_0 ∘ₗ (B_0 ∘ₗ A_0)) := LinearMap.trace_comp_comm' _ _
  have c2 : tr (A_0 ∘ₗ B_0 ∘ₗ B_0) = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (A_0 ∘ₗ B_0 ∘ₗ B_0) = tr ((B_0 ∘ₗ B_0) ∘ₗ A_0) := LinearMap.trace_comp_comm' _ _
      _ = tr (B_0 ∘ₗ B_0 ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
  have c3 : tr (B_0 ∘ₗ A_0 ∘ₗ A_0) = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (B_0 ∘ₗ A_0 ∘ₗ A_0) = tr ((B_0 ∘ₗ A_0) ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
      _ = tr (A_0 ∘ₗ (B_0 ∘ₗ A_0)) := LinearMap.trace_comp_comm' _ _
  have c4 : tr (A_0 ∘ₗ A_0 ∘ₗ B_0) = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by
    calc
      tr (A_0 ∘ₗ A_0 ∘ₗ B_0) = tr ((A_0 ∘ₗ B_0) ∘ₗ A_0) := LinearMap.trace_comp_comm' _ _
      _ = tr (A_0 ∘ₗ B_0 ∘ₗ A_0) := by rw [LinearMap.comp_assoc]
  simp only [LinearMap.add_comp,LinearMap.comp_add,map_add,c1,c2,c3,c4]
  ring

omit [DecidableEq V] in
lemma tr_cube_half_sub (B_0 A_0 : End') :
    tr (((1/2 : ℚ) • (B_0 - A_0)) ∘ₗ ((1/2 : ℚ) • (B_0 - A_0)) ∘ₗ ((1/2 : ℚ) • (B_0 - A_0))) =
      (1/8 : ℚ) * (tr (B_0 ∘ₗ B_0 ∘ₗ B_0) - 3 * tr (B_0 ∘ₗ B_0 ∘ₗ A_0) +
        3 * tr (A_0 ∘ₗ B_0 ∘ₗ A_0) - tr (A_0 ∘ₗ A_0 ∘ₗ A_0)) := by
  simp only [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,smul_eq_mul,tr_cube_sub]
  ring

omit [DecidableEq V] in
lemma tr_cube_half_add (B_0 A_0 : End') :
    tr (((1/2 : ℚ) • (B_0 + A_0)) ∘ₗ ((1/2 : ℚ) • (B_0 + A_0)) ∘ₗ ((1/2 : ℚ) • (B_0 + A_0))) =
      (1/8 : ℚ) * (tr (B_0 ∘ₗ B_0 ∘ₗ B_0) + 3 * tr (B_0 ∘ₗ B_0 ∘ₗ A_0) +
        3 * tr (A_0 ∘ₗ B_0 ∘ₗ A_0) + tr (A_0 ∘ₗ A_0 ∘ₗ A_0)) := by
  simp only [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,smul_eq_mul,tr_cube_add]
  ring

lemma tr_sq_sq_le_tr_mul_tr_cube (N_0 H_0 : End')
    (hN : N_0 ∘ₗ N_0 = N_0) (hsN : dualMap N_0 = N_0)
    (hH : H_0 ∘ₗ H_0 = H_0) (hsH : dualMap H_0 = H_0) :
    let B := H_0 ∘ₗ N_0 ∘ₗ H_0
    (tr (B ∘ₗ B)) ^ 2 ≤ tr B * tr (B ∘ₗ B ∘ₗ B) := by
  intro B
  have hcs := operator_cauchy_schwarz (N_0 ∘ₗ H_0) (N_0 ∘ₗ H_0 ∘ₗ N_0 ∘ₗ H_0)
  have hU : entryNorm (N_0 ∘ₗ H_0) = tr B := by
    rw [norm_trace,dual_comp,hsN,hsH]
    calc
      tr ((H_0 ∘ₗ N_0) ∘ₗ (N_0 ∘ₗ H_0)) = tr (H_0 ∘ₗ (N_0 ∘ₗ N_0) ∘ₗ H_0) := by
        simp only [LinearMap.comp_assoc]
      _ = tr B := by rw [hN]
  have hUV : dualMap (N_0 ∘ₗ H_0) ∘ₗ (N_0 ∘ₗ H_0 ∘ₗ N_0 ∘ₗ H_0) = B ∘ₗ B := by
    rw [dual_comp,hsN,hsH]
    calc
      (H_0 ∘ₗ N_0) ∘ₗ (N_0 ∘ₗ H_0 ∘ₗ N_0 ∘ₗ H_0) =
          H_0 ∘ₗ (N_0 ∘ₗ N_0) ∘ₗ (H_0 ∘ₗ H_0) ∘ₗ N_0 ∘ₗ H_0 := by
            rw [hH]; simp only [LinearMap.comp_assoc]
      _ = B ∘ₗ B := by rw [hN]; simp only [B,LinearMap.comp_assoc]
  have hV : entryNorm (N_0 ∘ₗ H_0 ∘ₗ N_0 ∘ₗ H_0) = tr (B ∘ₗ B ∘ₗ B) := by
    rw [norm_trace,dual_comp,dual_comp,dual_comp,hsN,hsH]
    calc
      tr ((((H_0 ∘ₗ N_0) ∘ₗ H_0) ∘ₗ N_0) ∘ₗ (N_0 ∘ₗ H_0 ∘ₗ N_0 ∘ₗ H_0)) =
          tr (H_0 ∘ₗ N_0 ∘ₗ (H_0 ∘ₗ H_0) ∘ₗ (N_0 ∘ₗ N_0) ∘ₗ (H_0 ∘ₗ H_0) ∘ₗ N_0 ∘ₗ H_0) := by
            rw [hH]; simp only [LinearMap.comp_assoc]
      _ = tr (B ∘ₗ B ∘ₗ B) := by rw [hN]; simp only [B,LinearMap.comp_assoc]
  rwa [hU,hUV,hV] at hcs

lemma aba_defect_abstract (S_0 C_0 N_0 τ_0 H_0 : End')
    (hNdef : N_0 = S_0 - C_0)
    (hC : C_0 ∘ₗ C_0 = C_0) (hsC : dualMap C_0 = C_0)
    (hτ2 : τ_0 ∘ₗ τ_0 = N_0) (hsτ : dualMap τ_0 = τ_0)
    (hH : H_0 ∘ₗ H_0 = H_0) (hsH : dualMap H_0 = H_0)
    (hHS : H_0 ∘ₗ S_0 = H_0) :
    let B := H_0 ∘ₗ N_0 ∘ₗ H_0
    let A_op := H_0 ∘ₗ τ_0 ∘ₗ H_0
    let C := C_0 ∘ₗ H_0 ∘ₗ C_0
    tr (A_op ∘ₗ B ∘ₗ A_op) = tr (A_op ∘ₗ A_op) - entryNorm (C_0 ∘ₗ A_op) ∧
      tr (A_op ∘ₗ A_op) - (tr C - tr (C ∘ₗ C)) ≤ tr (A_op ∘ₗ B ∘ₗ A_op) := by
  intro B A_op C
  have hsA : dualMap A_op = A_op := by
    dsimp only [A_op]
    rw [dual_comp,dual_comp,hsH,hsτ,LinearMap.comp_assoc]
  have hAH : A_op ∘ₗ H_0 = A_op := by
    dsimp only [A_op]
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,hH]
  have hHA : H_0 ∘ₗ A_op = A_op := by
    dsimp only [A_op]
    rw [← LinearMap.comp_assoc,hH]
  have hB_eq : B = H_0 - H_0 ∘ₗ C_0 ∘ₗ H_0 := by
    dsimp only [B]
    rw [hNdef,LinearMap.sub_comp,LinearMap.comp_sub,← LinearMap.comp_assoc,hHS,hH]
  have hABA : A_op ∘ₗ B ∘ₗ A_op = A_op ∘ₗ A_op - dualMap (C_0 ∘ₗ A_op) ∘ₗ (C_0 ∘ₗ A_op) := by
    have hnorm : dualMap (C_0 ∘ₗ A_op) ∘ₗ (C_0 ∘ₗ A_op) = A_op ∘ₗ C_0 ∘ₗ A_op := by
      rw [dual_comp,hsA,hsC]
      calc
        (A_op ∘ₗ C_0) ∘ₗ (C_0 ∘ₗ A_op) = A_op ∘ₗ (C_0 ∘ₗ C_0) ∘ₗ A_op := by
          simp only [LinearMap.comp_assoc]
        _ = A_op ∘ₗ C_0 ∘ₗ A_op := by rw [hC]
    rw [hnorm,hB_eq,LinearMap.sub_comp,LinearMap.comp_sub,hHA]
    have hmid : A_op ∘ₗ (H_0 ∘ₗ C_0 ∘ₗ H_0) ∘ₗ A_op = A_op ∘ₗ C_0 ∘ₗ A_op := by
      calc
        A_op ∘ₗ (H_0 ∘ₗ C_0 ∘ₗ H_0) ∘ₗ A_op = (A_op ∘ₗ H_0) ∘ₗ C_0 ∘ₗ (H_0 ∘ₗ A_op) := by
          simp only [LinearMap.comp_assoc]
        _ = A_op ∘ₗ C_0 ∘ₗ A_op := by rw [hAH,hHA]
    rw [hmid]
  have hdef : tr (A_op ∘ₗ B ∘ₗ A_op) = tr (A_op ∘ₗ A_op) - entryNorm (C_0 ∘ₗ A_op) := by
    rw [hABA,map_sub,← norm_trace]
  have hbound : entryNorm (C_0 ∘ₗ A_op) ≤ tr C - tr (C ∘ₗ C) := by
    have h1 : dualMap (C_0 ∘ₗ A_op) = H_0 ∘ₗ (τ_0 ∘ₗ H_0 ∘ₗ C_0) := by
      rw [dual_comp,hsA,hsC]
      simp only [A_op,LinearMap.comp_assoc]
    have h2 : entryNorm (C_0 ∘ₗ A_op) ≤ entryNorm (τ_0 ∘ₗ H_0 ∘ₗ C_0) := by
      rw [← norm_dual,h1]
      exact norm_shrinks hH hsH _
    have h3 : entryNorm (τ_0 ∘ₗ H_0 ∘ₗ C_0) = tr C - tr (C ∘ₗ C) := by
      rw [norm_trace,dual_comp,dual_comp,hsC,hsH,hsτ]
      have hHH : H_0 ∘ₗ H_0 ∘ₗ C_0 = H_0 ∘ₗ C_0 := by
        rw [← LinearMap.comp_assoc,hH]
      have hstep : ((C_0 ∘ₗ H_0) ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ H_0 ∘ₗ C_0) = C - C ∘ₗ C := by
        calc
          ((C_0 ∘ₗ H_0) ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ H_0 ∘ₗ C_0) =
              C_0 ∘ₗ H_0 ∘ₗ (τ_0 ∘ₗ τ_0) ∘ₗ H_0 ∘ₗ C_0 := by
                simp only [LinearMap.comp_assoc]
          _ = C_0 ∘ₗ H_0 ∘ₗ (S_0 - C_0) ∘ₗ H_0 ∘ₗ C_0 := by rw [hτ2,hNdef]
          _ = C_0 ∘ₗ (H_0 ∘ₗ S_0) ∘ₗ H_0 ∘ₗ C_0 -
                C_0 ∘ₗ H_0 ∘ₗ (C_0 ∘ₗ C_0) ∘ₗ H_0 ∘ₗ C_0 := by
                  rw [hC]
                  simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.comp_assoc]
          _ = C - C ∘ₗ C := by
                rw [hHS,hHH]
                simp only [C,LinearMap.comp_assoc]
      rw [hstep,map_sub]
    linarith
  exact ⟨hdef,by linarith⟩

omit [Fintype V] [DecidableEq V] in
lemma tr_left_add_cube (S X_op Y_op : End') :
    tr (S ∘ₗ (X_op + Y_op) ∘ₗ (X_op + Y_op) ∘ₗ (X_op + Y_op)) =
      tr (S ∘ₗ X_op ∘ₗ X_op ∘ₗ X_op) + tr (S ∘ₗ X_op ∘ₗ X_op ∘ₗ Y_op) +
        tr (S ∘ₗ X_op ∘ₗ Y_op ∘ₗ X_op) + tr (S ∘ₗ X_op ∘ₗ Y_op ∘ₗ Y_op) +
        tr (S ∘ₗ Y_op ∘ₗ X_op ∘ₗ X_op) + tr (S ∘ₗ Y_op ∘ₗ X_op ∘ₗ Y_op) +
        tr (S ∘ₗ Y_op ∘ₗ Y_op ∘ₗ X_op) + tr (S ∘ₗ Y_op ∘ₗ Y_op ∘ₗ Y_op) := by
  simp only [LinearMap.add_comp,LinearMap.comp_add,map_add]
  ring

omit [DecidableEq V] in
lemma hm_tr_S_cube_abstract (S_0 N_0 τ_0 S HM : End')
    (hHM : HM = (1/2 : ℚ) • (τ_0 ∘ₗ S + S ∘ₗ τ_0))
    (hS2 : S ∘ₗ S = S_0)
    (hNτ : N_0 ∘ₗ τ_0 = τ_0) (hτN : τ_0 ∘ₗ N_0 = τ_0) (hτ2 : τ_0 ∘ₗ τ_0 = N_0)
    (hS0τ : S_0 ∘ₗ τ_0 = τ_0) (hτS0 : τ_0 ∘ₗ S_0 = τ_0) :
    tr (S ∘ₗ HM ∘ₗ HM ∘ₗ HM) =
      (3/4 : ℚ) * tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) + (1/4 : ℚ) * tr τ_0 := by
  have h1 : tr (S ∘ₗ HM ∘ₗ HM ∘ₗ HM) =
      (1/8 : ℚ) * tr (S ∘ₗ (τ_0 ∘ₗ S + S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S + S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S + S ∘ₗ τ_0)) := by
    rw [hHM]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,smul_eq_mul]
    ring
  rw [h1,tr_left_add_cube]
  have hSY : S ∘ₗ (S ∘ₗ τ_0) = τ_0 := by rw [← LinearMap.comp_assoc,hS2,hS0τ]
  have hXS : (τ_0 ∘ₗ S) ∘ₗ S = τ_0 := by rw [LinearMap.comp_assoc,hS2,hτS0]
  have hXY : (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) = N_0 := by
    calc
      (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) = τ_0 ∘ₗ (S ∘ₗ S) ∘ₗ τ_0 := by simp only [LinearMap.comp_assoc]
      _ = N_0 := by rw [hS2,hS0τ,hτ2]
  have hYX : (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) = S ∘ₗ N_0 ∘ₗ S := by
    calc
      (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) = S ∘ₗ (τ_0 ∘ₗ τ_0) ∘ₗ S := by simp only [LinearMap.comp_assoc]
      _ = S ∘ₗ N_0 ∘ₗ S := by rw [hτ2]
  have ht1 : tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) =
          tr (((τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) ∘ₗ S) := LinearMap.trace_comp_comm' _ _
      _ = tr ((τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ S)) := by simp only [LinearMap.comp_assoc]
      _ = tr (((τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) ∘ₗ τ_0) := by rw [hXS]; simp only [LinearMap.comp_assoc]
      _ = tr (τ_0 ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S))) := LinearMap.trace_comp_comm' _ _
      _ = tr ((τ_0 ∘ₗ τ_0) ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by simp only [LinearMap.comp_assoc]
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by rw [hτ2]
  have ht2 : tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) =
          tr ((S ∘ₗ τ_0 ∘ₗ S) ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0))) := by simp only [LinearMap.comp_assoc]
      _ = tr (((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) ∘ₗ (S ∘ₗ τ_0 ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by rw [hXY]
  have ht3 : tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S)) = tr τ_0 := by
    calc
      tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S)) =
          tr ((S ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) ∘ₗ τ_0) ∘ₗ S) := by simp only [LinearMap.comp_assoc]
      _ = tr (S ∘ₗ (S ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) ∘ₗ τ_0)) := LinearMap.trace_comp_comm' _ _
      _ = tr ((S ∘ₗ S) ∘ₗ (N_0 ∘ₗ τ_0)) := by rw [hXY]; simp only [LinearMap.comp_assoc]
      _ = tr τ_0 := by rw [hS2,hNτ,hS0τ]
  have ht4 : tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0)) =
          tr ((S ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) ∘ₗ S) ∘ₗ τ_0) := by simp only [LinearMap.comp_assoc]
      _ = tr ((S ∘ₗ N_0 ∘ₗ S) ∘ₗ τ_0) := by rw [hXY]
      _ = tr (τ_0 ∘ₗ (S ∘ₗ N_0 ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
      _ = tr ((τ_0 ∘ₗ S) ∘ₗ (N_0 ∘ₗ S)) := by simp only [LinearMap.comp_assoc]
      _ = tr ((N_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by simp only [LinearMap.comp_assoc]
  have ht5 : tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) =
          tr ((S ∘ₗ (S ∘ₗ τ_0)) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) := by simp only [LinearMap.comp_assoc]
      _ = tr ((τ_0 ∘ₗ τ_0) ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by rw [hSY]; simp only [LinearMap.comp_assoc]
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by rw [hτ2]
  have ht6 : tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) = tr τ_0 := by
    calc
      tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0)) =
          tr ((S ∘ₗ (S ∘ₗ τ_0)) ∘ₗ ((τ_0 ∘ₗ S) ∘ₗ (S ∘ₗ τ_0))) := by simp only [LinearMap.comp_assoc]
      _ = tr (τ_0 ∘ₗ N_0) := by rw [hSY,hXY]
      _ = tr τ_0 := by rw [hτN]
  have ht7 : tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S)) =
          tr ((S ∘ₗ (S ∘ₗ τ_0)) ∘ₗ ((S ∘ₗ τ_0) ∘ₗ (τ_0 ∘ₗ S))) := by simp only [LinearMap.comp_assoc]
      _ = tr (τ_0 ∘ₗ (S ∘ₗ N_0 ∘ₗ S)) := by rw [hSY,hYX]
      _ = tr ((τ_0 ∘ₗ S) ∘ₗ (N_0 ∘ₗ S)) := by simp only [LinearMap.comp_assoc]
      _ = tr ((N_0 ∘ₗ S) ∘ₗ (τ_0 ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by simp only [LinearMap.comp_assoc]
  have ht8 : tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0)) = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by
    calc
      tr (S ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0)) =
          tr ((S ∘ₗ (S ∘ₗ τ_0)) ∘ₗ (S ∘ₗ τ_0) ∘ₗ (S ∘ₗ τ_0)) := by simp only [LinearMap.comp_assoc]
      _ = tr ((τ_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) ∘ₗ τ_0) := by rw [hSY]; simp only [LinearMap.comp_assoc]
      _ = tr (τ_0 ∘ₗ (τ_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
      _ = tr ((τ_0 ∘ₗ τ_0) ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by simp only [LinearMap.comp_assoc]
      _ = tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) := by rw [hτ2]
  rw [ht1,ht2,ht3,ht4,ht5,ht6,ht7,ht8]
  ring

omit [DecidableEq V] in
lemma hm_cubic_identity_abstract (S_0 N_0 τ_0 H_0 S HM A_op : End')
    (hS : S = (2 : ℚ) • H_0 - S_0)
    (hHM : HM = (1/2 : ℚ) • (τ_0 ∘ₗ S + S ∘ₗ τ_0))
    (hA : A_op = H_0 ∘ₗ τ_0 ∘ₗ H_0)
    (hS0 : S_0 ∘ₗ S_0 = S_0)
    (hH : H_0 ∘ₗ H_0 = H_0) (hHS0 : H_0 ∘ₗ S_0 = H_0) (hS0H : S_0 ∘ₗ H_0 = H_0)
    (hNτ : N_0 ∘ₗ τ_0 = τ_0) (hτN : τ_0 ∘ₗ N_0 = τ_0) (hτ2 : τ_0 ∘ₗ τ_0 = N_0)
    (hS0τ : S_0 ∘ₗ τ_0 = τ_0) (hτS0 : τ_0 ∘ₗ S_0 = τ_0) :
    H_0 ∘ₗ HM = A_op ∧ HM ∘ₗ H_0 = A_op ∧
      tr (A_op ∘ₗ A_op ∘ₗ A_op) =
        (1/2 : ℚ) * tr (HM ∘ₗ HM ∘ₗ HM) + (3/8 : ℚ) * tr (N_0 ∘ₗ S ∘ₗ τ_0 ∘ₗ S) +
          (1/8 : ℚ) * tr τ_0 := by
  have hS2 : S ∘ₗ S = S_0 := by
    rw [hS]
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,LinearMap.comp_smul,
      hH,hHS0,hS0H,hS0]
    module
  have hS0S : S_0 ∘ₗ S = S := by
    rw [hS]
    simp only [LinearMap.comp_sub,LinearMap.comp_smul,hS0H,hS0]
  have hHS : H_0 ∘ₗ S = H_0 := by
    rw [hS]
    simp only [LinearMap.comp_sub,LinearMap.comp_smul,hH,hHS0]
    module
  have hSH : S ∘ₗ H_0 = H_0 := by
    rw [hS]
    simp only [LinearMap.sub_comp,LinearMap.smul_comp,hH,hS0H]
    module
  have hH_split : H_0 = (1/2 : ℚ) • (S_0 + S) := by
    rw [hS]
    module
  have hH_HM : H_0 ∘ₗ HM = A_op := by
    rw [hHM,hA]
    have hHSτ : H_0 ∘ₗ S ∘ₗ τ_0 = H_0 ∘ₗ τ_0 := by rw [← LinearMap.comp_assoc,hHS]
    have h1 : H_0 ∘ₗ τ_0 ∘ₗ S = (2 : ℚ) • (H_0 ∘ₗ τ_0 ∘ₗ H_0) - H_0 ∘ₗ τ_0 := by
      rw [hS]
      simp only [LinearMap.comp_sub,LinearMap.comp_smul,hτS0]
    rw [LinearMap.comp_smul,LinearMap.comp_add,hHSτ,h1]
    module
  have hHM_H : HM ∘ₗ H_0 = A_op := by
    rw [hHM,hA]
    rw [LinearMap.smul_comp,LinearMap.add_comp,LinearMap.comp_assoc,hSH]
    have h1 : (S ∘ₗ τ_0) ∘ₗ H_0 = (2 : ℚ) • (H_0 ∘ₗ τ_0 ∘ₗ H_0) - τ_0 ∘ₗ H_0 := by
      rw [hS]
      simp only [LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.comp_assoc,hS0τ]
    rw [h1]
    module
  have hS0_HM : S_0 ∘ₗ HM = HM := by
    rw [hHM]
    simp only [LinearMap.comp_smul,LinearMap.comp_add,← LinearMap.comp_assoc,hS0τ,hS0S]
  have hcomm : HM ∘ₗ H_0 = H_0 ∘ₗ HM := hHM_H.trans hH_HM.symm
  have hA3 : A_op ∘ₗ A_op ∘ₗ A_op = H_0 ∘ₗ HM ∘ₗ HM ∘ₗ HM := by
    have hA_HM : A_op ∘ₗ HM = H_0 ∘ₗ HM ∘ₗ HM := by
      rw [← hH_HM,LinearMap.comp_assoc]
    have hA2 : A_op ∘ₗ A_op = H_0 ∘ₗ HM ∘ₗ HM := by
      calc
        A_op ∘ₗ A_op = A_op ∘ₗ (H_0 ∘ₗ HM) := by rw [hH_HM]
        _ = (A_op ∘ₗ H_0) ∘ₗ HM := by rw [← LinearMap.comp_assoc]
        _ = A_op ∘ₗ HM := by
              have hAH : A_op ∘ₗ H_0 = A_op := by
                rw [hA,LinearMap.comp_assoc,LinearMap.comp_assoc,hH]
              rw [hAH]
        _ = H_0 ∘ₗ HM ∘ₗ HM := hA_HM
    calc
      A_op ∘ₗ A_op ∘ₗ A_op = (A_op ∘ₗ A_op) ∘ₗ A_op := by rw [← LinearMap.comp_assoc]
      _ = (H_0 ∘ₗ HM ∘ₗ HM) ∘ₗ (H_0 ∘ₗ HM) := by rw [hA2,hH_HM]
      _ = H_0 ∘ₗ HM ∘ₗ (HM ∘ₗ H_0) ∘ₗ HM := by simp only [LinearMap.comp_assoc]
      _ = H_0 ∘ₗ (HM ∘ₗ H_0) ∘ₗ HM ∘ₗ HM := by
            conv_lhs => rw [hcomm]
            simp only [LinearMap.comp_assoc]
      _ = (H_0 ∘ₗ H_0) ∘ₗ HM ∘ₗ HM ∘ₗ HM := by
            conv_lhs => rw [hcomm]
            simp only [LinearMap.comp_assoc]
      _ = H_0 ∘ₗ HM ∘ₗ HM ∘ₗ HM := by rw [hH]
  have htrA3 : tr (A_op ∘ₗ A_op ∘ₗ A_op) =
      (1/2 : ℚ) * tr (HM ∘ₗ HM ∘ₗ HM) + (1/2 : ℚ) * tr (S ∘ₗ HM ∘ₗ HM ∘ₗ HM) := by
    have hS0_HM3 : S_0 ∘ₗ HM ∘ₗ HM ∘ₗ HM = HM ∘ₗ HM ∘ₗ HM := by
      calc
        S_0 ∘ₗ HM ∘ₗ HM ∘ₗ HM = (S_0 ∘ₗ HM) ∘ₗ HM ∘ₗ HM := by simp only [LinearMap.comp_assoc]
        _ = HM ∘ₗ HM ∘ₗ HM := by rw [hS0_HM]
    rw [hA3]
    conv_lhs => rw [hH_split]
    rw [LinearMap.smul_comp,LinearMap.add_comp,hS0_HM3,map_smul,map_add,smul_eq_mul]
    ring
  have htrSHM3 := hm_tr_S_cube_abstract S_0 N_0 τ_0 S HM hHM hS2 hNτ hτN hτ2 hS0τ hτS0
  refine ⟨hH_HM,hHM_H,?_⟩
  rw [htrA3,htrSHM3]
  ring

theorem tau_cubic_sum (h : G.IsSRGWith 99 14 1 2) :
    let X_D := P ∘ₗ Q_H ∘ₗ P
    let Y_p := evenSignProjection G ∘ₗ Q_H ∘ₗ evenSignProjection G
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    tr (X_D ∘ₗ X_D ∘ₗ X_D) + tr (Y_p ∘ₗ Y_p ∘ₗ Y_p) =
      (1/4 : ℚ) * tr (B ∘ₗ B ∘ₗ B) + (3/4 : ℚ) * tr (A_op ∘ₗ B ∘ₗ A_op) := by
  intro X_D Y_p B A_op
  have hX : tr (X_D ∘ₗ X_D ∘ₗ X_D) =
      tr ((Q_H ∘ₗ P ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P ∘ₗ Q_H)) :=
    tr_cube_sandwich_comm P Q_H (sign_twice h) (harmonic_twice h)
  have hY : tr (Y_p ∘ₗ Y_p ∘ₗ Y_p) =
      tr ((Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H) ∘ₗ
        (Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H)) :=
    tr_cube_sandwich_comm (evenSignProjection G) Q_H (even_twice h) (harmonic_twice h)
  have hKD : Q_H ∘ₗ P ∘ₗ Q_H = (1/2 : ℚ) • (B - A_op) := by
    rw [sign_eq_half_sub]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.sub_comp,LinearMap.comp_sub,B,A_op]
  have hKE : Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H = (1/2 : ℚ) • (B + A_op) := by
    rw [even_eq_half_add]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.add_comp,LinearMap.comp_add,B,A_op]
  rw [hX,hY,hKD,hKE,tr_cube_half_sub,tr_cube_half_add]
  ring

theorem tau_cubic_diff (h : G.IsSRGWith 99 14 1 2) :
    let X_D := P ∘ₗ Q_H ∘ₗ P
    let Y_p := evenSignProjection G ∘ₗ Q_H ∘ₗ evenSignProjection G
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    tr (Y_p ∘ₗ Y_p ∘ₗ Y_p) - tr (X_D ∘ₗ X_D ∘ₗ X_D) =
      (3/4 : ℚ) * tr (B ∘ₗ B ∘ₗ A_op) + (1/4 : ℚ) * tr (A_op ∘ₗ A_op ∘ₗ A_op) := by
  intro X_D Y_p B A_op
  have hX : tr (X_D ∘ₗ X_D ∘ₗ X_D) =
      tr ((Q_H ∘ₗ P ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P ∘ₗ Q_H)) :=
    tr_cube_sandwich_comm P Q_H (sign_twice h) (harmonic_twice h)
  have hY : tr (Y_p ∘ₗ Y_p ∘ₗ Y_p) =
      tr ((Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H) ∘ₗ
        (Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H)) :=
    tr_cube_sandwich_comm (evenSignProjection G) Q_H (even_twice h) (harmonic_twice h)
  have hKD : Q_H ∘ₗ P ∘ₗ Q_H = (1/2 : ℚ) • (B - A_op) := by
    rw [sign_eq_half_sub]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.sub_comp,LinearMap.comp_sub,B,A_op]
  have hKE : Q_H ∘ₗ evenSignProjection G ∘ₗ Q_H = (1/2 : ℚ) • (B + A_op) := by
    rw [even_eq_half_add]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.add_comp,LinearMap.comp_add,B,A_op]
  rw [hX,hY,hKD,hKE,tr_cube_half_sub,tr_cube_half_add]
  ring

theorem tau_cubic_orth_extension (h : G.IsSRGWith 99 14 1 2) (P_Th : End')
    (hpTh : P_Th ∘ₗ P_Th = P_Th) (h1 : P_Th ∘ₗ P = 0) (h2 : P ∘ₗ P_Th = 0) :
    let P_W := P + P_Th
    let T := P_W ∘ₗ Q_H ∘ₗ P_W
    let B_th := Q_H ∘ₗ (nonedgeProjection G + (2 : ℚ) • P_Th) ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    tr (T ∘ₗ T ∘ₗ T) =
      (1/8 : ℚ) * (tr (B_th ∘ₗ B_th ∘ₗ B_th) - 3 * tr (B_th ∘ₗ B_th ∘ₗ A_op) +
        3 * tr (A_op ∘ₗ B_th ∘ₗ A_op) - tr (A_op ∘ₗ A_op ∘ₗ A_op)) := by
  intro P_W T B_th A_op
  have hpW : P_W ∘ₗ P_W = P_W := by
    dsimp only [P_W]
    simp only [LinearMap.add_comp,LinearMap.comp_add,sign_twice h,hpTh,h1,h2,add_zero,zero_add]
  have hT : tr (T ∘ₗ T ∘ₗ T) =
      tr ((Q_H ∘ₗ P_W ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P_W ∘ₗ Q_H) ∘ₗ (Q_H ∘ₗ P_W ∘ₗ Q_H)) :=
    tr_cube_sandwich_comm P_W Q_H hpW (harmonic_twice h)
  have hPW_split : P_W = (1/2 : ℚ) • ((nonedgeProjection G + (2 : ℚ) • P_Th) - squareSwap G) := by
    dsimp only [P_W]
    rw [sign_eq_half_sub]
    module
  have hKW : Q_H ∘ₗ P_W ∘ₗ Q_H = (1/2 : ℚ) • (B_th - A_op) := by
    rw [hPW_split]
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.sub_comp,LinearMap.comp_sub,
      B_th,A_op]
  rw [hT,hKW,tr_cube_half_sub]

lemma close_comp_thin (h : G.IsSRGWith 99 14 1 2) :
    closeProjection G ∘ₗ thinProjection G = thinProjection G :=
  LinearMap.ext fun X => close_proj.map_id _ (thin_mem h X).close

lemma sign_comp_thin (h : G.IsSRGWith 99 14 1 2) :
    P ∘ₗ thinProjection G = 0 := by
  calc
    P ∘ₗ thinProjection G = P ∘ₗ (closeProjection G ∘ₗ thinProjection G) := by
      rw [close_comp_thin h]
    _ = (P ∘ₗ closeProjection G) ∘ₗ thinProjection G := by rw [← LinearMap.comp_assoc]
    _ = 0 := by rw [sign_comp_close h,LinearMap.zero_comp]

lemma thin_comp_sign (h : G.IsSRGWith 99 14 1 2) :
    thinProjection G ∘ₗ P = 0 := by
  have t := congrArg dualMap (sign_comp_thin h)
  have z : dualMap (0 : End') = 0 := dual_unique fun _ _ => by simp [entryPair]
  rwa [dual_comp,thin_dual,sign_dual_eq h,z] at t

theorem tau_cubic_thin (h : G.IsSRGWith 99 14 1 2) :
    let P_W := P + thinProjection G
    let T := P_W ∘ₗ Q_H ∘ₗ P_W
    let B_th := Q_H ∘ₗ (nonedgeProjection G + (2 : ℚ) • thinProjection G) ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    tr (T ∘ₗ T ∘ₗ T) =
      (1/8 : ℚ) * (tr (B_th ∘ₗ B_th ∘ₗ B_th) - 3 * tr (B_th ∘ₗ B_th ∘ₗ A_op) +
        3 * tr (A_op ∘ₗ B_th ∘ₗ A_op) - tr (A_op ∘ₗ A_op ∘ₗ A_op)) :=
  tau_cubic_orth_extension h (thinProjection G) (thin_twice h) (thin_comp_sign h) (sign_comp_thin h)

theorem tau_aba_defect (h : G.IsSRGWith 99 14 1 2) :
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    tr (A_op ∘ₗ B ∘ₗ A_op) = tr (A_op ∘ₗ A_op) - entryNorm (closeProjection G ∘ₗ A_op) :=
  (aba_defect_abstract (symmetrize V) (closeProjection G) (nonedgeProjection G) (squareSwap G) Q_H
    rfl close_twice close_dual (squareSwap_twice h) (swap_dual h) (harmonic_twice h) harmonic_dual
    (harmonic_comp_symmetrize h)).1

theorem tau_aba_lower (h : G.IsSRGWith 99 14 1 2) :
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    let C := closeProjection G ∘ₗ Q_H ∘ₗ closeProjection G
    tr (A_op ∘ₗ A_op) - (tr C - tr (C ∘ₗ C)) ≤ tr (A_op ∘ₗ B ∘ₗ A_op) :=
  (aba_defect_abstract (symmetrize V) (closeProjection G) (nonedgeProjection G) (squareSwap G) Q_H
    rfl close_twice close_dual (squareSwap_twice h) (swap_dual h) (harmonic_twice h) harmonic_dual
    (harmonic_comp_symmetrize h)).2

theorem tau_b_cubic_lower (h : G.IsSRGWith 99 14 1 2) :
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    (tr (B ∘ₗ B)) ^ 2 ≤ tr B * tr (B ∘ₗ B ∘ₗ B) :=
  tr_sq_sq_le_tr_mul_tr_cube (nonedgeProjection G) Q_H nonedge_twice nonedge_proj_dual
    (harmonic_twice h) harmonic_dual

theorem tau_sum_degree4_lower (h : G.IsSRGWith 99 14 1 2) :
    let X_D := P ∘ₗ Q_H ∘ₗ P
    let Y_p := evenSignProjection G ∘ₗ Q_H ∘ₗ evenSignProjection G
    let B := Q_H ∘ₗ nonedgeProjection G ∘ₗ Q_H
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    let C := closeProjection G ∘ₗ Q_H ∘ₗ closeProjection G
    (tr (B ∘ₗ B)) ^ 2 + 3 * tr B * (tr (A_op ∘ₗ A_op) - (tr C - tr (C ∘ₗ C))) ≤
      4 * tr B * (tr (X_D ∘ₗ X_D ∘ₗ X_D) + tr (Y_p ∘ₗ Y_p ∘ₗ Y_p)) := by
  intro X_D Y_p B A_op C
  have hsum := tau_cubic_sum h
  have hB3 := tau_b_cubic_lower h
  have hABA := tau_aba_lower h
  have hB_nn : 0 ≤ tr B := by
    have h1 : entryNorm (nonedgeProjection G ∘ₗ Q_H) = tr B := by
      rw [norm_trace,dual_comp,nonedge_proj_dual,harmonic_dual]
      calc
        tr ((Q_H ∘ₗ nonedgeProjection G) ∘ₗ (nonedgeProjection G ∘ₗ Q_H)) =
            tr (Q_H ∘ₗ (nonedgeProjection G ∘ₗ nonedgeProjection G) ∘ₗ Q_H) := by
              simp only [LinearMap.comp_assoc]
        _ = tr B := by rw [nonedge_twice]
    rw [← h1]
    exact entryNorm_nonneg _
  have hmul : 3 * tr B * (tr (A_op ∘ₗ A_op) - (tr C - tr (C ∘ₗ C))) ≤
      3 * tr B * tr (A_op ∘ₗ B ∘ₗ A_op) :=
    mul_le_mul_of_nonneg_left hABA (by linarith)
  have h4 : 4 * tr B * (tr (X_D ∘ₗ X_D ∘ₗ X_D) + tr (Y_p ∘ₗ Y_p ∘ₗ Y_p)) =
      tr B * tr (B ∘ₗ B ∘ₗ B) + 3 * tr B * tr (A_op ∘ₗ B ∘ₗ A_op) := by
    dsimp only [X_D,Y_p,B,A_op] at hsum ⊢
    rw [hsum]
    ring
  linarith

omit [Fintype V] in
lemma symmetrize_comp_nonedge : symmetrize V ∘ₗ nonedgeProjection G = nonedgeProjection G := by
  simp only [nonedgeProjection,LinearMap.comp_sub,symmetrize_twice,symmetrize_comp_close]

lemma nonedge_comp_symmetrize : nonedgeProjection G ∘ₗ symmetrize V = nonedgeProjection G := by
  simp only [nonedgeProjection,LinearMap.sub_comp,symmetrize_twice,close_comp_symmetrize]

lemma symmetrize_comp_swap (h : G.IsSRGWith 99 14 1 2) :
    symmetrize V ∘ₗ squareSwap G = squareSwap G := by
  calc
    symmetrize V ∘ₗ squareSwap G = symmetrize V ∘ₗ (nonedgeProjection G ∘ₗ squareSwap G) := by
      rw [nonedge_comp_swap h]
    _ = (symmetrize V ∘ₗ nonedgeProjection G) ∘ₗ squareSwap G := by rw [← LinearMap.comp_assoc]
    _ = squareSwap G := by rw [symmetrize_comp_nonedge,nonedge_comp_swap h]

lemma swap_comp_symmetrize (h : G.IsSRGWith 99 14 1 2) :
    squareSwap G ∘ₗ symmetrize V = squareSwap G := by
  have t := congrArg dualMap (symmetrize_comp_swap h)
  rwa [dual_comp,swap_dual h,symmetrize_dual] at t

theorem swap_trace_zero (h : G.IsSRGWith 99 14 1 2) : tr (squareSwap G) = 0 := by
  have hdef : squareSwap G = symmetrize V - closeProjection G - (2 : ℚ) • P := by
    simp only [squareSwap,evenSignProjection,nonedgeProjection]
    module
  rw [hdef,map_sub,map_sub,map_smul,smul_eq_mul,symmetrize_proj.trace,close_proj.trace,
    (sign_proj h).trace,sym_dimension h,close_dimension h,signs_dimension h]
  norm_num

theorem hm_comm_harmonic (h : G.IsSRGWith 99 14 1 2) :
    Q_H ∘ₗ swapReflectionAvg G = Q_H ∘ₗ squareSwap G ∘ₗ Q_H ∧
      swapReflectionAvg G ∘ₗ Q_H = Q_H ∘ₗ squareSwap G ∘ₗ Q_H :=
  let res := hm_cubic_identity_abstract (symmetrize V) (nonedgeProjection G) (squareSwap G) Q_H
    (harmonicReflection G) (swapReflectionAvg G) (Q_H ∘ₗ squareSwap G ∘ₗ Q_H)
    rfl rfl rfl
    symmetrize_twice (harmonic_twice h) (harmonic_comp_symmetrize h) (symmetrize_comp_harmonic h)
    (nonedge_comp_swap h) (swap_comp_nonedge h) (squareSwap_twice h)
    (symmetrize_comp_swap h) (swap_comp_symmetrize h)
  ⟨res.1,res.2.1⟩

theorem hm_cubic_identity (h : G.IsSRGWith 99 14 1 2) :
    let A_op := Q_H ∘ₗ squareSwap G ∘ₗ Q_H
    let HM := swapReflectionAvg G
    let S := harmonicReflection G
    tr (A_op ∘ₗ A_op ∘ₗ A_op) =
      (1/2 : ℚ) * tr (HM ∘ₗ HM ∘ₗ HM) +
        (3/8 : ℚ) * tr (nonedgeProjection G ∘ₗ S ∘ₗ squareSwap G ∘ₗ S) := by
  intro A_op HM S
  have res := (hm_cubic_identity_abstract (symmetrize V) (nonedgeProjection G) (squareSwap G) Q_H
    S HM A_op rfl rfl rfl
    symmetrize_twice (harmonic_twice h) (harmonic_comp_symmetrize h) (symmetrize_comp_harmonic h)
    (nonedge_comp_swap h) (swap_comp_nonedge h) (squareSwap_twice h)
    (symmetrize_comp_swap h) (swap_comp_symmetrize h)).2.2
  rw [res,swap_trace_zero h]
  ring

theorem signs_ker_harmonic (h : G.IsSRGWith 99 14 1 2) :
    signs G ⊓ LinearMap.ker (harmonicProjection G) = squareSpace G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨p,q⟩
    have o : Opposed G X := p
    let f : V → ℚ := loads V X
    have hsum : ∑ i, f i = 0 := by
      simp only [f,loads_apply]
      have t : (∑ i, ∑ j, X i j) = (X * J).trace := by
        simp only [Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,Matrix.of_apply,mul_one]
      have z : (X * J).trace = 0 := by
        have s : J = (1 : Matrix V V ℚ) + A + nonedgeUnit G := by simp [nonedgeUnit]
        rw [s,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,Matrix.mul_one,
          show X.trace = 0 by simp [Matrix.trace,o.diag],vanishing_adj o.edge,zero_add,zero_add]
        have u := dual_orthogonal (nonedge_dual h)
          (Submodule.mem_sup_left (Submodule.mem_sup_left (show X ∈ signs G from o)))
        rwa [trace_mul_comm] at u
      rw [t,z]
    let Mf : Matrix V V ℚ := Matrix.of fun i _ => f i
    let L : Matrix V V ℚ := (1/99 : ℚ) • (Mf + Mfᵀ)
    have hLs : L.IsSymm := by
      change ((1/99 : ℚ) • (Mf + Mfᵀ))ᵀ = (1/99 : ℚ) • (Mf + Mfᵀ)
      rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
    have hL_loads : loads V L = f := by
      funext i
      simp only [L,Mf,loads_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,
        Matrix.of_apply,smul_eq_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,h.card,
        nsmul_eq_mul,hsum,add_zero]
      ring
    have hcolE (j : V) : ∑ k, E k j = 0 := by
      have hJE : J * E = 0 := by
        have t := projOne_mul_projE h
        rw [projOne,Matrix.smul_mul] at t
        exact (smul_eq_zero.mp t).resolve_left (by norm_num)
      have e := congrArg (fun M => M j j) hJE
      simpa only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,Matrix.zero_apply] using e
    have hcolF (j : V) : ∑ k, F k j = 0 := by
      have hJF : J * F = 0 := by
        have t := projOne_mul_projF h
        rw [projOne,Matrix.smul_mul] at t
        exact (smul_eq_zero.mp t).resolve_left (by norm_num)
      have e := congrArg (fun M => M j j) hJF
      simpa only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,Matrix.zero_apply] using e
    have hMfE : Mf * E = 0 := by
      ext i j
      simp only [Mf,Matrix.mul_apply,Matrix.of_apply,Matrix.zero_apply,← mul_sum,hcolE j,mul_zero]
    have hMfF : Mf * F = 0 := by
      ext i j
      simp only [Mf,Matrix.mul_apply,Matrix.of_apply,Matrix.zero_apply,← mul_sum,hcolF j,mul_zero]
    have hEMfT : E * Mfᵀ = 0 := by
      have t := congrArg transpose hMfE
      rwa [transpose_mul,projE_transpose,transpose_zero] at t
    have hFMfT : F * Mfᵀ = 0 := by
      have t := congrArg transpose hMfF
      rwa [transpose_mul,projF_transpose,transpose_zero] at t
    have hQL : Q_H L = 0 := by
      rw [harmonic_apply_symm hLs]
      dsimp only [L]
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_assoc E Mf E,hMfE,Matrix.mul_zero,hEMfT,Matrix.zero_mul,
        Matrix.mul_assoc F Mf F,hMfF,Matrix.mul_zero,hFMfT,Matrix.zero_mul]
      simp
    have hXL_c : X - L ∈ centeredSym V :=
      ⟨o.symm.sub hLs,LinearMap.mem_ker.mpr (by rw [map_sub,hL_loads]; exact sub_self f)⟩
    have hXL_m : X - L ∈ mixed G := by
      have sp := centered_sym_split (G := G) hXL_c
      have hQXL : Q_H (X - L) = 0 := by
        rw [map_sub,show Q_H X = 0 from q,hQL,sub_self]
      rw [hQXL,zero_add] at sp
      rw [← sp]
      exact (symCross_proj h).map_mem (X - L)
    have hshift : shift G X = shift G L :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hXL_m.2)
    have hdeg (i : V) : ∑ k, A i k = 14 := by
      have e := congrArg (fun M => M i i) (adjMatrix_mul_ones h)
      simpa only [Matrix.mul_apply,onesMatrix,Matrix.smul_apply,Matrix.of_apply,mul_one,
        smul_eq_mul] using e
    have hAf : A *ᵥ f = (-15 : ℚ) • f := by
      funext i
      have hd := congrArg (fun M => M i i) hshift
      have hXii : shift G X i i = 0 := by
        rw [shift_apply,Matrix.add_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,
          o.diag i,add_zero]
        have z1 : ∑ k, A i k * X k i = 0 := sum_eq_zero fun k _ => by
          by_cases a : G.Adj i k
          · rw [o.edge a.symm,mul_zero]
          · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right a,zero_mul]
        have z2 : ∑ k, X i k * A k i = 0 := sum_eq_zero fun k _ => by
          by_cases a : G.Adj k i
          · rw [o.edge a.symm,zero_mul]
          · rw [_root_.SimpleGraph.adjMatrix_apply,ite_eq_right a,mul_zero]
        rw [z1,z2,add_zero]
      have hLii : shift G L i i = (2/99 : ℚ) * ((A *ᵥ f) i + 15 * f i) := by
        have hAL : (A * L) i i = (1/99 : ℚ) * ((A *ᵥ f) i + 14 * f i) := by
          simp only [L,Mf,Matrix.mul_apply,Matrix.smul_apply,Matrix.add_apply,
            Matrix.transpose_apply,Matrix.of_apply,smul_eq_mul,mulVec,dotProduct]
          have e1 : (∑ k, A i k * ((1/99 : ℚ) * (f k + f i))) =
              (1/99 : ℚ) * ((∑ k, A i k * f k) + (∑ k, A i k) * f i) := by
            rw [sum_mul,← sum_add_distrib,mul_sum]
            refine sum_congr rfl fun k _ => by ring
          rw [e1,hdeg i]
        have hLA : (L * A) i i = (A * L) i i := by
          have t := congrArg (fun M => M i i) (transpose_mul A L)
          rw [transpose_apply,hLs.eq,TriangleForest.adjMatrix_transpose] at t
          exact t.symm
        have hL0 : L i i = (2/99 : ℚ) * f i := by
          simp only [L,Mf,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,
            Matrix.of_apply,smul_eq_mul]
          ring
        rw [shift_apply,Matrix.add_apply,Matrix.add_apply,hLA,hAL,hL0]
        ring
      rw [hXii,hLii] at hd
      simp only [Pi.smul_apply,smul_eq_mul]
      linarith
    have hf0 : f = 0 := by
      have hP1 : projOne V *ᵥ f = 0 := by
        funext i
        simp only [projOne,onesMatrix,mulVec,dotProduct,Matrix.smul_apply,Matrix.of_apply,
          smul_eq_mul,mul_one,Pi.zero_apply,← mul_sum,hsum,mul_zero]
      have hPE : E *ᵥ f = 0 := by
        have h1 : (E * A) *ᵥ f = (3 : ℚ) • (E *ᵥ f) := by
          rw [projE_mul_adjMatrix h,Matrix.smul_mulVec]
        have h2 : (E * A) *ᵥ f = (-15 : ℚ) • (E *ᵥ f) := by
          rw [← mulVec_mulVec,hAf,mulVec_smul]
        funext i
        have hi := congrFun (h1.symm.trans h2) i
        simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi ⊢
        linarith
      have hPF : F *ᵥ f = 0 := by
        have h1 : (F * A) *ᵥ f = (-4 : ℚ) • (F *ᵥ f) := by
          rw [projF_mul_adjMatrix h,Matrix.smul_mulVec]
        have h2 : (F * A) *ᵥ f = (-15 : ℚ) • (F *ᵥ f) := by
          rw [← mulVec_mulVec,hAf,mulVec_smul]
        funext i
        have hi := congrFun (h1.symm.trans h2) i
        simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi ⊢
        linarith
      have hid := congrArg (fun M => M *ᵥ f) (projOne_add_projE_add_projF (G := G))
      rw [add_mulVec,add_mulVec,one_mulVec,hP1,hPE,hPF,add_zero,add_zero] at hid
      exact hid.symm
    have hXc : X ∈ centeredSigns G := ⟨p,LinearMap.mem_ker.mpr hf0⟩
    rw [← centered_signs_ker_harmonic h]
    exact ⟨hXc,q⟩
  · intro X p
    have hp : X ∈ centeredSigns G ⊓ LinearMap.ker Q_H := by
      rw [centered_signs_ker_harmonic h]
      exact p
    exact ⟨hp.1.1,hp.2⟩

theorem evenSigns_inter_harmonic (h : G.IsSRGWith 99 14 1 2) :
    evenSigns G ⊓ harmonicSpace G = centeredDual G := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨he,hh⟩
    have hQX : Q_H X = X := (harmonic_proj h).map_id X hh
    have hEX : evenSignProjection G X = X := by
      obtain ⟨Y,rfl⟩ := he
      exact LinearMap.congr_fun (even_twice h) Y
    have hXc : X ∈ centeredSym V := hQX ▸ harmonic_centered h X
    have hXs : X.IsSymm := hXc.1
    have hcl0 : closeProjection G X = 0 := by
      have hce : closeProjection G ∘ₗ evenSignProjection G = 0 := by
        simp only [evenSignProjection,LinearMap.comp_sub,close_comp_nonedge,close_comp_sign h,
          sub_self]
      rw [← hEX]
      exact LinearMap.congr_fun hce X
    have hdiag (i : V) : X i i = 0 := by
      have e := congrArg (fun M => M i i) hcl0
      rw [close_apply,symmetrize_proj.map_id X hXs,Matrix.zero_apply] at e
      simpa using e
    have hedge : ∀ ⦃i j : V⦄, G.Adj i j → X i j = 0 := by
      intro i j a
      have e := congrArg (fun M => M i j) hcl0
      rw [close_apply,symmetrize_proj.map_id X hXs,Matrix.zero_apply] at e
      simpa [a] using e
    have hPX0 : P X = 0 := by
      rw [← hEX]
      exact LinearMap.congr_fun (sign_comp_even h) X
    have hcirc : ∀ ⦃i a j b : V⦄, circuit G i a j b → X i j = X a b :=
      fun _ _ _ _ => zero_projection_equal h hXs hPX0
    have hcomm : A * X = X * A := by
      have hX_ef : X = E * X * E + F * X * F :=
        hQX.symm.trans (harmonic_apply_symm hXs)
      have hAE : A * (E * X * E) = E * X * E * A := by
        calc
          A * (E * X * E) = (A * E) * X * E := by simp only [Matrix.mul_assoc]
          _ = (3 : ℚ) • (E * X * E) := by
                rw [adjMatrix_mul_projE h,Matrix.smul_mul,Matrix.smul_mul]
          _ = E * X * (E * A) := by
                rw [projE_mul_adjMatrix h,Matrix.mul_smul]
          _ = E * X * E * A := by simp only [Matrix.mul_assoc]
      have hAF : A * (F * X * F) = F * X * F * A := by
        calc
          A * (F * X * F) = (A * F) * X * F := by simp only [Matrix.mul_assoc]
          _ = (-4 : ℚ) • (F * X * F) := by
                rw [adjMatrix_mul_projF h,Matrix.smul_mul,Matrix.smul_mul]
          _ = F * X * (F * A) := by
                rw [projF_mul_adjMatrix h,Matrix.mul_smul]
          _ = F * X * F * A := by simp only [Matrix.mul_assoc]
      conv_lhs => rw [hX_ef]
      conv_rhs => rw [hX_ef]
      rw [Matrix.mul_add,Matrix.add_mul,hAE,hAF]
    have hsd : X ∈ squareDual G := (dual_iff h).mpr ⟨hXs,hdiag,hedge,hcirc,hcomm⟩
    refine ⟨hsd,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    rintro ⟨Y,hY⟩
    change (X * Y).trace = 0
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hY
    have hXJ : X * J = 0 := by
      ext i j
      rw [loads_ones,show loads V X = 0 from hXc.2,Pi.zero_apply,Matrix.zero_apply]
    rw [Matrix.mul_smul,trace_smul,nonedgeUnit,Matrix.mul_sub,Matrix.mul_sub,hXJ,Matrix.mul_one,
      trace_sub,trace_sub,trace_zero,vanishing_adj hedge,
      show X.trace = 0 by simp [Matrix.trace,hdiag],sub_zero,sub_zero,smul_zero]
  · rintro X ⟨hsd,hcd⟩
    obtain ⟨hXs,hdiag,hedge,hcirc,hcomm⟩ := (dual_iff h).mp hsd
    have hcl0 : closeProjection G X = 0 := by
      ext i j
      rw [close_apply,symmetrize_proj.map_id X hXs,Matrix.zero_apply]
      split
      · next m => rcases m with rfl|a; exact hdiag i; exact hedge a
      · rfl
    have hPX0 : P X = 0 := by
      ext i j
      by_cases m : j ∈ Diagonal.across G i
      · obtain ⟨a,b,c⟩ := circuit_of_across h m
        rw [sign_circuit h _ c,hXs.apply i j,hXs.apply a b,hcirc c,Matrix.zero_apply]
        ring
      · rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
    have hEX : evenSignProjection G X = X := by
      simp only [evenSignProjection,nonedgeProjection,LinearMap.sub_apply,
        symmetrize_proj.map_id X hXs,hcl0,hPX0,sub_zero]
    have hblk : ∀ {P_1 P_2 : Matrix V V ℚ} {c1 c2 : ℚ},
        P_1 * A = c1 • P_1 → A * P_2 = c2 • P_2 → c1 ≠ c2 → P_1 * X * P_2 = 0 := by
      intro P_1 P_2 c1 c2 h1 h2 hne
      have heq : c1 • (P_1 * X * P_2) = c2 • (P_1 * X * P_2) := by
        calc
          c1 • (P_1 * X * P_2) = (P_1 * A) * X * P_2 := by
            rw [h1,Matrix.smul_mul,Matrix.smul_mul]
          _ = P_1 * (A * X) * P_2 := by simp only [Matrix.mul_assoc]
          _ = P_1 * (X * A) * P_2 := by rw [hcomm]
          _ = P_1 * X * (A * P_2) := by simp only [Matrix.mul_assoc]
          _ = c2 • (P_1 * X * P_2) := by rw [h2,Matrix.mul_smul]
      ext i j
      have hi := congrArg (fun M => M i j) heq
      simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hi ⊢
      have hsub : (c1 - c2) * (P_1 * X * P_2) i j = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hEF : E * X * F = 0 := hblk (projE_mul_adjMatrix h) (adjMatrix_mul_projF h) (by norm_num)
    have hFE : F * X * E = 0 := by
      have t := congrArg transpose hEF
      rwa [transpose_mul,transpose_mul,projE_transpose,projF_transpose,hXs.eq,← Matrix.mul_assoc,
        transpose_zero] at t
    have h1E : projOne V * X * E = 0 :=
      hblk (projOne_mul_adjMatrix h) (adjMatrix_mul_projE h) (by norm_num)
    have hE1 : E * X * projOne V = 0 := by
      have t := congrArg transpose h1E
      rwa [transpose_mul,transpose_mul,projE_transpose,projOne_transpose,hXs.eq,← Matrix.mul_assoc,
        transpose_zero] at t
    have h1F : projOne V * X * F = 0 :=
      hblk (projOne_mul_adjMatrix h) (adjMatrix_mul_projF h) (by norm_num)
    have hF1 : F * X * projOne V = 0 := by
      have t := congrArg transpose h1F
      rwa [transpose_mul,transpose_mul,projF_transpose,projOne_transpose,hXs.eq,← Matrix.mul_assoc,
        transpose_zero] at t
    have h11 : projOne V * X * projOne V = 0 := by
      have hneu : (X * nonedgeUnit G).trace = 0 :=
        LinearMap.congr_fun (show pairing (Submodule.span ℚ {nonedgeUnit G}) X = 0 from hcd)
          ⟨nonedgeUnit G,Submodule.mem_span_singleton_self _⟩
      have htrJ : (X * J).trace = 0 := by
        have s : J = (1 : Matrix V V ℚ) + A + nonedgeUnit G := by simp [nonedgeUnit]
        rw [s,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,Matrix.mul_one,
          show X.trace = 0 by simp [Matrix.trace,hdiag],vanishing_adj hedge,hneu,add_zero,add_zero]
      have hJXJ : J * X * J = 0 := by
        ext i j
        have e : (J * X * J) i j = (X * J).trace := by
          simp only [Matrix.trace,diag_apply,Matrix.mul_apply,onesMatrix,Matrix.of_apply,
            one_mul,mul_one]
          rw [sum_comm]
        rw [e,htrJ,Matrix.zero_apply]
      rw [projOne,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,hJXJ,smul_zero,smul_zero]
    have hQX : Q_H X = X := by
      rw [harmonic_apply_symm hXs]
      have hid : (projOne V + E + F) * X * (projOne V + E + F) = X := by
        rw [projOne_add_projE_add_projF,Matrix.one_mul,Matrix.mul_one]
      conv_rhs => rw [← hid]
      simp only [Matrix.add_mul,Matrix.mul_add,h11,h1E,h1F,hE1,hEF,hF1,hFE,zero_add,add_zero]
    exact ⟨⟨X,hEX⟩,hQX ▸ (harmonic_proj h).map_mem X⟩

theorem hm_complement_identity (h : G.IsSRGWith 99 14 1 2) :
    symmetrize V - swapReflectionAvg G =
      (1/2 : ℚ) • ((harmonicReflection G - squareSwap G) ∘ₗ (harmonicReflection G - squareSwap G) +
        closeProjection G) := by
  have hS2 : harmonicReflection G ∘ₗ harmonicReflection G = symmetrize V := by
    simp only [harmonicReflection,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,
      LinearMap.comp_smul,harmonic_twice h,harmonic_comp_symmetrize h,symmetrize_comp_harmonic h,
      symmetrize_twice]
    module
  simp only [swapReflectionAvg,LinearMap.sub_comp,LinearMap.comp_sub,hS2,squareSwap_twice h,
    nonedgeProjection]
  module

theorem hm_plus_one_eigenspace (h : G.IsSRGWith 99 14 1 2) :
    symSpace V ⊓ LinearMap.ker (swapReflectionAvg G - LinearMap.id) =
      centeredDual G ⊔ squareSpace G := by
  have hS_dual : dualMap (harmonicReflection G) = harmonicReflection G := by
    rw [harmonicReflection,dual_sub,dual_smul,harmonic_dual,symmetrize_dual]
  have hdiff_dual : dualMap (harmonicReflection G - squareSwap G) =
      harmonicReflection G - squareSwap G := by
    rw [dual_sub,hS_dual,swap_dual h]
  refine le_antisymm ?_ ?_
  · rintro X ⟨hXs,hker⟩
    have hHMX : swapReflectionAvg G X = X := sub_eq_zero.mp hker
    have hsymX : symmetrize V X = X := symmetrize_proj.map_id X hXs
    have hpair : (1/2 : ℚ) * (entryPair ((harmonicReflection G - squareSwap G) X)
          ((harmonicReflection G - squareSwap G) X) +
        entryPair (closeProjection G X) (closeProjection G X)) = 0 := by
      have h1 : entryPair ((symmetrize V - swapReflectionAvg G) X) X = 0 := by
        rw [LinearMap.sub_apply,hsymX,hHMX,sub_self]
        simp [entryPair]
      rw [hm_complement_identity h,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
        entry_smul,entry_add,dual_pair (harmonicReflection G - squareSwap G),hdiff_dual] at h1
      have hcl : entryPair (closeProjection G X) X =
          entryPair (closeProjection G X) (closeProjection G X) := by
        have e := LinearMap.congr_fun (close_twice (G := G)) X
        conv_lhs => rw [← e,LinearMap.comp_apply]
        rw [dual_pair (closeProjection G),close_dual]
      rwa [hcl] at h1
    have hnn1 := entry_nonneg ((harmonicReflection G - squareSwap G) X)
    have hnn2 := entry_nonneg (closeProjection G X)
    have hdiff0 : (harmonicReflection G - squareSwap G) X = 0 :=
      entry_zero (by linarith)
    have hcl0 : closeProjection G X = 0 :=
      entry_zero (by linarith)
    have hSX : harmonicReflection G X = squareSwap G X := sub_eq_zero.mp hdiff0
    have hNX : nonedgeProjection G X = X := by
      rw [nonedgeProjection,LinearMap.sub_apply,hsymX,hcl0,sub_zero]
    have hQ_eq : Q_H X = evenSignProjection G X := by
      have h1 : (2 : ℚ) • Q_H X - X = evenSignProjection G X - P X := by
        have a := hSX
        simp only [harmonicReflection,squareSwap,LinearMap.sub_apply,LinearMap.smul_apply,
          hsymX] at a
        exact a
      have h2 : evenSignProjection G X + P X = X := by
        have a := LinearMap.congr_fun (even_add_sign (G := G)) X
        rw [LinearMap.add_apply,hNX] at a
        exact a
      ext i j
      have e1 := congrArg (fun M => M i j) h1
      have e2 := congrArg (fun M => M i j) h2
      simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at e1 e2
      linarith
    have hU : evenSignProjection G X ∈ centeredDual G := by
      rw [← evenSigns_inter_harmonic h]
      exact ⟨⟨X,rfl⟩,hQ_eq ▸ (harmonic_proj h).map_mem X⟩
    have hW : P X ∈ squareSpace G := by
      rw [← signs_ker_harmonic h]
      refine ⟨(sign_proj h).map_mem X,LinearMap.mem_ker.mpr ?_⟩
      have hPX_eq : P X = X - Q_H X := by
        have a := LinearMap.congr_fun (even_add_sign (G := G)) X
        rw [LinearMap.add_apply,hNX,← hQ_eq] at a
        exact eq_sub_of_add_eq' a
      rw [hPX_eq,map_sub,← LinearMap.comp_apply,harmonic_twice h,sub_self]
    have hdecomp : evenSignProjection G X + P X = X := by
      have a := LinearMap.congr_fun (even_add_sign (G := G)) X
      rw [LinearMap.add_apply,hNX] at a
      exact a
    rw [← hdecomp]
    exact Submodule.add_mem_sup hU hW
  · refine sup_le ?_ ?_
    · intro X p
      have hp : X ∈ evenSigns G ⊓ harmonicSpace G := by
        rw [evenSigns_inter_harmonic h]
        exact p
      have hXs : X.IsSymm := p.1.1
      have hEX : evenSignProjection G X = X := by
        obtain ⟨Y,rfl⟩ := hp.1
        exact LinearMap.congr_fun (even_twice h) Y
      have hPX : P X = 0 := by
        rw [← hEX]
        exact LinearMap.congr_fun (sign_comp_even h) X
      have hτX : squareSwap G X = X := by
        rw [squareSwap,LinearMap.sub_apply,hEX,hPX,sub_zero]
      have hSX : harmonicReflection G X = X := by
        rw [harmonicReflection,LinearMap.sub_apply,LinearMap.smul_apply,
          (harmonic_proj h).map_id X hp.2,symmetrize_proj.map_id X hXs]
        module
      refine ⟨hXs,LinearMap.mem_ker.mpr ?_⟩
      rw [LinearMap.sub_apply,LinearMap.id_apply,swapReflectionAvg,LinearMap.smul_apply,
        LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hSX,hτX,hSX]
      module
    · intro X p
      have hp : X ∈ signs G ⊓ LinearMap.ker Q_H := by
        rw [signs_ker_harmonic h]
        exact p
      have hXs : X.IsSymm := (show Opposed G X from p.1).symm
      have hPX : P X = X := (sign_proj h).map_id X p.1
      have hEX : evenSignProjection G X = 0 := by
        rw [← hPX]
        exact LinearMap.congr_fun (even_comp_sign h) X
      have hτX : squareSwap G X = -X := by
        rw [squareSwap,LinearMap.sub_apply,hEX,hPX,zero_sub]
      have hSX : harmonicReflection G X = -X := by
        rw [harmonicReflection,LinearMap.sub_apply,LinearMap.smul_apply,
          show Q_H X = 0 from hp.2,smul_zero,symmetrize_proj.map_id X hXs,zero_sub]
      refine ⟨hXs,LinearMap.mem_ker.mpr ?_⟩
      rw [LinearMap.sub_apply,LinearMap.id_apply,swapReflectionAvg,LinearMap.smul_apply,
        LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hSX,map_neg,hτX,map_neg,
        hSX,neg_neg]
      module

theorem hm_plus_one_dim (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ↥(symSpace V ⊓ LinearMap.ker (swapReflectionAvg G - LinearMap.id)) =
      2 * Module.finrank ℚ (squareSpace G) + 66 := by
  rw [hm_plus_one_eigenspace h]
  have hdisj : centeredDual G ⊓ squareSpace G = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨hc,hs⟩
    have he : X ∈ evenSigns G := (evenSigns_inter_harmonic h ▸ hc).1
    obtain ⟨Y,rfl⟩ := he
    have h0 : P (evenSignProjection G Y) = 0 := LinearMap.congr_fun (sign_comp_even h) Y
    have h1 : P (evenSignProjection G Y) = evenSignProjection G Y := (sign_proj h).map_id _ hs.1
    rw [Submodule.mem_bot,← h1,h0]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (centeredDual G) (squareSpace G)
  rw [hdisj,finrank_bot,add_zero] at hsup
  have hcd := centered_dual_rank h
  have hsd := dual_square_identity h
  omega

theorem hm_complement_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (symmetrize V - swapReflectionAvg G)) +
      2 * Module.finrank ℚ (squareSpace G) = 4884 := by
  let M := symmetrize V - swapReflectionAvg G
  have hM_sym : M ∘ₗ symmetrize V = M := by
    have hS_sym : harmonicReflection G ∘ₗ symmetrize V = harmonicReflection G := by
      simp only [harmonicReflection,LinearMap.sub_comp,LinearMap.smul_comp,
        harmonic_comp_symmetrize h,symmetrize_twice]
    have hHM_sym : swapReflectionAvg G ∘ₗ symmetrize V = swapReflectionAvg G := by
      simp only [swapReflectionAvg,LinearMap.smul_comp,LinearMap.add_comp,LinearMap.comp_assoc,
        hS_sym,swap_comp_symmetrize h]
    simp only [M,LinearMap.sub_comp,symmetrize_twice,hHM_sym]
  have hrange : (symSpace V).map M = LinearMap.range M := by
    refine le_antisymm (fun _ ⟨X,_,hX⟩ => ⟨X,hX⟩) ?_
    rintro _ ⟨X,rfl⟩
    refine ⟨symmetrize V X,symmetrize_proj.map_mem X,?_⟩
    exact LinearMap.congr_fun hM_sym X
  have hker : symSpace V ⊓ LinearMap.ker M =
      symSpace V ⊓ LinearMap.ker (swapReflectionAvg G - LinearMap.id) := by
    ext X
    simp only [Submodule.mem_inf,LinearMap.mem_ker,M,LinearMap.sub_apply,LinearMap.id_apply]
    constructor
    · rintro ⟨hXs,h0⟩
      rw [symmetrize_proj.map_id X hXs] at h0
      exact ⟨hXs,sub_eq_zero.mpr (sub_eq_zero.mp h0).symm⟩
    · rintro ⟨hXs,h0⟩
      rw [symmetrize_proj.map_id X hXs]
      exact ⟨hXs,sub_eq_zero.mpr (sub_eq_zero.mp h0).symm⟩
  have hr := restrict_rank (symSpace V) M
  rw [hrange,hker,sym_dimension h,hm_plus_one_dim h] at hr
  dsimp only [M] at hr
  omega

theorem hm_residual_bound (h : G.IsSRGWith 99 14 1 2) (K : End') :
    let V_op := (symmetrize V - swapReflectionAvg G) ∘ₗ K
    (tr V_op) ^ 2 ≤ (4884 - 2 * (Module.finrank ℚ (squareSpace G) : ℚ)) * entryNorm V_op := by
  intro V_op
  let M := symmetrize V - swapReflectionAvg G
  obtain ⟨P_R,hpR,hsR⟩ := exists_orth_proj (LinearMap.range M)
  have hPR_sq : P_R ∘ₗ P_R = P_R :=
    LinearMap.ext fun X => hpR.map_id _ (hpR.map_mem X)
  have hPR_V : P_R ∘ₗ V_op = V_op :=
    LinearMap.ext fun X => hpR.map_id _ ⟨K X,rfl⟩
  have hcs := operator_cauchy_schwarz P_R V_op
  have hnorm : entryNorm P_R = (Module.finrank ℚ (LinearMap.range M) : ℚ) := by
    rw [norm_trace,hsR,hPR_sq,hpR.trace]
  rw [hsR,hPR_V,hnorm] at hcs
  have hrk : (Module.finrank ℚ (LinearMap.range M) : ℚ) =
      4884 - 2 * (Module.finrank ℚ (squareSpace G) : ℚ) := by
    have hr := hm_complement_rank h
    have hrq : (Module.finrank ℚ (LinearMap.range M) : ℚ) +
        2 * (Module.finrank ℚ (squareSpace G) : ℚ) = 4884 := by exact_mod_cast hr
    linarith
  rwa [hrk] at hcs

end Conway99.Correspondence
