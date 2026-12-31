module

public import Conway99.CommutatorLift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "Q_H" => harmonicProjection G
local notation "Q_R" => symCrossProjection G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "End'" => Module.End ℚ (Matrix V V ℚ)

lemma dual_add (R S : End') : dualMap (R + S) = dualMap R + dualMap S :=
  dual_unique fun X Y => by
    simp only [LinearMap.add_apply,entry_add,entry_add_right,dual_pair]

lemma dual_sub (R S : End') : dualMap (R - S) = dualMap R - dualMap S :=
  dual_unique fun X Y => by
    simp only [LinearMap.sub_apply,entry_sub,entry_sub_right,dual_pair]

lemma dual_smul (c : ℚ) (R : End') : dualMap (c • R) = c • dualMap R :=
  dual_unique fun X Y => by
    simp only [LinearMap.smul_apply,entry_smul,entry_smul_right,dual_pair]

lemma dual_id : dualMap (LinearMap.id : End') = LinearMap.id :=
  dual_unique fun _ _ => rfl

lemma entryNorm_nonneg (R : End') : 0 ≤ entryNorm R :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => entry_nonneg _

omit [DecidableEq V] in
lemma entryPair_sum_left {ι : Type*} (s : Finset ι) (f : ι → Matrix V V ℚ) (Y : Matrix V V ℚ) :
    entryPair (∑ i ∈ s, f i) Y = ∑ i ∈ s, entryPair (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [entryPair]
  | insert a t ha ih =>
      rw [sum_insert ha,sum_insert ha,entry_add,ih]

omit [DecidableEq V] in
lemma entryPair_sum_right {ι : Type*} (s : Finset ι) (X : Matrix V V ℚ) (f : ι → Matrix V V ℚ) :
    entryPair X (∑ i ∈ s, f i) = ∑ i ∈ s, entryPair X (f i) := by
  rw [entry_comm,entryPair_sum_left]
  exact sum_congr rfl fun _ _ => entry_comm _ _

omit [Fintype V] [DecidableEq V] in
lemma end_sum_comp {ι : Type*} (s : Finset ι) (f : ι → End') (R : End') :
    (∑ i ∈ s, f i) ∘ₗ R = ∑ i ∈ s, f i ∘ₗ R :=
  Finset.sum_mul s f R

omit [Fintype V] [DecidableEq V] in
lemma end_comp_sum {ι : Type*} (s : Finset ι) (R : End') (f : ι → End') :
    R ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, R ∘ₗ f i :=
  Finset.mul_sum s f R

lemma quadratic_discriminant {a b d : ℚ} (ha : 0 ≤ a)
    (hq : ∀ c : ℚ, 0 ≤ a * c ^ 2 - 2 * b * c + d) :
    b ^ 2 ≤ a * d := by
  rcases eq_or_lt_of_le ha with rfl|ha_pos
  · have hb : b = 0 := by
      by_contra hne
      have h1 := hq ((d + 1) / (2 * b))
      have h2 : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hne
      have h3 : 2 * b * ((d + 1) / (2 * b)) = d + 1 := mul_div_cancel₀ _ h2
      linarith
    rw [hb]
    norm_num
  · have h1 := hq (b / a)
    have hne : a ≠ 0 := ha_pos.ne'
    have h2 : a * (b / a) ^ 2 - 2 * b * (b / a) + d = (a * d - b ^ 2) / a := by
      field_simp [hne]
      ring
    rw [h2,le_div_iff₀ ha_pos] at h1
    linarith

lemma operator_cauchy_schwarz (A B : End') :
    (tr (dualMap A ∘ₗ B)) ^ 2 ≤ entryNorm A * entryNorm B := by
  apply quadratic_discriminant (entryNorm_nonneg A)
  intro c
  have h0 : 0 ≤ entryNorm (B - c • A) := entryNorm_nonneg _
  rw [norm_trace,dual_sub,dual_smul,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.comp_sub,
    LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.comp_smul,LinearMap.smul_comp] at h0
  simp only [map_sub,map_smul,smul_eq_mul] at h0
  have h1 : tr (dualMap B ∘ₗ A) = tr (dualMap A ∘ₗ B) := by
    rw [← dual_trace,dual_comp,dual_twice]
  rw [← norm_trace B,← norm_trace A,h1] at h0
  linarith

theorem cubic_contraction_rank (P_W Q : End')
    (hpW : P_W ∘ₗ P_W = P_W) (hsW : dualMap P_W = P_W)
    (hQ : Q ∘ₗ Q = Q) (hsQ : dualMap Q = Q) :
    let T := P_W ∘ₗ Q ∘ₗ P_W
    (tr T - tr (T ∘ₗ T)) ^ 2 ≤
      (tr (T ∘ₗ T) - tr (T ∘ₗ T ∘ₗ T)) *
        ((Module.finrank ℚ (LinearMap.range T) : ℚ) - tr T) := by
  intro T
  have hsT : dualMap T = T := by
    dsimp only [T]
    rw [dual_comp,dual_comp,hsW,hsQ,LinearMap.comp_assoc]
  obtain ⟨P_R,hpR,hsR⟩ := exists_orth_proj (LinearMap.range T)
  have hPR_sq : P_R ∘ₗ P_R = P_R :=
    LinearMap.ext fun X => hpR.map_id _ (hpR.map_mem X)
  have hPR_T : P_R ∘ₗ T = T :=
    LinearMap.ext fun X => hpR.map_id _ ⟨X,rfl⟩
  have hT_PR : T ∘ₗ P_R = T := by
    have e := congrArg dualMap hPR_T
    rwa [dual_comp,hsT,hsR] at e
  have hPW_PR : P_W ∘ₗ P_R = P_R := by
    apply LinearMap.ext
    intro X
    obtain ⟨Y,hY⟩ := hpR.map_mem X
    change P_W (P_R X) = P_R X
    rw [← hY]
    change P_W (P_W (Q (P_W Y))) = P_W (Q (P_W Y))
    exact LinearMap.congr_fun hpW (Q (P_W Y))
  have hPR_PW : P_R ∘ₗ P_W = P_R := by
    have e := congrArg dualMap hPW_PR
    rwa [dual_comp,hsR,hsW] at e
  have hPW_T : P_W ∘ₗ T = T := by
    dsimp only [T]
    rw [← LinearMap.comp_assoc,hpW]
  have hT_PW : T ∘ₗ P_W = T := by
    dsimp only [T]
    rw [LinearMap.comp_assoc,LinearMap.comp_assoc,hpW]
  have hPR_Q_PR : P_R ∘ₗ Q ∘ₗ P_R = T := by
    calc
      P_R ∘ₗ Q ∘ₗ P_R = (P_R ∘ₗ P_W) ∘ₗ Q ∘ₗ (P_W ∘ₗ P_R) := by rw [hPR_PW,hPW_PR]
      _ = P_R ∘ₗ T ∘ₗ P_R := by simp only [T,LinearMap.comp_assoc]
      _ = T := by rw [← LinearMap.comp_assoc,hPR_T,hT_PR]
  have hPR_Q_T : P_R ∘ₗ Q ∘ₗ T = T ∘ₗ T := by
    calc
      P_R ∘ₗ Q ∘ₗ T = (P_R ∘ₗ P_W) ∘ₗ Q ∘ₗ (P_W ∘ₗ T) := by rw [hPR_PW,hPW_T]
      _ = P_R ∘ₗ T ∘ₗ T := by simp only [T,LinearMap.comp_assoc]
      _ = T ∘ₗ T := by rw [← LinearMap.comp_assoc,hPR_T]
  have hT_Q_PR : T ∘ₗ Q ∘ₗ P_R = T ∘ₗ T := by
    calc
      T ∘ₗ Q ∘ₗ P_R = (T ∘ₗ P_W) ∘ₗ Q ∘ₗ (P_W ∘ₗ P_R) := by rw [hT_PW,hPW_PR]
      _ = T ∘ₗ T ∘ₗ P_R := by simp only [T,LinearMap.comp_assoc]
      _ = T ∘ₗ T := by rw [hT_PR]
  have hT_Q_T : T ∘ₗ Q ∘ₗ T = T ∘ₗ T ∘ₗ T := by
    calc
      T ∘ₗ Q ∘ₗ T = (T ∘ₗ P_W) ∘ₗ Q ∘ₗ (P_W ∘ₗ T) := by rw [hT_PW,hPW_T]
      _ = T ∘ₗ T ∘ₗ T := by simp only [T,LinearMap.comp_assoc]
  have hIQ_sq : (LinearMap.id - Q) ∘ₗ (LinearMap.id - Q) = LinearMap.id - Q := by
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,LinearMap.comp_id,hQ]
    abel
  have hIQ_dual : dualMap (LinearMap.id - Q) = LinearMap.id - Q := by
    rw [dual_sub,dual_id,hsQ]
  have ha : 0 ≤ tr (T ∘ₗ T) - tr (T ∘ₗ T ∘ₗ T) := by
    have h0 := entryNorm_nonneg ((LinearMap.id - Q) ∘ₗ T)
    have heq : dualMap ((LinearMap.id - Q) ∘ₗ T) ∘ₗ ((LinearMap.id - Q) ∘ₗ T) =
        T ∘ₗ T - T ∘ₗ T ∘ₗ T := by
      rw [dual_comp,hsT,hIQ_dual]
      calc
        (T ∘ₗ (LinearMap.id - Q)) ∘ₗ ((LinearMap.id - Q) ∘ₗ T) =
            T ∘ₗ (((LinearMap.id - Q) ∘ₗ (LinearMap.id - Q)) ∘ₗ T) := by
              simp only [LinearMap.comp_assoc]
        _ = T ∘ₗ ((LinearMap.id - Q) ∘ₗ T) := by rw [hIQ_sq]
        _ = T ∘ₗ T - T ∘ₗ Q ∘ₗ T := by
              simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp]
        _ = T ∘ₗ T - T ∘ₗ T ∘ₗ T := by rw [hT_Q_T]
    rw [norm_trace,heq,map_sub] at h0
    exact h0
  apply quadratic_discriminant ha
  intro c
  have h0 := entryNorm_nonneg ((LinearMap.id - Q) ∘ₗ (P_R - c • T))
  have hstep : dualMap ((LinearMap.id - Q) ∘ₗ (P_R - c • T)) ∘ₗ
      ((LinearMap.id - Q) ∘ₗ (P_R - c • T)) =
      (P_R - c • T) ∘ₗ (LinearMap.id - Q) ∘ₗ (P_R - c • T) := by
    rw [dual_comp,dual_sub,dual_smul,hsR,hsT,hIQ_dual]
    calc
      ((P_R - c • T) ∘ₗ (LinearMap.id - Q)) ∘ₗ ((LinearMap.id - Q) ∘ₗ (P_R - c • T)) =
          (P_R - c • T) ∘ₗ (((LinearMap.id - Q) ∘ₗ (LinearMap.id - Q)) ∘ₗ (P_R - c • T)) := by
            simp only [LinearMap.comp_assoc]
      _ = (P_R - c • T) ∘ₗ (LinearMap.id - Q) ∘ₗ (P_R - c • T) := by rw [hIQ_sq]
  have hexp : (P_R - c • T) ∘ₗ (LinearMap.id - Q) ∘ₗ (P_R - c • T) =
      (P_R - T) - (2 * c) • (T - T ∘ₗ T) + (c ^ 2) • (T ∘ₗ T - T ∘ₗ T ∘ₗ T) := by
    have hL : (LinearMap.id - Q) ∘ₗ (P_R - c • T) =
        P_R - c • T - Q ∘ₗ P_R + c • (Q ∘ₗ T) := by
      simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,LinearMap.comp_smul]
      module
    rw [hL]
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.comp_add,
      LinearMap.smul_comp,LinearMap.comp_smul,hPR_sq,hPR_T,hT_PR,hPR_Q_PR,hPR_Q_T,hT_Q_PR,
      hT_Q_T]
    module
  rw [norm_trace,hstep,hexp] at h0
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hpR.trace] at h0
  linarith

lemma proj_cross_sub_harmonic (P_W : End')
    (hc : ∀ X, P_W X ∈ centeredSym V) :
    Q_R ∘ₗ P_W = P_W - Q_H ∘ₗ P_W := by
  apply LinearMap.ext
  intro X
  have s := centered_sym_split (G := G) (hc X)
  change Q_R (P_W X) = P_W X - Q_H (P_W X)
  exact eq_sub_of_add_eq' s

lemma cubic_remainder_norm_abstract (P_W H R : End')
    (hpW : P_W ∘ₗ P_W = P_W) (hsW : dualMap P_W = P_W)
    (hH : H ∘ₗ H = H) (hsH : dualMap H = H)
    (hR : R ∘ₗ R = R) (hsR : dualMap R = R)
    (hsplit : R ∘ₗ P_W = P_W - H ∘ₗ P_W) :
    let T := P_W ∘ₗ H ∘ₗ P_W
    tr T - 2 * tr (T ∘ₗ T) + tr (T ∘ₗ T ∘ₗ T) =
      entryNorm ((LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W ∘ₗ R) := by
  intro T
  have hPW_R_PW : P_W ∘ₗ R ∘ₗ P_W = P_W - T := by
    rw [hsplit,LinearMap.comp_sub,hpW]
  have hPW_T : P_W ∘ₗ T = T := by
    dsimp only [T]
    rw [← LinearMap.comp_assoc,hpW]
  have hPW_TT : P_W ∘ₗ T ∘ₗ T = T ∘ₗ T := by
    rw [← LinearMap.comp_assoc,hPW_T]
  have hIPW_sq : (LinearMap.id - P_W) ∘ₗ (LinearMap.id - P_W) = LinearMap.id - P_W := by
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,LinearMap.comp_id,hpW]
    abel
  have hIPW_dual : dualMap (LinearMap.id - P_W) = LinearMap.id - P_W := by
    rw [dual_sub,dual_id,hsW]
  have hmid : P_W ∘ₗ H ∘ₗ (LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W = T - T ∘ₗ T := by
    have h1 : (LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W = H ∘ₗ P_W - T := by
      simp only [LinearMap.sub_comp,LinearMap.id_comp]
      rfl
    have h2 : H ∘ₗ (H ∘ₗ P_W) = H ∘ₗ P_W := by
      rw [← LinearMap.comp_assoc,hH]
    have h3 : P_W ∘ₗ H ∘ₗ T = T ∘ₗ T := by
      calc
        P_W ∘ₗ H ∘ₗ T = P_W ∘ₗ H ∘ₗ (P_W ∘ₗ T) := by rw [hPW_T]
        _ = T ∘ₗ T := by simp only [T,LinearMap.comp_assoc]
    rw [h1,LinearMap.comp_sub,LinearMap.comp_sub,h2,h3]
  have hMPW : (T - T ∘ₗ T) ∘ₗ P_W = T - T ∘ₗ T := by
    have hT_PW : T ∘ₗ P_W = T := by
      dsimp only [T]
      rw [LinearMap.comp_assoc,LinearMap.comp_assoc,hpW]
    have hTT_PW : (T ∘ₗ T) ∘ₗ P_W = T ∘ₗ T := by
      calc
        (T ∘ₗ T) ∘ₗ P_W = T ∘ₗ (T ∘ₗ P_W) := LinearMap.comp_assoc _ _ _
        _ = T ∘ₗ T := by rw [hT_PW]
    rw [LinearMap.sub_comp,hT_PW,hTT_PW]
  have hPWM : P_W ∘ₗ (T - T ∘ₗ T) = T - T ∘ₗ T := by
    rw [LinearMap.comp_sub,hPW_T,hPW_TT]
  have hstep1 : dualMap ((LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W ∘ₗ R) ∘ₗ
      ((LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W ∘ₗ R) = (R ∘ₗ (T - T ∘ₗ T)) ∘ₗ R := by
    rw [dual_comp,dual_comp,dual_comp,hIPW_dual,hsH,hsW,hsR]
    calc
      (((R ∘ₗ P_W) ∘ₗ H) ∘ₗ (LinearMap.id - P_W)) ∘ₗ
          ((LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W ∘ₗ R) =
          R ∘ₗ P_W ∘ₗ H ∘ₗ ((LinearMap.id - P_W) ∘ₗ (LinearMap.id - P_W)) ∘ₗ
            H ∘ₗ P_W ∘ₗ R := by simp only [LinearMap.comp_assoc]
      _ = R ∘ₗ (P_W ∘ₗ H ∘ₗ (LinearMap.id - P_W) ∘ₗ H ∘ₗ P_W) ∘ₗ R := by
            rw [hIPW_sq]; simp only [LinearMap.comp_assoc]
      _ = (R ∘ₗ (T - T ∘ₗ T)) ∘ₗ R := by rw [hmid,← LinearMap.comp_assoc]
  have htr_eq : tr ((R ∘ₗ (T - T ∘ₗ T)) ∘ₗ R) = tr ((P_W ∘ₗ R ∘ₗ P_W) ∘ₗ (T - T ∘ₗ T)) := by
    calc
      tr ((R ∘ₗ (T - T ∘ₗ T)) ∘ₗ R) = tr (R ∘ₗ (R ∘ₗ (T - T ∘ₗ T))) := LinearMap.trace_comp_comm' _ _
      _ = tr ((R ∘ₗ R) ∘ₗ (T - T ∘ₗ T)) := by rw [← LinearMap.comp_assoc]
      _ = tr (R ∘ₗ (T - T ∘ₗ T)) := by rw [hR]
      _ = tr (R ∘ₗ (P_W ∘ₗ (T - T ∘ₗ T) ∘ₗ P_W)) := by rw [hMPW,hPWM]
      _ = tr ((R ∘ₗ P_W ∘ₗ (T - T ∘ₗ T)) ∘ₗ P_W) := by simp only [LinearMap.comp_assoc]
      _ = tr (P_W ∘ₗ (R ∘ₗ P_W ∘ₗ (T - T ∘ₗ T))) := LinearMap.trace_comp_comm' _ _
      _ = tr ((P_W ∘ₗ R ∘ₗ P_W) ∘ₗ (T - T ∘ₗ T)) := by simp only [LinearMap.comp_assoc]
  rw [norm_trace,hstep1,htr_eq,hPW_R_PW]
  simp only [LinearMap.sub_comp,LinearMap.comp_sub,hPW_T,hPW_TT,map_sub]
  ring

theorem cubic_remainder_norm (h : G.IsSRGWith 99 14 1 2) (P_W : End')
    (hpW : P_W ∘ₗ P_W = P_W) (hsW : dualMap P_W = P_W)
    (hc : ∀ X, P_W X ∈ centeredSym V) :
    let T := P_W ∘ₗ Q_H ∘ₗ P_W
    tr T - 2 * tr (T ∘ₗ T) + tr (T ∘ₗ T ∘ₗ T) =
      entryNorm ((LinearMap.id - P_W) ∘ₗ Q_H ∘ₗ P_W ∘ₗ Q_R) :=
  cubic_remainder_norm_abstract P_W Q_H Q_R hpW hsW (harmonic_twice h) harmonic_dual
    (symCross_twice h) symCross_dual (proj_cross_sub_harmonic (G := G) P_W hc)

lemma cubic_remainder_block_lower_abstract (P_W P_Z H R : End')
    (hsW : dualMap P_W = P_W)
    (hsH : dualMap H = H)
    (hR : R ∘ₗ R = R) (hsR : dualMap R = R)
    (hsplit : R ∘ₗ P_W = P_W - H ∘ₗ P_W)
    (hpZ : P_Z ∘ₗ P_Z = P_Z) (hsZ : dualMap P_Z = P_Z)
    (ho : P_W ∘ₗ P_Z = 0) :
    (tr (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ H)) ^ 2 ≤
      tr (P_Z ∘ₗ R) * entryNorm (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R) := by
  have hcs := operator_cauchy_schwarz (P_Z ∘ₗ R) (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R)
  have hA : entryNorm (P_Z ∘ₗ R) = tr (P_Z ∘ₗ R) := by
    rw [norm_trace,dual_comp,hsR,hsZ]
    calc
      tr ((R ∘ₗ P_Z) ∘ₗ (P_Z ∘ₗ R)) = tr (R ∘ₗ (P_Z ∘ₗ P_Z) ∘ₗ R) := by
        simp only [LinearMap.comp_assoc]
      _ = tr ((R ∘ₗ P_Z) ∘ₗ R) := by rw [hpZ]; simp only [LinearMap.comp_assoc]
      _ = tr (R ∘ₗ (R ∘ₗ P_Z)) := LinearMap.trace_comp_comm' _ _
      _ = tr ((R ∘ₗ R) ∘ₗ P_Z) := by rw [← LinearMap.comp_assoc]
      _ = tr (R ∘ₗ P_Z) := by rw [hR]
      _ = tr (P_Z ∘ₗ R) := LinearMap.trace_comp_comm' _ _
  have hPW_R : P_W ∘ₗ R = P_W - P_W ∘ₗ H := by
    have e := congrArg dualMap hsplit
    rwa [dual_comp,dual_sub,dual_comp,hsW,hsR,hsH] at e
  have hPW_R_PZ : P_W ∘ₗ R ∘ₗ P_Z = -(P_W ∘ₗ H ∘ₗ P_Z) := by
    calc
      P_W ∘ₗ R ∘ₗ P_Z = (P_W ∘ₗ R) ∘ₗ P_Z := by rw [← LinearMap.comp_assoc]
      _ = (P_W - P_W ∘ₗ H) ∘ₗ P_Z := by rw [hPW_R]
      _ = P_W ∘ₗ P_Z - (P_W ∘ₗ H) ∘ₗ P_Z := LinearMap.sub_comp _ _ _
      _ = -(P_W ∘ₗ H ∘ₗ P_Z) := by rw [ho,zero_sub,LinearMap.comp_assoc]
  have hIP : tr (dualMap (P_Z ∘ₗ R) ∘ₗ (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R)) =
      -tr (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ H) := by
    rw [dual_comp,hsR,hsZ]
    calc
      tr ((R ∘ₗ P_Z) ∘ₗ (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R)) =
          tr (R ∘ₗ ((P_Z ∘ₗ P_Z) ∘ₗ H ∘ₗ P_W ∘ₗ R)) := by simp only [LinearMap.comp_assoc]
      _ = tr (R ∘ₗ (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R)) := by rw [hpZ]
      _ = tr ((P_Z ∘ₗ H ∘ₗ P_W ∘ₗ R) ∘ₗ R) := LinearMap.trace_comp_comm' _ _
      _ = tr (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ (R ∘ₗ R)) := by simp only [LinearMap.comp_assoc]
      _ = tr (P_Z ∘ₗ (H ∘ₗ P_W ∘ₗ R)) := by rw [hR]
      _ = tr ((H ∘ₗ P_W ∘ₗ R) ∘ₗ P_Z) := LinearMap.trace_comp_comm' _ _
      _ = tr (H ∘ₗ (P_W ∘ₗ R ∘ₗ P_Z)) := by simp only [LinearMap.comp_assoc]
      _ = tr (H ∘ₗ (-(P_W ∘ₗ H ∘ₗ P_Z))) := by rw [hPW_R_PZ]
      _ = -tr ((H ∘ₗ P_W ∘ₗ H) ∘ₗ P_Z) := by
        rw [LinearMap.comp_neg,map_neg]
        simp only [LinearMap.comp_assoc]
      _ = -tr (P_Z ∘ₗ H ∘ₗ P_W ∘ₗ H) := by rw [LinearMap.trace_comp_comm']
  rw [hA,hIP,neg_sq] at hcs
  exact hcs

theorem cubic_remainder_block_lower (h : G.IsSRGWith 99 14 1 2) (P_W P_Z : End')
    (hsW : dualMap P_W = P_W) (hc : ∀ X, P_W X ∈ centeredSym V)
    (hpZ : P_Z ∘ₗ P_Z = P_Z) (hsZ : dualMap P_Z = P_Z)
    (ho : P_W ∘ₗ P_Z = 0) :
    (tr (P_Z ∘ₗ Q_H ∘ₗ P_W ∘ₗ Q_H)) ^ 2 ≤
      tr (P_Z ∘ₗ Q_R) * entryNorm (P_Z ∘ₗ Q_H ∘ₗ P_W ∘ₗ Q_R) :=
  cubic_remainder_block_lower_abstract P_W P_Z Q_H Q_R hsW harmonic_dual
    (symCross_twice h) symCross_dual (proj_cross_sub_harmonic (G := G) P_W hc) hpZ hsZ ho

theorem cubic_remainder_family_lower {ι : Type*} [DecidableEq ι] (h : G.IsSRGWith 99 14 1 2)
    (P_W : End') (hpW : P_W ∘ₗ P_W = P_W) (hsW : dualMap P_W = P_W)
    (hc : ∀ X, P_W X ∈ centeredSym V)
    (s : Finset ι) (P_Z : ι → End')
    (hpZ : ∀ i ∈ s, P_Z i ∘ₗ P_Z i = P_Z i)
    (hsZ : ∀ i ∈ s, dualMap (P_Z i) = P_Z i)
    (hoW : ∀ i ∈ s, P_W ∘ₗ P_Z i = 0)
    (hoZ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P_Z i ∘ₗ P_Z j = 0) :
    let T := P_W ∘ₗ Q_H ∘ₗ P_W
    (∑ i ∈ s, entryNorm (P_Z i ∘ₗ Q_H ∘ₗ P_W ∘ₗ Q_R)) ≤
      tr T - 2 * tr (T ∘ₗ T) + tr (T ∘ₗ T ∘ₗ T) := by
  intro T
  let Q_s : End' := ∑ i ∈ s, P_Z i
  have hQs_dual : dualMap Q_s = Q_s := by
    refine dual_unique fun X Y => ?_
    change entryPair ((∑ i ∈ s, P_Z i) X) Y = entryPair X ((∑ i ∈ s, P_Z i) Y)
    rw [LinearMap.sum_apply,LinearMap.sum_apply,entryPair_sum_left,entryPair_sum_right]
    refine sum_congr rfl fun i hi => ?_
    rw [dual_pair,hsZ i hi]
  have hQs_sq : Q_s ∘ₗ Q_s = Q_s := by
    dsimp only [Q_s]
    rw [end_sum_comp]
    refine sum_congr rfl fun i hi => ?_
    rw [end_comp_sum,sum_eq_single i]
    · exact hpZ i hi
    · intro j hj hne
      exact hoZ i hi j hj hne.symm
    · intro hni; exact (hni hi).elim
  have hPW_Qs : P_W ∘ₗ Q_s = 0 := by
    dsimp only [Q_s]
    rw [end_comp_sum]
    exact sum_eq_zero fun i hi => hoW i hi
  have hQs_PW : Q_s ∘ₗ P_W = 0 := by
    have e := congrArg dualMap hPW_Qs
    have z : dualMap (0 : End') = 0 := dual_unique fun _ _ => by simp [entryPair]
    rwa [dual_comp,hQs_dual,hsW,z] at e
  let R := Q_H ∘ₗ P_W ∘ₗ Q_R
  have hQs_sub : Q_s ∘ₗ ((LinearMap.id - P_W) ∘ₗ R) = Q_s ∘ₗ R := by
    rw [← LinearMap.comp_assoc,LinearMap.comp_sub,LinearMap.comp_id,hQs_PW,sub_zero]
  have hsum : entryNorm (Q_s ∘ₗ R) = ∑ i ∈ s, entryNorm (P_Z i ∘ₗ R) := by
    have h1 : entryNorm (Q_s ∘ₗ R) = tr (dualMap R ∘ₗ (Q_s ∘ₗ R)) := by
      rw [norm_trace,dual_comp,hQs_dual]
      calc
        tr ((dualMap R ∘ₗ Q_s) ∘ₗ (Q_s ∘ₗ R)) = tr (dualMap R ∘ₗ ((Q_s ∘ₗ Q_s) ∘ₗ R)) := by
          simp only [LinearMap.comp_assoc]
        _ = tr (dualMap R ∘ₗ (Q_s ∘ₗ R)) := by rw [hQs_sq]
    rw [h1]
    dsimp only [Q_s]
    rw [end_sum_comp,end_comp_sum,map_sum]
    refine sum_congr rfl fun i hi => ?_
    symm
    rw [norm_trace,dual_comp (P_Z i) R,hsZ i hi]
    calc
      tr ((dualMap R ∘ₗ P_Z i) ∘ₗ (P_Z i ∘ₗ R)) = tr (dualMap R ∘ₗ ((P_Z i ∘ₗ P_Z i) ∘ₗ R)) := by
        simp only [LinearMap.comp_assoc]
      _ = tr (dualMap R ∘ₗ (P_Z i ∘ₗ R)) := by rw [hpZ i hi]
  rw [cubic_remainder_norm h P_W hpW hsW hc,← hsum,← hQs_sub]
  exact norm_shrinks hQs_sq hQs_dual _

lemma weighted_rank_form (K S : End') (s : dualMap K = K) {t : ℚ} (p : 0 ≤ t) (z : ℚ) :
    let W := LinearMap.id + t • (S ∘ₗ dualMap S)
    2 * z * tr (K ∘ₗ W) - tr ((K ∘ₗ W) ∘ₗ (K ∘ₗ W)) ≤
      z ^ 2 * Module.finrank ℚ (LinearMap.range K) := by
  intro W
  have wr := weighted_rank K S s p z
  have h1 : tr (K ∘ₗ W) = tr K + t * tr (dualMap S ∘ₗ K ∘ₗ S) := by
    dsimp only [W]
    rw [LinearMap.comp_add,LinearMap.comp_id,LinearMap.comp_smul,map_add,map_smul,smul_eq_mul]
    have hcyc : tr (K ∘ₗ S ∘ₗ dualMap S) = tr (dualMap S ∘ₗ K ∘ₗ S) := by
      calc
        tr (K ∘ₗ S ∘ₗ dualMap S) = tr ((K ∘ₗ S) ∘ₗ dualMap S) := by rw [LinearMap.comp_assoc]
        _ = tr (dualMap S ∘ₗ (K ∘ₗ S)) := LinearMap.trace_comp_comm' _ _
        _ = tr (dualMap S ∘ₗ K ∘ₗ S) := rfl
    rw [hcyc]
  have h2 : tr ((K ∘ₗ W) ∘ₗ (K ∘ₗ W)) =
      tr (K ∘ₗ K) + 2 * t * entryNorm (K ∘ₗ S) +
        t ^ 2 * tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) := by
    have e : (K ∘ₗ W) ∘ₗ (K ∘ₗ W) = K ∘ₗ K + t • ((K ∘ₗ K ∘ₗ S) ∘ₗ dualMap S) +
        t • ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K)) +
        t ^ 2 • ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ (K ∘ₗ S) ∘ₗ dualMap S)) := by
      apply LinearMap.ext
      intro X
      change K (K (X + t • S (dualMap S X)) + t • S (dualMap S (K (X + t • S (dualMap S X))))) = _
      simp only [map_add,map_smul,smul_add,smul_smul,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.comp_apply,pow_two]
      abel
    have f : tr ((K ∘ₗ K ∘ₗ S) ∘ₗ dualMap S) = entryNorm (K ∘ₗ S) := by
      rw [norm_trace,dual_comp,s,LinearMap.trace_comp_comm']
      rfl
    have g : tr ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K)) = entryNorm (K ∘ₗ S) := by
      rw [norm_trace,dual_comp,s,LinearMap.trace_comp_comm']
    have l : tr ((K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ (K ∘ₗ S) ∘ₗ dualMap S)) =
        tr ((dualMap S ∘ₗ K ∘ₗ S) ∘ₗ (dualMap S ∘ₗ K ∘ₗ S)) := by
      rw [LinearMap.trace_comp_comm']
      rfl
    rw [e,map_add,map_add,map_add,map_smul,map_smul,map_smul,f,g,l]
    simp only [smul_eq_mul]
    ring
  rw [h1,h2]
  exact wr

theorem weighted_polynomial_rank (K S : End') (s : dualMap K = K) {t : ℚ} (p : 0 ≤ t) (a b : ℚ) :
    let W := LinearMap.id + t • (S ∘ₗ dualMap S)
    let M := K ∘ₗ W
    2 * a * tr M - (a ^ 2 + 2 * b) * tr (M ∘ₗ M) +
      2 * a * b * tr (M ∘ₗ M ∘ₗ M) - b ^ 2 * tr (M ∘ₗ M ∘ₗ M ∘ₗ M) ≤
      Module.finrank ℚ (LinearMap.range K) := by
  intro W M
  let Vop : End' := a • K - b • (K ∘ₗ W ∘ₗ K)
  have hW_dual : dualMap W = W := by
    dsimp only [W]
    rw [dual_add,dual_id,dual_smul,dual_comp,dual_twice]
  have hV_dual : dualMap Vop = Vop := by
    dsimp only [Vop]
    rw [dual_sub,dual_smul,dual_smul,dual_comp,dual_comp,s,hW_dual,LinearMap.comp_assoc]
  have hV_range : LinearMap.range Vop ≤ LinearMap.range K := by
    rintro _ ⟨X,rfl⟩
    refine ⟨a • X - b • (W (K X)),?_⟩
    simp only [Vop,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,map_smul]
  have hVW : Vop ∘ₗ W = a • M - b • (M ∘ₗ M) := by
    dsimp only [Vop,M]
    simp only [LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.comp_assoc]
  have hVW2 : (Vop ∘ₗ W) ∘ₗ (Vop ∘ₗ W) =
      (a ^ 2) • (M ∘ₗ M) - (2 * a * b) • (M ∘ₗ M ∘ₗ M) + (b ^ 2) • (M ∘ₗ M ∘ₗ M ∘ₗ M) := by
    rw [hVW]
    simp only [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,LinearMap.comp_smul,
      LinearMap.comp_assoc]
    module
  have wr := weighted_rank_form Vop S hV_dual p 1
  have hrk : (Module.finrank ℚ (LinearMap.range Vop) : ℚ) ≤
      (Module.finrank ℚ (LinearMap.range K) : ℚ) := by
    exact_mod_cast Submodule.finrank_mono hV_range
  change 2 * 1 * tr (Vop ∘ₗ W) - tr ((Vop ∘ₗ W) ∘ₗ (Vop ∘ₗ W)) ≤
    1 ^ 2 * Module.finrank ℚ (LinearMap.range Vop) at wr
  rw [hVW2,hVW] at wr
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at wr
  linarith

theorem conway_weighted_polynomial_rank (h : G.IsSRGWith 99 14 1 2)
    (f g l : ℚ) {t : ℚ} (pt : 0 ≤ t) (a b : ℚ) :
    let K := jointMove G f g l
    let S := thinSource G
    let W := LinearMap.id + t • (S ∘ₗ dualMap S)
    let M := K ∘ₗ W
    2 * a * tr M - (a ^ 2 + 2 * b) * tr (M ∘ₗ M) +
      2 * a * b * tr (M ∘ₗ M ∘ₗ M) - b ^ 2 * tr (M ∘ₗ M ∘ₗ M ∘ₗ M) ≤
      2079 - (Module.finrank ℚ (squareSpace G) : ℚ) := by
  intro K S W M
  have wr := weighted_polynomial_rank K S (joint_dual h f g l) pt a b
  have jr : (Module.finrank ℚ (LinearMap.range K) : ℚ) +
      (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 2079 := by
    exact_mod_cast joint_range h f g l
  linarith

theorem conway_independent_residual_rank (h : G.IsSRGWith 99 14 1 2)
    (f g l : ℚ) {t : ℚ} (pt : 0 ≤ t) (a b d : ℚ) :
    let K := jointMove G f g l
    let S := thinSource G
    let Vop := a • K - b • (K ∘ₗ K) - d • ((K ∘ₗ S) ∘ₗ dualMap (K ∘ₗ S))
    let W := LinearMap.id + t • (S ∘ₗ dualMap S)
    2 * tr (Vop ∘ₗ W) - tr ((Vop ∘ₗ W) ∘ₗ (Vop ∘ₗ W)) ≤
      2079 - (Module.finrank ℚ (squareSpace G) : ℚ) := by
  intro K S Vop W
  have hK := joint_dual h f g l
  have hV_dual : dualMap Vop = Vop := by
    dsimp only [Vop]
    rw [dual_sub,dual_sub,dual_smul,dual_smul,dual_smul,dual_comp,dual_comp,dual_twice,hK]
  have hV_range : LinearMap.range Vop ≤ LinearMap.range K := by
    rintro _ ⟨X,rfl⟩
    refine ⟨a • X - b • (K X) - d • (S (dualMap (K ∘ₗ S) X)),?_⟩
    simp only [Vop,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,map_smul]
  have wr := weighted_rank_form Vop S hV_dual pt 1
  have hrk : (Module.finrank ℚ (LinearMap.range Vop) : ℚ) ≤
      (Module.finrank ℚ (LinearMap.range K) : ℚ) := by
    exact_mod_cast Submodule.finrank_mono hV_range
  have jr : (Module.finrank ℚ (LinearMap.range K) : ℚ) +
      (Module.finrank ℚ (squareSpace G) : ℚ) ≤ 2079 := by
    exact_mod_cast joint_range h f g l
  change 2 * 1 * tr (Vop ∘ₗ W) - tr ((Vop ∘ₗ W) ∘ₗ (Vop ∘ₗ W)) ≤
    1 ^ 2 * Module.finrank ℚ (LinearMap.range Vop) at wr
  linarith

end Conway99.Correspondence
