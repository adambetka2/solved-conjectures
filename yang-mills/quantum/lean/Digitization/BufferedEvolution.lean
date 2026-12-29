module

public import Digitization.LocalPrediction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace
open Real Set Finset Topology
open Digitization.AgmonWeight
open Digitization.HardWall
open Digitization.LocalPrediction

namespace Digitization.BufferedEvolution

variable {H H1 H2 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

private theorem clm_pow_apply_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (v : E) (n : ℕ) : ‖(A ^ n) v‖ ≤ ‖A‖ ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖(A ^ (n + 1)) v‖ = ‖A ((A ^ n) v)‖ := by rw [pow_succ', clm_mul_apply]
      _ ≤ ‖A‖ * ‖(A ^ n) v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * (‖A‖ ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖A‖ ^ (n + 1) * ‖v‖ := by rw [pow_succ']; ring

theorem cap_before_sampling_duhamel {M : ℕ}
    (H_g H_c : H →L[ℂ] H) (U_g : UnitaryGroup H H_g) (U_c : UnitaryGroup H H_c)
    (T C_cap : Fin M → H →L[ℂ] H)
    (hdiff : H_g - H_c = ∑ e : Fin M, (T e - C_cap e))
    (ψ : H) (t : ℝ) (err : Fin M → ℝ)
    (herr : ∀ e (s : ℝ), ‖(T e - C_cap e) (U_g.U s ψ)‖ ≤ err e) :
    ‖U_g.U t ψ - U_c.U t ψ‖ ≤ |t| * ∑ e : Fin M, err e := by
  let F : ℝ → H := fun r => U_c.U (t - r) (U_g.U r ψ)
  let G : ℝ → H := fun s => (-Complex.I) • U_c.U (t - s) ((H_g - H_c) (U_g.U s ψ))
  have hderiv : ∀ s : ℝ, HasDerivAt F (G s) s := by
    intro s
    have hsub : HasDerivAt (fun r : ℝ => t - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hUc : HasDerivAt (fun r : ℝ => U_c.U (t - r)) (Complex.I • (H_c * U_c.U (t - s))) s := by
      have h1 := (U_c.hasDeriv_op (t - s)).scomp s hsub
      apply h1.congr_deriv
      rw [clm_real_smul_eq_complex (-1) ((-Complex.I) • (H_c * U_c.U (t - s))), smul_smul]
      simp
    have hUg : HasDerivAt (fun r : ℝ => U_g.U r ψ) ((-Complex.I) • H_g (U_g.U s ψ)) s := by
      have h1 := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (U_g.hasDeriv_op s)
      simpa [Function.comp_def, clm_smul_apply, clm_mul_apply] using h1
    have hbilin : IsBoundedBilinearMap ℝ (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun f x1 x2 => map_add f x1 x2
        smul_right := fun r f x => by
          rw [clm_real_smul_eq_complex, map_smul, ← clm_real_smul_eq_complex]
        bound := ⟨1, zero_lt_one, fun f x => by simpa using ContinuousLinearMap.le_opNorm f x⟩ }
    have hprod := (hbilin.hasFDerivAt (U_c.U (t - s), U_g.U s ψ)).comp_hasDerivAt s (HasDerivAt.prodMk hUc hUg)
    apply hprod.congr_deriv
    rw [IsBoundedBilinearMap.deriv_apply]
    have hcomm := congrArg (fun L : H →L[ℂ] H => L (U_g.U s ψ)) (U_c.comm_A (t - s))
    change U_c.U (t - s) (H_c (U_g.U s ψ)) = H_c (U_c.U (t - s) (U_g.U s ψ)) at hcomm
    dsimp only [G]
    rw [clm_smul_apply, clm_mul_apply, ← hcomm, map_smul, clm_sub_apply, map_sub,
      neg_smul, neg_smul, smul_sub]
    abel
  have hcont : Continuous G := by
    have hUc_c : Continuous (fun s : ℝ => U_c.U (t - s)) :=
      (continuous_iff_continuousAt.mpr fun r => (U_c.hasDeriv_op r).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hUg_c : Continuous (fun s : ℝ => U_g.U s ψ) :=
      (ContinuousLinearMap.apply ℂ H ψ).continuous.comp
        (continuous_iff_continuousAt.mpr fun r => (U_g.hasDeriv_op r).continuousAt)
    exact continuous_const.smul (hUc_c.clm_apply ((H_g - H_c).continuous.comp hUg_c))
  have hG_bound : ∀ s : ℝ, ‖G s‖ ≤ ∑ e : Fin M, err e := by
    intro s
    dsimp [G]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, U_c.unitary_norm, hdiff,
      clm_sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => herr e s)
  have hftc : ∫ s in (0 : ℝ)..t, G s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 t)
  have hFt : F t = U_g.U t ψ := by simp [F, sub_self, U_c.zero_eq]
  have hF0 : F 0 = U_c.U t ψ := by simp [F, sub_zero, U_g.zero_eq]
  rw [← hFt, ← hF0, ← hftc]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := G) (C := ∑ e : Fin M, err e) (fun s _ => hG_bound s)
  simp only [sub_zero] at hint
  linarith

theorem generator_perturbation_duhamel (H_a H_b : H →L[ℂ] H)
    (hHa : IsSelfAdjoint H_a) (hHb : IsSelfAdjoint H_b) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_a) -
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_b)‖ ≤ |t| * ‖H_a - H_b‖ := by
  let Ua := boundedUnitaryGroup H_a hHa
  let Ub := boundedUnitaryGroup H_b hHb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ψ
  have h1 := cap_before_sampling_duhamel (M := 1) H_a H_b Ua Ub (fun _ => H_a) (fun _ => H_b)
    (by simp) ψ t (fun _ => ‖H_a - H_b‖ * ‖ψ‖) (fun _ s => by
      calc
        ‖(H_a - H_b) (Ua.U s ψ)‖ ≤ ‖H_a - H_b‖ * ‖Ua.U s ψ‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖H_a - H_b‖ * ‖ψ‖ := by rw [Ua.unitary_norm])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at h1
  change ‖Ua.U t ψ - Ub.U t ψ‖ ≤ |t| * ‖H_a - H_b‖ * ‖ψ‖
  linarith

theorem buffered_full_grid_taylor_agreement
    (J : H1 →L[ℂ] H2) (hJ_norm : ‖J‖ ≤ 1)
    (Band : ℕ → Submodule ℂ H1)
    (H_cap : H1 →L[ℂ] H1) (H_grid : H2 →L[ℂ] H2)
    (b b0 m : ℕ) (hbuf : b0 + m ≤ b)
    (hstep : ∀ k < b, ∀ f ∈ Band k, H_cap f ∈ Band (k + 1))
    (hinter : ∀ k < b, ∀ f ∈ Band k, H_grid (J f) = J (H_cap f))
    (Λ : ℝ) (hΛ1 : ‖H_cap‖ ≤ Λ) (hΛ2 : ‖H_grid‖ ≤ Λ)
    (t : ℝ) (hm : 2 * Real.exp 1 * (|t| * Λ) ≤ (m : ℝ))
    (f : H1) (hf : f ∈ Band b0) :
    (∀ k ≤ m, (H_grid ^ k) (J f) = J ((H_cap ^ k) f)) ∧
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_grid) (J f) -
      J (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_cap) f)‖ ≤
      4 * (1 / 2 : ℝ) ^ m * ‖f‖ := by
  have hpow : ∀ k ≤ m, (H_cap ^ k) f ∈ Band (b0 + k) ∧ (H_grid ^ k) (J f) = J ((H_cap ^ k) f) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simpa using hf, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨hmem, heq⟩ := ih (Nat.le_of_succ_le hk)
      have hlt : b0 + k < b := by omega
      have hmem' : H_cap ((H_cap ^ k) f) ∈ Band (b0 + (k + 1)) := by
        simpa [Nat.add_assoc] using hstep (b0 + k) hlt ((H_cap ^ k) f) hmem
      have heq' : (H_grid ^ (k + 1)) (J f) = J ((H_cap ^ (k + 1)) f) := by
        rw [pow_succ', pow_succ', clm_mul_apply, clm_mul_apply, heq, hinter (b0 + k) hlt _ hmem]
      exact ⟨by simpa [pow_succ', clm_mul_apply] using hmem', heq'⟩
  refine ⟨fun k hk => (hpow k hk).2, ?_⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg H_cap).trans hΛ1
  let c : ℂ := -Complex.I * (t : ℂ)
  have hc_norm : ‖c‖ = |t| := by
    simp [c, Complex.norm_I]
  have hseries1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((c • H_cap) ^ n) f)
      (NormedSpace.exp (c • H_cap) f) := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • H_cap)
    have h2 := (ContinuousLinearMap.apply ℂ H1 f).hasSum h1
    simpa only [ContinuousLinearMap.apply_apply, clm_smul_apply] using h2
  have hseries2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((c • H_grid) ^ n) (J f))
      (NormedSpace.exp (c • H_grid) (J f)) := by
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • H_grid)
    have h2 := (ContinuousLinearMap.apply ℂ H2 (J f)).hasSum h1
    simpa only [ContinuousLinearMap.apply_apply, clm_smul_apply] using h2
  have hseriesJ : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • J (((c • H_cap) ^ n) f))
      (J (NormedSpace.exp (c • H_cap) f)) := by
    simpa [map_smul] using J.hasSum hseries1
  have hdiff_sum : HasSum (fun n : ℕ =>
      ((n.factorial : ℂ)⁻¹) • (((c • H_grid) ^ n) (J f) - J (((c • H_cap) ^ n) f)))
      (NormedSpace.exp (c • H_grid) (J f) - J (NormedSpace.exp (c • H_cap) f)) := by
    simpa [smul_sub] using hseries2.sub hseriesJ
  have hvanish : ∀ n < m,
      ((n.factorial : ℂ)⁻¹) • (((c • H_grid) ^ n) (J f) - J (((c • H_cap) ^ n) f)) = 0 := by
    intro n hn
    rw [smul_pow, smul_pow, clm_smul_apply, clm_smul_apply,
      map_smul, (hpow n hn.le).2, sub_self, smul_zero]
  have htail_sum : HasSum (fun k : ℕ =>
      (((k + m).factorial : ℂ)⁻¹) •
        (((c • H_grid) ^ (k + m)) (J f) - J (((c • H_cap) ^ (k + m)) f)))
      (NormedSpace.exp (c • H_grid) (J f) - J (NormedSpace.exp (c • H_cap) f)) := by
    have h1 := (hasSum_nat_add_iff' m).mpr hdiff_sum
    have hfin : ∑ n ∈ Finset.range m,
        ((n.factorial : ℂ)⁻¹) • (((c • H_grid) ^ n) (J f) - J (((c • H_cap) ^ n) f)) = 0 :=
      Finset.sum_eq_zero fun n hn => hvanish n (Finset.mem_range.mp hn)
    rw [hfin, sub_zero] at h1
    exact h1
  have hterm_bound (k : ℕ) :
      ‖(((k + m).factorial : ℂ)⁻¹) •
        (((c • H_grid) ^ (k + m)) (J f) - J (((c • H_cap) ^ (k + m)) f))‖ ≤
        (2 * ‖f‖) * ((|t| * Λ) ^ (k + m) / ((k + m).factorial : ℝ)) := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hJ_le : ∀ x : H1, ‖J x‖ ≤ ‖x‖ := fun x =>
      (ContinuousLinearMap.le_opNorm J x).trans (mul_le_of_le_one_left (norm_nonneg x) hJ_norm)
    have h1 : ‖((c • H_grid) ^ (k + m)) (J f)‖ ≤ (|t| * Λ) ^ (k + m) * ‖f‖ := by
      calc
        ‖((c • H_grid) ^ (k + m)) (J f)‖ ≤ ‖c • H_grid‖ ^ (k + m) * ‖J f‖ :=
          clm_pow_apply_norm (c • H_grid) (J f) (k + m)
        _ ≤ ‖c • H_grid‖ ^ (k + m) * ‖f‖ :=
          mul_le_mul_of_nonneg_left (hJ_le f) (pow_nonneg (norm_nonneg _) _)
        _ ≤ (|t| * Λ) ^ (k + m) * ‖f‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply pow_le_pow_left₀ (norm_nonneg _)
          rw [norm_smul, hc_norm]
          exact mul_le_mul_of_nonneg_left hΛ2 (abs_nonneg t)
    have h2 : ‖J (((c • H_cap) ^ (k + m)) f)‖ ≤ (|t| * Λ) ^ (k + m) * ‖f‖ := by
      calc
        ‖J (((c • H_cap) ^ (k + m)) f)‖ ≤ ‖((c • H_cap) ^ (k + m)) f‖ := hJ_le _
        _ ≤ ‖c • H_cap‖ ^ (k + m) * ‖f‖ :=
          clm_pow_apply_norm (c • H_cap) f (k + m)
        _ ≤ (|t| * Λ) ^ (k + m) * ‖f‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply pow_le_pow_left₀ (norm_nonneg _)
          rw [norm_smul, hc_norm]
          exact mul_le_mul_of_nonneg_left hΛ1 (abs_nonneg t)
    have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hfac_nn : 0 ≤ ((k + m).factorial : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsub hfac_nn
    linarith [show ((k + m).factorial : ℝ)⁻¹ * ((|t| * Λ) ^ (k + m) * ‖f‖ + (|t| * Λ) ^ (k + m) * ‖f‖) =
      (2 * ‖f‖) * ((|t| * Λ) ^ (k + m) / ((k + m).factorial : ℝ)) by ring]
  have htail_summable : Summable (fun k : ℕ => (|t| * Λ) ^ (k + m) / ((k + m).factorial : ℝ)) := by
    have hfull : Summable (fun n : ℕ => (|t| * Λ) ^ n / (n.factorial : ℝ)) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (|t| * Λ)).summable
    exact (summable_nat_add_iff m).mpr hfull
  have hnorm_le := htail_sum.norm_le_of_bounded (htail_summable.mul_left (2 * ‖f‖)).hasSum hterm_bound
  rw [tsum_mul_left] at hnorm_le
  have htail_pow := taylor_tail_le_two_pow (by positivity : 0 ≤ |t| * Λ) hm
  calc
    ‖NormedSpace.exp (c • H_grid) (J f) - J (NormedSpace.exp (c • H_cap) f)‖
        ≤ (2 * ‖f‖) * ∑' k : ℕ, (|t| * Λ) ^ (k + m) / ((k + m).factorial : ℝ) := hnorm_le
    _ ≤ (2 * ‖f‖) * (2 * (1 / 2 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left htail_pow (by positivity)
    _ = 4 * (1 / 2 : ℝ) ^ m * ‖f‖ := by ring

theorem full_register_operator_error
    (P_val L : H1 →L[ℂ] H1) (U J : H1 →L[ℂ] H2)
    (R2 δ : ℝ) (hR2 : 0 ≤ R2) (hδ : 0 ≤ δ)
    (hL_supp : L = P_val.comp (L.comp P_val))
    (hL_norm : ‖L‖ ≤ R2)
    (hU_norm : ‖U‖ ≤ 1) (hJ_norm : ‖J‖ ≤ 1)
    (hP_norm : ‖P_val‖ ≤ 1)
    (hP_sa : IsSelfAdjoint P_val)
    (hfwd : ‖(U - J).comp P_val‖ ≤ δ) :
    ‖U.comp (L.comp (ContinuousLinearMap.adjoint U)) -
      J.comp (L.comp (ContinuousLinearMap.adjoint J))‖ ≤
      2 * R2 * δ := by
  have hsplit : U.comp (L.comp (ContinuousLinearMap.adjoint U)) -
      J.comp (L.comp (ContinuousLinearMap.adjoint J)) =
      ((U - J).comp P_val).comp (L.comp (P_val.comp (ContinuousLinearMap.adjoint U))) +
      (J.comp P_val).comp (L.comp (ContinuousLinearMap.adjoint ((U - J).comp P_val))) := by
    have hadj : ContinuousLinearMap.adjoint ((U - J).comp P_val) =
        P_val.comp (ContinuousLinearMap.adjoint U - ContinuousLinearMap.adjoint J) := by
      rw [ContinuousLinearMap.adjoint_comp, map_sub]
      have hPa : ContinuousLinearMap.adjoint P_val = P_val := hP_sa.star_eq
      rw [hPa]
    rw [hadj]
    ext v
    have hL_v : ∀ x : H1, L x = P_val (L (P_val x)) := fun x =>
      congrArg (fun T : H1 →L[ℂ] H1 => T x) hL_supp
    simp only [ContinuousLinearMap.comp_apply, clm_sub_apply, map_sub, clm_add_apply]
    have h1 := hL_v (ContinuousLinearMap.adjoint U v)
    have h2 := hL_v (ContinuousLinearMap.adjoint J v)
    rw [h1, h2]
    abel
  rw [hsplit]
  have h1 : ‖((U - J).comp P_val).comp (L.comp (P_val.comp (ContinuousLinearMap.adjoint U)))‖ ≤ R2 * δ := by
    have hUa : ‖ContinuousLinearMap.adjoint U‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact hU_norm
    calc
      _ ≤ ‖(U - J).comp P_val‖ * (‖L‖ * (‖P_val‖ * ‖ContinuousLinearMap.adjoint U‖)) := by
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ δ * (R2 * (1 * 1)) := by
        apply mul_le_mul hfwd
          (mul_le_mul hL_norm (mul_le_mul hP_norm hUa (norm_nonneg _) (by norm_num))
            (by positivity) hR2)
          (by positivity) hδ
      _ = R2 * δ := by ring
  have h2 : ‖(J.comp P_val).comp (L.comp (ContinuousLinearMap.adjoint ((U - J).comp P_val)))‖ ≤ R2 * δ := by
    have hda : ‖ContinuousLinearMap.adjoint ((U - J).comp P_val)‖ ≤ δ := by
      rw [LinearIsometryEquiv.norm_map]; exact hfwd
    calc
      _ ≤ (‖J‖ * ‖P_val‖) * (‖L‖ * ‖ContinuousLinearMap.adjoint ((U - J).comp P_val)‖) := by
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity))
      _ ≤ (1 * 1) * (R2 * δ) := by
        apply mul_le_mul (mul_le_mul hJ_norm hP_norm (norm_nonneg _) (by norm_num))
          (mul_le_mul hL_norm hda (norm_nonneg _) hR2) (by positivity) (by norm_num)
      _ = R2 * δ := by ring
  exact (norm_add_le _ _).trans (by linarith)

theorem block_propagator_factorization (B_I C_I : H →L[ℂ] H) (s τ : ℝ) :
    let W : ℝ → H →L[ℂ] H := fun u =>
      NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B_I) *
        NormedSpace.exp ((-Complex.I * (u : ℂ)) • (B_I + C_I)) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B_I)
    let H_I : ℝ → H →L[ℂ] H := fun u =>
      NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B_I) * C_I *
        NormedSpace.exp ((-Complex.I * ((s + u : ℝ) : ℂ)) • B_I)
    W 0 = 1 ∧ HasDerivAt W ((-Complex.I) • (H_I τ * W τ)) τ := by
  intro W H_I
  have hexp_add : ∀ {X Y : H →L[ℂ] H}, Commute X Y →
      NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := fun hxy =>
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
  constructor
  · dsimp [W]
    simp only [add_zero, mul_zero, zero_smul, NormedSpace.exp_zero, mul_one]
    rw [← hexp_add ((Commute.refl B_I).smul_left _ |>.smul_right _)]
    have h0 : (Complex.I * (s : ℂ)) • B_I + (-Complex.I * (s : ℂ)) • B_I = 0 := by
      rw [← add_smul]; simp
    rw [h0, NormedSpace.exp_zero]
  · let E1 : ℝ → H →L[ℂ] H := fun u => NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B_I)
    let E2 : ℝ → H →L[ℂ] H := fun u => NormedSpace.exp ((-Complex.I * (u : ℂ)) • (B_I + C_I))
    let E0 : H →L[ℂ] H := NormedSpace.exp ((-Complex.I * (s : ℂ)) • B_I)
    have hE1 : HasDerivAt E1 (Complex.I • (B_I * E1 τ)) τ := by
      have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (Complex.I • B_I)))
          (NormedSpace.exp ((s + τ) • (Complex.I • B_I)) * (Complex.I • B_I)) (s + τ) :=
        hasDerivAt_exp_smul_const (Complex.I • B_I) (s + τ)
      have hadd : HasDerivAt (fun u : ℝ => s + u) 1 τ := (hasDerivAt_id τ).const_add s
      have hc := h1.scomp τ hadd
      have hcomm : NormedSpace.exp ((s + τ) • (Complex.I • B_I)) * (Complex.I • B_I) =
          (Complex.I • B_I) * NormedSpace.exp ((s + τ) • (Complex.I • B_I)) :=
        (((Commute.refl (Complex.I • B_I)).smul_left (s + τ)).exp_left).eq
      rw [hcomm, one_smul] at hc
      have hsmul1 : ∀ u : ℝ, u • (Complex.I • B_I) = (Complex.I * (u : ℂ)) • B_I := fun u => by
        rw [clm_real_smul_eq_complex u (Complex.I • B_I), smul_smul, mul_comm]
      have hfun : ((fun u : ℝ => NormedSpace.exp (u • (Complex.I • B_I))) ∘ (fun u : ℝ => s + u)) = E1 := by
        funext u; dsimp [E1]; rw [hsmul1 (s + u)]
      change HasDerivAt ((fun u : ℝ => NormedSpace.exp (u • (Complex.I • B_I))) ∘ (fun u : ℝ => s + u)) _ τ at hc
      rw [hfun, hsmul1 (s + τ), smul_mul_assoc] at hc
      exact hc
    have hE2 : HasDerivAt E2 ((-Complex.I) • ((B_I + C_I) * E2 τ)) τ := by
      have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ((-Complex.I) • (B_I + C_I))))
          (NormedSpace.exp (τ • ((-Complex.I) • (B_I + C_I))) * ((-Complex.I) • (B_I + C_I))) τ :=
        hasDerivAt_exp_smul_const ((-Complex.I) • (B_I + C_I)) τ
      have hcomm : NormedSpace.exp (τ • ((-Complex.I) • (B_I + C_I))) * ((-Complex.I) • (B_I + C_I)) =
          ((-Complex.I) • (B_I + C_I)) * NormedSpace.exp (τ • ((-Complex.I) • (B_I + C_I))) :=
        (((Commute.refl ((-Complex.I) • (B_I + C_I))).smul_left τ).exp_left).eq
      rw [hcomm] at h1
      have hsmul2 : ∀ u : ℝ, u • ((-Complex.I) • (B_I + C_I)) = (-Complex.I * (u : ℂ)) • (B_I + C_I) := fun u => by
        rw [clm_real_smul_eq_complex u ((-Complex.I) • (B_I + C_I)), smul_smul, mul_comm]
      have hfun : (fun u : ℝ => NormedSpace.exp (u • ((-Complex.I) • (B_I + C_I)))) = E2 := by
        funext u; dsimp [E2]; rw [hsmul2 u]
      rw [hfun, hsmul2 τ, smul_mul_assoc] at h1
      exact h1
    have hprod := (hE1.mul hE2).mul_const E0
    apply hprod.congr_deriv
    have hcomm_E1 : E1 τ * B_I = B_I * E1 τ :=
      (((Commute.refl B_I).smul_left (Complex.I * ((s + τ : ℝ) : ℂ))).exp_left).eq
    have hcancel : NormedSpace.exp ((-Complex.I * ((s + τ : ℝ) : ℂ)) • B_I) * E1 τ = 1 := by
      dsimp [E1]
      rw [← hexp_add ((Commute.refl B_I).smul_left _ |>.smul_right _)]
      have h0 : (-Complex.I * ((s + τ : ℝ) : ℂ)) • B_I + (Complex.I * ((s + τ : ℝ) : ℂ)) • B_I = 0 := by
        rw [← add_smul]; simp
      rw [h0, NormedSpace.exp_zero]
    have hHIW : H_I τ * W τ = E1 τ * C_I * E2 τ * E0 := by
      dsimp [H_I, W, E1, E2, E0]
      calc
        E1 τ * C_I * NormedSpace.exp ((-Complex.I * ((s + τ : ℝ) : ℂ)) • B_I) *
            (E1 τ * E2 τ * E0)
            = E1 τ * C_I * (NormedSpace.exp ((-Complex.I * ((s + τ : ℝ) : ℂ)) • B_I) * E1 τ) *
                E2 τ * E0 := by simp [mul_assoc]
        _ = E1 τ * C_I * E2 τ * E0 := by rw [hcancel, mul_one]
    rw [hHIW]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg, neg_mul,
      smul_add, ← hcomm_E1, mul_assoc]
    abel

theorem dyson_shell_support {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (A_fast B_rem : H →L[ℂ] H) (P_shell : ℕ → H →L[ℂ] H)
    (hfast_comm : ∀ b : ℕ, A_fast * P_shell b = P_shell b * A_fast)
    (hrem_shift : ∀ b : ℕ, (1 - P_shell (b + 1)) * B_rem * P_shell b = 0)
    (hmono : ∀ a b : ℕ, a ≤ b → P_shell b * P_shell a = P_shell a) :
    ∀ (k b0 : ℕ) (s : Fin k → ℝ),
      (1 - P_shell (b0 + k)) *
        (List.ofFn fun i : Fin k =>
          NormedSpace.exp ((Complex.I * (s i : ℂ)) • A_fast) * B_rem *
            NormedSpace.exp ((-(Complex.I * (s i : ℂ))) • A_fast)).prod *
        P_shell b0 = 0 := by
  have hexp_comm : ∀ (z : ℂ) (b : ℕ),
      NormedSpace.exp (z • A_fast) * P_shell b = P_shell b * NormedSpace.exp (z • A_fast) := by
    intro z b
    have hc : Commute (z • A_fast) (P_shell b) := by
      change (z • A_fast) * P_shell b = P_shell b * (z • A_fast)
      rw [smul_mul_assoc, mul_smul_comm, hfast_comm b]
    exact hc.exp_left.eq
  intro k
  induction k with
  | zero =>
    intro b0 _
    simp only [add_zero, List.ofFn_zero, List.prod_nil, mul_one, sub_mul, one_mul]
    rw [hmono b0 b0 le_rfl, sub_self]
  | succ k ih =>
    intro b0 s
    rw [List.ofFn_succ, List.prod_cons]
    let E0 := NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * B_rem *
      NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast)
    let rest := (List.ofFn fun i : Fin k =>
      NormedSpace.exp ((Complex.I * (s i.succ : ℂ)) • A_fast) * B_rem *
        NormedSpace.exp ((-(Complex.I * (s i.succ : ℂ))) • A_fast)).prod
    have hrest_in : rest * P_shell b0 = P_shell (b0 + k) * (rest * P_shell b0) := by
      have h0 : (1 - P_shell (b0 + k)) * rest * P_shell b0 = 0 := ih b0 (fun i => s i.succ)
      rw [sub_mul, one_mul, sub_mul, mul_assoc, sub_eq_zero] at h0
      exact h0
    have hE0_shift : (1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k) = 0 := by
      dsimp [E0]
      have h1 : (1 - P_shell (b0 + k + 1)) * NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) =
          NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * (1 - P_shell (b0 + k + 1)) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hexp_comm]
      calc
        (1 - P_shell (b0 + k + 1)) * (NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) * B_rem *
            NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast)) * P_shell (b0 + k)
            = ((1 - P_shell (b0 + k + 1)) * NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast)) * B_rem *
              (NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast) * P_shell (b0 + k)) := by
          simp only [mul_assoc]
        _ = NormedSpace.exp ((Complex.I * (s 0 : ℂ)) • A_fast) *
            ((1 - P_shell (b0 + k + 1)) * B_rem * P_shell (b0 + k)) *
            NormedSpace.exp ((-(Complex.I * (s 0 : ℂ))) • A_fast) := by
          rw [h1, hexp_comm]; simp only [mul_assoc]
        _ = 0 := by rw [hrem_shift (b0 + k), mul_zero, zero_mul]
    have hstep : (1 - P_shell (b0 + (k + 1))) * (E0 * rest) * P_shell b0 =
        ((1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k)) * (rest * P_shell b0) := by
      have hadd : b0 + (k + 1) = b0 + k + 1 := by omega
      rw [hadd]
      calc
        (1 - P_shell (b0 + k + 1)) * (E0 * rest) * P_shell b0
            = (1 - P_shell (b0 + k + 1)) * E0 * (rest * P_shell b0) := by simp only [mul_assoc]
        _ = (1 - P_shell (b0 + k + 1)) * E0 * (P_shell (b0 + k) * (rest * P_shell b0)) := by
          conv_lhs => rw [hrest_in]
        _ = ((1 - P_shell (b0 + k + 1)) * E0 * P_shell (b0 + k)) * (rest * P_shell b0) := by
          simp only [mul_assoc]
    rw [hstep, hE0_shift, zero_mul]

end Digitization.BufferedEvolution
