module

public import Gromov.CurvedNonlinear.Tools.WaveRecovery
public import Gromov.Physics.Core.NashMoser
public import Gromov.Physics.YangMills.Prolonged.Recovery

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.CurvedNonlinear.WaveRecovery

def differentialInverse (m k : ℕ) : Prop :=
  ∃ r : Vec 3 → FieldJet k →L[ℝ] Vec 3, ContDiff ℝ ∞ r ∧
    ∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ → ∀ x,
      r x (jet k (ymCovDeriv su2 (spatial m) φ) x) = φ x

def SharpInverse : Prop := ∀ m k : ℕ, differentialInverse m k ↔ m + 1 ≤ k

private def Measured (m k : ℕ) (u : YMGauge 3 3 → Vec 3 → ℝ) : Prop :=
  ∃ r : Vec 3 → FieldJet k →L[ℝ] ℝ, ContDiff ℝ ∞ r ∧
    ∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ → ∀ x,
      r x (jet k (ymCovDeriv su2 (spatial m) φ) x) = u φ x

variable {m k : ℕ} {u v : YMGauge 3 3 → Vec 3 → ℝ}

private lemma Measured.mono (h : Measured m k u) {l : ℕ} (hkl : k ≤ l) : Measured m l u := by
  obtain ⟨r, hr, he⟩ := h
  exact ⟨fun x => (r x).comp (truncateTower hkl), hr.clm_comp contDiff_const, he⟩

private lemma Measured.sub (hu : Measured m k u) (hv : Measured m k v) :
    Measured m k (fun φ x => u φ x - v φ x) := by
  obtain ⟨r, hr, he⟩ := hu
  obtain ⟨s, hs, hf⟩ := hv
  refine ⟨r - s, hr.sub hs, ?_⟩
  intro φ hφ x
  exact congrArg₂ (· - ·) (he φ hφ x) (hf φ hφ x)

private lemma Measured.scale (hu : Measured m k u) {c : Vec 3 → ℝ} (hc : ContDiff ℝ ∞ c) :
    Measured m k (fun φ x => c x * u φ x) := by
  obtain ⟨r, hr, he⟩ := hu
  let T : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  refine ⟨fun x => (T (c x)).comp (r x), (T.contDiff.comp hc).clm_comp hr, ?_⟩
  intro φ hφ x
  exact congrArg (c x * ·) (he φ hφ x)

private lemma covariantSmooth (m : ℕ) {φ : YMGauge 3 3} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (ymCovDeriv su2 (spatial m) φ) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_pi.mpr fun i =>
    Prolonged.ymCovDeriv_contDiffAt su2 (spatial_smooth m).contDiffAt hφ.contDiffAt i

private lemma Measured.partial (hu : Measured m k u) (i : Fin 3) :
    Measured m (k + 1) (fun φ => pderiv i (u φ)) := by
  obtain ⟨r, hr, he⟩ := hu
  refine ⟨advance id r i, contDiff_iff_contDiffAt.mpr fun _ =>
    advance_smooth contDiffAt_id hr.contDiffAt i, ?_⟩
  intro φ hφ x
  dsimp only
  rw [← funext (he φ hφ)]
  exact advance_eval (g := id) contDiffAt_id hr.contDiffAt (covariantSmooth m hφ).contDiffAt i

private lemma measuredCovariant (m k : ℕ) (i a : Fin 3) :
    Measured m k (fun φ x => ymCovDeriv su2 (spatial m) φ x i a) := by
  let P : (Fin 3 → Vec 3) →L[ℝ] Vec 3 := ContinuousLinearMap.proj i
  let Q : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  refine ⟨fun _ => Q.comp (P.comp (jetVal0 k)), contDiff_const, ?_⟩
  intro φ _ x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, jetVal0_jet]
  rfl

private lemma measuredAd (m k : ℕ) (i a : Fin 3) :
    Measured m k (fun φ x =>
      su2.bracket (spatial m x 2) (ymCovDeriv su2 (spatial m) φ x i) a) := by
  let P : (Fin 3 → Vec 3) →L[ℝ] Vec 3 := ContinuousLinearMap.proj i
  let Q : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  refine ⟨fun x => Q.comp ((su2.bracketCLM (spatial m x 2)).comp (P.comp (jetVal0 k))),
    contDiff_const.clm_comp ((su2.bracketCLM.contDiff.comp
      (contDiff_pi.mp (spatial_smooth m) 2)).clm_comp contDiff_const), ?_⟩
  intro φ _ x
  simp only [ContinuousLinearMap.comp_apply, jetVal0_jet, su2.bracketCLM_apply]
  rfl

private lemma measuredCurvature (m : ℕ) (i a : Fin 3) (h0 : ∀ x, spatial m x i = 0) :
    Measured m 1 (fun φ x => su2.bracket (ymCurvature su2 (spatial m) x i 2) (φ x) a) := by
  obtain ⟨r, hr, he⟩ := (((measuredCovariant m 0 2 a).partial i).sub
    ((measuredCovariant m 0 i a).partial 2)).sub (measuredAd m 1 i a)
  refine ⟨r, hr, ?_⟩
  intro φ hφ x
  have h := ym_curv_bracket_identity su2 (A := spatial m) (φ := φ) (x := x)
    (Filter.Eventually.of_forall fun _ => (spatial_smooth m).contDiffAt)
    (Filter.Eventually.of_forall fun _ => hφ.contDiffAt) i 2
  rw [h0, su2.bracket_zero_left, add_zero] at h
  have hd := fun j => (contDiff_pi.mp (covariantSmooth m hφ) j).differentiable (by simp) x
  rw [he φ hφ]
  dsimp only
  rw [pderiv_pi_apply _ _ (hd 2), pderiv_pi_apply _ _ (hd i)]
  exact congrFun h.symm a

private lemma magnetic (m : ℕ) (x : Vec 3) (i : Fin 3) (hi : i ≠ 2) :
    ymCurvature su2 (spatial m) x i 2 =
      if i = 0 then x 2 ^ m • eVec 1 else eVec 0 := by
  let v : Vec 3 := if i = 0 then x 2 ^ m • eVec 1 else eVec 0
  have hz : (fun y => spatial m y i) = fun _ => 0 := by
    fin_cases i <;> first | rfl | contradiction
  have ht : ∀ t : ℝ, spatial m (x + t • eVec i) 2 = spatial m x 2 + t • v := by
    intro t
    fin_cases i
    · simp [v, spatial, wave, profile, initial, eVec, add_mul, add_smul, smul_smul, add_assoc]
    · simp [v, spatial, wave, profile, initial, eVec, add_smul, add_right_comm]
    · contradiction
  rw [ymCurvature, hz, pderiv_const, congrFun hz x, su2.bracket_zero_left, sub_zero, add_zero]
  apply (hasDerivAt_pderiv_line i
    ((contDiff_pi.mp (spatial_smooth m) 2).differentiable (by simp) x)).unique
  simp_rw [ht]
  simpa using (hasDerivAt_const (0 : ℝ) (spatial m x 2)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).smul_const v)

private lemma measuredSecond (m : ℕ) : Measured m 1 (fun φ x => φ x 1) := by
  have h := measuredCurvature m 1 2 (fun _ => rfl)
  simp only [magnetic m _ 1 (by decide)] at h
  simpa [su2, su2Bracket, eVec] using h

private lemma measuredThird (m : ℕ) : Measured m 1 (fun φ x => φ x 2) := by
  have h := (measuredCurvature m 1 1 (fun _ => rfl)).scale (contDiff_const (c := (-1 : ℝ)))
  simp only [magnetic m _ 1 (by decide)] at h
  simpa [su2, su2Bracket, eVec] using h

private lemma measuredWeighted (m : ℕ) : Measured m 1 (fun φ x => x 2 ^ m * φ x 0) := by
  have h := (measuredCurvature m 0 2 (fun _ => rfl)).scale (contDiff_const (c := (-1 : ℝ)))
  simp only [magnetic m _ 0 (by decide)] at h
  simpa [su2, su2Bracket, eVec] using h

private lemma smoothCoord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Vec 3 => x i) :=
  contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i

private lemma measuredSlope (m : ℕ) :
    Measured m 1 (fun φ => pderiv 2 (fun x => φ x 0)) := by
  obtain ⟨r, hr, he⟩ := (measuredCovariant m 1 2 0).sub
    ((measuredThird m).scale ((smoothCoord 0).mul ((smoothCoord 2).pow m)))
  refine ⟨r, hr, ?_⟩
  intro φ hφ x
  rw [he φ hφ]
  dsimp only
  rw [pderiv_pi_apply _ _ (hφ.differentiable (by simp) x)]
  simp [ymCovDeriv, spatial, wave, profile, initial, su2, su2Bracket, eVec]

private lemma partialPower (n : ℕ) (x : Vec 3) :
    pderiv 2 (fun y : Vec 3 => y 2 ^ (n + 1)) x = ((n + 1 : ℕ) : ℝ) * x 2 ^ n := by
  rw [pderiv, fderiv_fun_pow (n + 1) ((smoothCoord 2).differentiable (by simp) x)]
  change ((n + 1) • x 2 ^ n) * pderiv 2 (fun y : Vec 3 => y 2) x = _
  simp [pderiv_coord, nsmul_eq_mul]

private lemma lowerPower {n : ℕ} (hk : 1 ≤ k)
    (h : Measured m k (fun φ x => x 2 ^ (n + 1) * φ x 0)) :
    Measured m (k + 1) (fun φ x => x 2 ^ n * φ x 0) := by
  have hp := (smoothCoord 2).pow (n + 1)
  have hd := ((measuredSlope m).mono (show 1 ≤ k + 1 by omega)).scale hp
  obtain ⟨r, hr, he⟩ := ((h.partial 2).sub hd).scale
    (contDiff_const (c := ((n + 1 : ℕ) : ℝ)⁻¹))
  refine ⟨r, hr, ?_⟩
  intro φ hφ x
  rw [he φ hφ]
  dsimp only
  rw [pderiv_mul _ (hp.differentiable (by simp) x)
    ((contDiff_pi.mp hφ 0).differentiable (by simp) x), partialPower,
    add_sub_cancel_right, mul_assoc, inv_mul_cancel_left₀ (by positivity)]

private lemma recoverWeighted (n : ℕ) (hk : 1 ≤ k)
    (h : Measured m k (fun φ x => x 2 ^ n * φ x 0)) :
    Measured m (k + n) (fun φ x => φ x 0) := by
  induction n generalizing k with
  | zero => simpa using h
  | succ n ih =>
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact ih (by omega) (lowerPower hk h)

theorem globalRecovery (hk : m + 1 ≤ k) : differentialInverse m k := by
  have h : ∀ i : Fin 3, Measured m k (fun φ x => φ x i) := by
    intro i
    fin_cases i
    · exact (recoverWeighted m le_rfl (measuredWeighted m)).mono (by omega)
    · exact (measuredSecond m).mono (by omega)
    · exact (measuredThird m).mono (by omega)
  unfold Measured at h
  choose r hr he using h
  let T := ContinuousLinearMap.piEquivL ℝ (FieldJet k) (fun _ : Fin 3 => ℝ)
  have hT := ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (n := ∞)
    (E := Fin 3 → FieldJet k →L[ℝ] ℝ) (F := FieldJet k →L[ℝ] Vec 3) T
  refine ⟨fun x => T (fun i => r i x), hT.comp (contDiff_pi.mpr hr), ?_⟩
  intro φ hφ x
  exact funext fun i => he i φ hφ x

theorem sharpInverse : SharpInverse := by
  intro m k
  refine ⟨?_, globalRecovery⟩
  rintro ⟨r, _, he⟩
  exact necessary (r := r 0) fun φ hφ => he φ hφ 0

end Gromov.CurvedNonlinear.WaveRecovery
end
