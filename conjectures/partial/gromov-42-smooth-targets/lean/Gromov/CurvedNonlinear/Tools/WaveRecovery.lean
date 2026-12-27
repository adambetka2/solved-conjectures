module

public import Gromov.Physics.YangMills.Inverse
public import Gromov.Targets
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.CurvedNonlinear.WaveRecovery

def profile (m : ℕ) (x : Vec 4) : Vec 3 :=
  x 1 • eVec 0 + (x 0 * (x 2 + x 3) ^ m) • eVec 1

def wave (m : ℕ) : YMField 4 3 := fun x => ![0, 0, profile m x, profile m x]

def initial (x : Vec 3) : Vec 4 := ![x 0, x 1, x 2, 0]

def spatial (m : ℕ) : YMField 3 3 := fun x i => wave m (initial x) i.castSucc

def electric (m : ℕ) : YMField 3 3 := fun x i =>
  ymCurvature su2 (wave m) (initial x) i.castSucc 3

def sourceFree (A : YMField 4 3) : Prop :=
  ∀ x j, ymCurvatureDeriv su2 A x 0 0 j + ymCurvatureDeriv su2 A x 1 1 j +
    ymCurvatureDeriv su2 A x 2 2 j - ymCurvatureDeriv su2 A x 3 3 j = 0

abbrev FieldJet (k : ℕ) := Tower 3 k (Fin 3 → Vec 3)

def recovers (m k : ℕ) (r : FieldJet k → Vec 3) : Prop :=
  ∀ φ : YMGauge 3 3, ContDiff ℝ ∞ φ →
    r (jet k (ymCovDeriv su2 (spatial m) φ) 0) = φ 0

def SharpRecovery : Prop :=
  ∀ m : ℕ, ContDiff ℝ ∞ (wave m) ∧ sourceFree (wave m) ∧
    (∀ x, ymGauss su2 (spatial m) (electric m) x = 0) ∧
    (∀ k : ℕ, (∃ r, recovers m k r) ↔ m + 1 ≤ k) ∧
    (∀ k : ℕ, m + 1 ≤ k → ∃ r : FieldJet k →ₗ[ℝ] Vec 3, recovers m k r)

private lemma coord {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (fun x : Vec n => x i) :=
  contDiff_apply ℝ (fun _ : Fin n => ℝ) i

private lemma profile_smooth (m : ℕ) : ContDiff ℝ ∞ (profile m) :=
  ((coord 1).smul contDiff_const).add
    (((coord 0).mul (((coord 2).add (coord 3)).pow m)).smul contDiff_const)

theorem wave_smooth (m : ℕ) : ContDiff ℝ ∞ (wave m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact profile_smooth m
  · exact profile_smooth m

private lemma initial_smooth : ContDiff ℝ ∞ initial := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact coord 0
  · exact coord 1
  · exact coord 2
  · exact contDiff_const

theorem spatial_smooth (m : ℕ) : ContDiff ℝ ∞ (spatial m) :=
  contDiff_pi.mpr fun i => (contDiff_pi.mp (wave_smooth m) i.castSucc).comp initial_smooth

private lemma along {n : ℕ} {f : Vec n → Vec 3} (hf : ContDiff ℝ ∞ f)
    (x : Vec n) (i : Fin n) (v : Vec 3)
    (h : ∀ t : ℝ, f (x + t • eVec i) = f x + t • v) : pderiv i f x = v := by
  apply (hasDerivAt_pderiv_line i (hf.differentiable (by simp) x)).unique
  simp_rw [h]
  simpa using (hasDerivAt_const (0 : ℝ) (f x)).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)

private lemma same_lines {f : Vec 4 → Vec 3} (hf : ContDiff ℝ ∞ f) (x : Vec 4)
    (h : ∀ t : ℝ, f (x + t • eVec 2) = f (x + t • eVec 3)) :
    pderiv 2 f x = pderiv 3 f x := by
  apply (hasDerivAt_pderiv_line 2 (hf.differentiable (by simp) x)).unique
  simp_rw [h]
  exact hasDerivAt_pderiv_line 3 (hf.differentiable (by simp) x)

private def transverse (m : ℕ) (x : Vec 4) : Vec 3 := (x 2 + x 3) ^ m • eVec 1

private lemma transverse_smooth (m : ℕ) : ContDiff ℝ ∞ (transverse m) :=
  (((coord 2).add (coord 3)).pow m).smul contDiff_const

private lemma profile_x (m : ℕ) (x : Vec 4) :
    pderiv 0 (profile m) x = transverse m x := by
  apply along (profile_smooth m)
  intro t
  simp [profile, transverse, eVec, add_mul, add_smul, smul_smul, add_assoc]

private lemma profile_y (m : ℕ) (x : Vec 4) :
    pderiv 1 (profile m) x = eVec 0 := by
  apply along (profile_smooth m)
  intro t
  simp [profile, eVec, add_smul, add_right_comm]

private lemma profile_null (m : ℕ) (x : Vec 4) :
    pderiv 2 (profile m) x = pderiv 3 (profile m) x := by
  apply same_lines (profile_smooth m)
  intro t
  simp [profile, eVec, add_assoc, add_comm, add_left_comm]

private lemma transverse_x (m : ℕ) (x : Vec 4) : pderiv 0 (transverse m) x = 0 := by
  apply along (transverse_smooth m)
  intro t
  simp [transverse, eVec]

private lemma transverse_null (m : ℕ) (x : Vec 4) :
    pderiv 2 (transverse m) x = pderiv 3 (transverse m) x := by
  apply same_lines (transverse_smooth m)
  intro t
  simp [transverse, eVec, add_assoc, add_comm, add_left_comm]

private lemma curvature (m : ℕ) (x : Vec 4) (i j : Fin 4) :
    ymCurvature su2 (wave m) x i j =
      ![![0, 0, transverse m x, transverse m x], ![0, 0, eVec 0, eVec 0],
        ![-transverse m x, -eVec 0, 0, 0], ![-transverse m x, -eVec 0, 0, 0]] i j := by
  fin_cases i <;> fin_cases j <;>
    simp [ymCurvature, wave, pderiv_const, profile_x, profile_y, profile_null,
      su2.bracket_zero_left, su2.bracket_zero_right, su2.bracket_self]

theorem wave_sourceFree (m : ℕ) : sourceFree (wave m) := by
  intro x j
  fin_cases j <;>
    simp [ymCurvatureDeriv, curvature, pderiv_const, pderiv_neg, transverse_x, transverse_null,
      wave, su2.bracket_zero_left, su2.bracket_zero_right]

theorem gauss (m : ℕ) (x : Vec 3) : ymGauss su2 (spatial m) (electric m) x = 0 := by
  have hd : pderiv 0 (fun y => transverse m (initial y)) x = 0 := by
    apply along ((transverse_smooth m).comp initial_smooth)
    intro t
    simp [transverse, initial, eVec]
  simp [ymGauss, spatial, electric, Fin.sum_univ_three, curvature, wave,
    pderiv_const, hd, su2.bracket_zero_left, su2.bracket_zero_right]

private lemma vanishing {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec 3 → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (m j : ℕ) (hj : j ≤ m) :
    iteratedFDeriv ℝ j (fun x : Vec 3 => x 2 ^ m • f x) 0 = 0 := by
  induction m generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero]
    simp [h0]
  | succ m ih =>
    simp_rw [pow_succ', mul_smul]
    apply norm_le_zero_iff.mp
    refine (norm_iteratedFDeriv_smul_le (coord 2) (((coord 2).pow m).smul hf) 0
      (n := j) (by simp)).trans (le_of_eq ?_)
    apply Finset.sum_eq_zero
    intro i hi
    by_cases h : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero]
      simp
    erw [ih (j - i) (by omega)]
    rw [norm_zero, mul_zero]

private def probe (x : Vec 3) : Fin 3 → Vec 3 :=
  x 0 • ![0, 0, su2.bracket (eVec 1) (eVec 0)]

private lemma constant_probe (m : ℕ) :
    ymCovDeriv su2 (spatial m) (fun _ => eVec 0) = fun x => x 2 ^ m • probe x := by
  funext x i
  fin_cases i <;>
    simp [ymCovDeriv, pderiv_const, spatial, wave, profile, initial, probe,
      su2.bracket_zero_left, su2.bracket_add_left, su2.bracket_smul_left,
      su2.bracket_self, smul_smul, mul_comm]

theorem invisible (m k : ℕ) (hk : k ≤ m) :
    jet k (ymCovDeriv su2 (spatial m) (fun _ => eVec 0)) 0 =
      jet k (ymCovDeriv su2 (spatial m) (fun _ => 0)) 0 := by
  have hp : ContDiff ℝ ∞ probe := (coord 0).smul contDiff_const
  have hz : ymCovDeriv su2 (spatial m) (fun _ => 0) = fun _ => 0 := by
    funext x i
    rw [ymCovDeriv, pderiv_const, su2.bracket_zero_right, add_zero]
    rfl
  rw [constant_probe, hz]
  funext j
  unfold jet
  rw [vanishing hp (by simp [probe]) m j.val (by omega), iteratedFDeriv_fun_zero]
  rfl

theorem necessary {m k : ℕ} {r : FieldJet k → Vec 3} (h : recovers m k r) : m + 1 ≤ k := by
  by_contra! hlt
  have hc := h (fun _ => eVec 0) contDiff_const
  rw [invisible m k (by omega), h (fun _ => 0) contDiff_const] at hc
  have he := congrFun hc 0
  simp [eVec] at he

private def axis : ℝ →L[ℝ] Vec 3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (eVec 2)

private lemma axis_one : axis 1 = eVec 2 := by
  change (1 : ℝ) • (eVec 2 : Vec 3) = _
  rw [one_smul]

private lemma gauge_smooth (m : ℕ) {φ : YMGauge 3 3} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (ymCovDeriv su2 (spatial m) φ) :=
  contDiff_pi.mpr fun i => (pderiv_contDiff i hφ).add
    (su2.bracket_contDiff (contDiff_pi.mp (spatial_smooth m) i) hφ)

def sample {k m : ℕ} (hk : m + 1 ≤ k) (i j a : Fin 3) :
    FieldJet k →ₗ[ℝ] ℝ where
  toFun z := z ⟨m + 1, by omega⟩
    (Fin.snoc (α := fun _ => Vec 3) (fun _ => eVec 2) (eVec i)) j a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def slope (η : YMField 3 3) (i j a : Fin 3) (t : ℝ) :=
  pderiv i (fun x => η x j) (axis t) a

private lemma slope_smooth {η : YMField 3 3} (hη : ContDiff ℝ ∞ η) (i j a : Fin 3) :
    ContDiff ℝ ∞ (slope η i j a) :=
  (contDiff_pi.mp (pderiv_contDiff i (contDiff_pi.mp hη j)) a).comp axis.contDiff

private lemma sample_eval {k m : ℕ} (hk : m + 1 ≤ k) {η : YMField 3 3}
    (hη : ContDiff ℝ ∞ η) (i j a : Fin 3) :
    sample hk i j a (jet k η 0) = iteratedDeriv m (slope η i j a) 0 := by
  let P : (Fin 3 → Vec 3) →L[ℝ] Vec 3 := ContinuousLinearMap.proj j
  let Q : Vec 3 →L[ℝ] ℝ := ContinuousLinearMap.proj a
  let T : (Vec 3 →L[ℝ] (Fin 3 → Vec 3)) →L[ℝ] ℝ :=
    Q.comp (P.comp (ContinuousLinearMap.apply ℝ _ (eVec i)))
  have he : slope η i j a = (T ∘ fderiv ℝ η) ∘ axis := by
    funext t
    change fderiv ℝ (P ∘ η) (axis t) (eVec i) a = _
    rw [(P.hasFDerivAt.comp _ (hη.differentiable (by simp) (axis t)).hasFDerivAt).fderiv]
    rfl
  have hd : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  rw [he, iteratedDeriv_eq_iteratedFDeriv, axis.iteratedFDeriv_comp_right
    (T.contDiff.comp hd) 0 (by simp), map_zero, T.iteratedFDeriv_comp_left
    hd.contDiffAt (by simp), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [axis_one]
  change iteratedFDeriv ℝ (m + 1) η 0
    (Fin.snoc (α := fun _ => Vec 3) (fun _ => eVec 2) (eVec i)) j a = _
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  rfl

def curl {k m : ℕ} (hk : m + 1 ≤ k) (i a : Fin 3) : FieldJet k →ₗ[ℝ] ℝ :=
  sample hk i 2 a - sample hk 2 i a

private lemma curl_eval {k m : ℕ} (hk : m + 1 ≤ k) {η : YMField 3 3}
    (hη : ContDiff ℝ ∞ η) (i a : Fin 3) :
    curl hk i a (jet k η 0) =
      iteratedDeriv m (slope η i 2 a - slope η 2 i a) 0 := by
  rw [curl, LinearMap.sub_apply, sample_eval hk hη, sample_eval hk hη, iteratedDeriv_sub
    ((slope_smooth hη i 2 a).contDiffAt.of_le (by simp))
    ((slope_smooth hη 2 i a).contDiffAt.of_le (by simp))]

private lemma spatial_axis (m : ℕ) (t : ℝ) (i : Fin 3) : spatial m (axis t) i = 0 := by
  fin_cases i <;> simp [spatial, wave, profile, initial, axis, eVec]

private lemma spatial_x (m : ℕ) (t : ℝ) :
    ymCurvature su2 (spatial m) (axis t) 0 2 = t ^ m • eVec 1 := by
  have he : (fun y => spatial m y 0) = fun _ => 0 := rfl
  rw [ymCurvature, he, pderiv_const, spatial_axis, su2.bracket_zero_left, sub_zero, add_zero]
  apply along (contDiff_pi.mp (spatial_smooth m) 2)
  intro z
  simp [spatial, wave, profile, initial, axis, eVec, smul_smul]

private lemma spatial_y (m : ℕ) (t : ℝ) :
    ymCurvature su2 (spatial m) (axis t) 1 2 = eVec 0 := by
  have he : (fun y => spatial m y 1) = fun _ => 0 := rfl
  rw [ymCurvature, he, pderiv_const, spatial_axis, su2.bracket_zero_left, sub_zero, add_zero]
  apply along (contDiff_pi.mp (spatial_smooth m) 2)
  intro z
  simp [spatial, wave, profile, initial, axis, eVec]

private lemma curl_identity {m : ℕ} {φ : YMGauge 3 3} (hφ : ContDiff ℝ ∞ φ)
    (i a : Fin 3) (t : ℝ) :
    let η := ymCovDeriv su2 (spatial m) φ
    (slope η i 2 a - slope η 2 i a) t =
      su2.bracket (ymCurvature su2 (spatial m) (axis t) i 2) (φ (axis t)) a := by
  have h := ym_curv_bracket_identity su2 (A := spatial m) (φ := φ) (x := axis t)
    (Filter.Eventually.of_forall fun _ => (spatial_smooth m).contDiffAt)
    (Filter.Eventually.of_forall fun _ => hφ.contDiffAt) i 2
  rw [spatial_axis, spatial_axis, su2.bracket_zero_left, su2.bracket_zero_left,
    add_zero, sub_zero] at h
  exact congrFun h.symm a

private lemma power_deriv (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv m (fun t => t ^ m * g t) 0 = (m.factorial : ℝ) * g 0 := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ => t ^ m) := contDiff_id.pow m
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (by simp))
    (hg.contDiffAt.of_le (by simp)), Finset.sum_eq_single_of_mem m (by simp)]
  · rw [iteratedDeriv_fun_pow_zero]
    simp
  intro i _ hi
  rw [iteratedDeriv_fun_pow_zero]
  simp [hi]

private lemma curl_x {m k : ℕ} (hk : m + 1 ≤ k) {φ : YMGauge 3 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Fin 3) :
    curl hk 0 a (jet k (ymCovDeriv su2 (spatial m) φ) 0) =
      (m.factorial : ℝ) * su2.bracket (eVec 1) (φ 0) a := by
  let η := ymCovDeriv su2 (spatial m) φ
  let g : ℝ → ℝ := fun t => su2.bracket (eVec 1) (φ (axis t)) a
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_pi.mp (su2.bracket_contDiff contDiff_const hφ) a).comp axis.contDiff
  have he : slope η 0 2 a - slope η 2 0 a = fun t => t ^ m * g t := by
    funext t
    rw [curl_identity hφ, spatial_x, su2.bracket_smul_left]
    rfl
  rw [curl_eval hk (gauge_smooth m hφ), he, power_deriv m hg]
  simp [g]

private lemma curl_y {m k : ℕ} (hk : 0 + 1 ≤ k) {φ : YMGauge 3 3}
    (hφ : ContDiff ℝ ∞ φ) (a : Fin 3) :
    curl hk 1 a (jet k (ymCovDeriv su2 (spatial m) φ) 0) =
      su2.bracket (eVec 0) (φ 0) a := by
  rw [curl_eval hk (gauge_smooth m hφ), iteratedDeriv_zero]
  rw [curl_identity hφ, spatial_y, map_zero]

def recover {m k : ℕ} (hk : m + 1 ≤ k) : FieldJet k →ₗ[ℝ] Vec 3 :=
  LinearMap.pi ![-(m.factorial : ℝ)⁻¹ • curl hk 0 2,
    curl (show 0 + 1 ≤ k by omega) 1 2, -curl (show 0 + 1 ≤ k by omega) 1 1]

theorem sufficient {m k : ℕ} (hk : m + 1 ≤ k) : recovers m k (recover hk) := by
  intro φ hφ
  have hn : (m.factorial : ℝ) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [recover, curl_x hk hφ, curl_y (m := m) (k := k) (by omega) hφ] <;>
    simp [su2, su2Bracket, eVec, hn]

theorem sharp : SharpRecovery := by
  intro m
  refine ⟨wave_smooth m, wave_sourceFree m, gauss m, fun k => ?_,
    fun k hk => ⟨recover hk, sufficient hk⟩⟩
  exact ⟨fun ⟨_, h⟩ => necessary h, fun hk => ⟨_, sufficient hk⟩⟩

end Gromov.CurvedNonlinear.WaveRecovery
end
