module

public import Gromov.EqualMetrics.TameFlow
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Metric Set Topology MeasureTheory Gromov.Targets Gromov.Nash
open Gromov.EqualMetrics.TameCalc Gromov.EqualMetrics.TameFlow

namespace Gromov.EqualMetrics.CharFlow

abbrev DomI : Type := Icc (-2 : ℝ) 2
abbrev CSpace : Type := C(DomI, ℝ)

def clamp2 (u : ℝ) : DomI :=
  ⟨max (-2) (min 2 u), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma continuous_eval_c : Continuous (fun p : CSpace × DomI => p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨γ, u⟩ ε hε
  obtain ⟨δ, hδ, hγ⟩ := Metric.continuous_iff.mp γ.continuous u (ε / 2) (by linarith)
  refine ⟨min (ε / 2) δ, lt_min (by linarith) hδ, fun ⟨γ', u'⟩ h => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at h
  have h1 : dist (γ' u') (γ u') < ε / 2 := lt_of_le_of_lt (by rw [dist_eq_norm]; exact (γ' - γ).norm_coe_le_norm u') (lt_of_lt_of_le h.1 (min_le_left _ _))
  have h2 : dist (γ u') (γ u) < ε / 2 := hγ u' (lt_of_lt_of_le h.2 (min_le_right _ _))
  linarith [dist_triangle (γ' u') (γ u') (γ u)]

private lemma hasDerivAt_mk2_fn {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => mk2 (f r) (g r)) (mk2 f' g') t :=
  (hasFDerivAt_pi.mpr fun i => by
    fin_cases i
    · simpa [mk2] using hf.hasFDerivAt
    · simpa [mk2] using hg.hasFDerivAt).hasDerivAt.congr_deriv (by funext i; fin_cases i <;> simp [mk2])

lemma clamp2_of_mem {u : ℝ} (hu : u ∈ Icc (-2 : ℝ) 2) : (clamp2 u : ℝ) = u := by
  simp [clamp2, min_eq_right hu.2, max_eq_right hu.1]

lemma clamp2_of_le {u : ℝ} (hu : u ≤ -2) : (clamp2 u : ℝ) = -2 := by
  simp [clamp2, min_eq_right (hu.trans (by norm_num : (-2 : ℝ) ≤ 2)), max_eq_left hu]

lemma clamp2_of_ge {u : ℝ} (hu : 2 ≤ u) : (clamp2 u : ℝ) = 2 := by
  simp [clamp2, min_eq_left hu, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]

def compC (g : R 2 → ℝ) (hg : ContDiff ℝ ∞ g) (γ : CSpace) : CSpace :=
  ⟨fun u => g (mk2 u.1 (γ u)),
    hg.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtypeVal
      · exact γ.continuous)⟩

def mulCLM : CSpace →L[ℝ] CSpace →L[ℝ] CSpace :=
  LinearMap.mkContinuous₂
    { toFun := fun a =>
        { toFun := fun b => ⟨fun u => a u * b u, a.continuous.mul b.continuous⟩
          map_add' := fun b c => by ext u; simp [mul_add]
          map_smul' := fun r b => by ext u; simp [mul_left_comm] }
      map_add' := fun a b => by ext c u; simp [add_mul]
      map_smul' := fun r a => by ext c u; simp [mul_assoc] }
    1 (fun a b => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg b))).mpr fun u => ?_
      change ‖a u * b u‖ ≤ ‖a‖ * ‖b‖
      rw [norm_mul]
      exact mul_le_mul (a.norm_coe_le_norm u) (b.norm_coe_le_norm u) (norm_nonneg _) (norm_nonneg _))

lemma continuous_compC {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (compC g hg) := by
  rw [Metric.continuous_iff]
  intro γ ε hε
  let R₀ : ℝ := ‖γ‖ + 1
  let K : Set (R 2) := Icc (-2 : ℝ) 2 ×ˢ Icc (-R₀) R₀ |> fun S =>
    {x : R 2 | (x 0, x 1) ∈ S}
  have hK : IsCompact K := by
    have heq : K = Set.pi Set.univ fun i : Fin 2 => if i = 0 then Icc (-2 : ℝ) 2 else Icc (-R₀) R₀ := by
      ext x; simp only [K, mem_ofPred_eq, mem_prod, mem_univ_pi]
      constructor
      · intro h i; fin_cases i <;> simp [h.1, h.2]
      · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
    rw [heq]; exact isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg.continuous.continuousOn) (ε / 2) (by linarith)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ_pos, fun γ' hγ' => ?_⟩
  rw [dist_eq_norm] at hγ' ⊢
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith)).mpr fun u => ?_) (by linarith : ε / 2 < ε)
  have hu_mem : ∀ (η : CSpace), ‖η‖ ≤ R₀ → mk2 u.1 (η u) ∈ K := fun η hη =>
    ⟨u.2, abs_le.mp ((by simpa [Real.norm_eq_abs] using η.norm_coe_le_norm u : |η u| ≤ ‖η‖).trans hη)⟩
  have hγ'_bd : ‖γ'‖ ≤ R₀ := by
    have := norm_add_le (γ' - γ) γ; rw [sub_add_cancel] at this
    linarith [lt_of_lt_of_le hγ' (min_le_left 1 δ)]
  have hd_pt : dist (mk2 u.1 (γ' u)) (mk2 u.1 (γ u)) < δ := by
    rw [dist_eq_norm]
    have hle : ‖mk2 u.1 (γ' u) - mk2 u.1 (γ u)‖ ≤ ‖γ' - γ‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
        fin_cases i
        · simp [mk2]
        · simpa [mk2] using (γ' - γ).norm_coe_le_norm u
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hγ' (min_le_right 1 δ))
  have hlt := hδ (mk2 u.1 (γ' u)) (hu_mem γ' hγ'_bd) (mk2 u.1 (γ u))
    (hu_mem γ (by dsimp [R₀]; linarith)) hd_pt
  rw [dist_eq_norm] at hlt
  exact hlt.le

lemma hasFDerivAt_compC {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (γ : CSpace) :
    HasFDerivAt (compC g hg) (mulCLM (compC (partial2 g) (contDiff_partial2 hg) γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let R₀ : ℝ := ‖γ‖ + 1
  let K : Set (R 2) := Set.pi Set.univ fun i : Fin 2 => if i = 0 then Icc (-2 : ℝ) 2 else Icc (-R₀) R₀
  have hK : IsCompact K := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have hdg := contDiff_partial2 hg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hdg.continuous.continuousOn) ε hε
  filter_upwards [ball_mem_nhds (0 : CSpace) (lt_min zero_lt_one hδ_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_right _ _)
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr fun u => ?_
  change ‖g (mk2 u.1 (γ u + h u)) - g (mk2 u.1 (γ u)) - partial2 g (mk2 u.1 (γ u)) * h u‖ ≤ ε * ‖h‖
  let φ : ℝ → ℝ := fun τ => g (mk2 u.1 (γ u + τ * h u)) - τ * (partial2 g (mk2 u.1 (γ u)) * h u)
  have hφ_d (τ : ℝ) : HasDerivAt φ
      ((partial2 g (mk2 u.1 (γ u + τ * h u)) - partial2 g (mk2 u.1 (γ u))) * h u) τ := by
    have h1 : HasDerivAt (fun s : ℝ => g (mk2 u.1 s)) (partial2 g (mk2 u.1 (γ u + τ * h u))) (γ u + τ * h u) := by
      have hg_s : ContDiff ℝ ∞ (fun s : ℝ => g (mk2 u.1 s)) := hg.comp (contDiff_mk2_prod contDiff_const contDiff_id)
      rw [partial2_slice_eq hg u.1 (γ u + τ * h u)]
      exact (hg_s.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => γ u + s * h u) (h u) τ :=
      (((hasDerivAt_id τ).mul_const (h u)).const_add (γ u)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => s * (partial2 g (mk2 u.1 (γ u)) * h u)) (partial2 g (mk2 u.1 (γ u)) * h u) τ :=
      ((hasDerivAt_id τ).mul_const _).congr_deriv (by ring)
    exact ((h1.comp τ h2).sub h3).congr_deriv (by change partial2 g (mk2 u.1 (γ u + τ * h u)) * h u - partial2 g (mk2 u.1 (γ u)) * h u = _; ring)
  have hbd_τ (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖(partial2 g (mk2 u.1 (γ u + τ * h u)) - partial2 g (mk2 u.1 (γ u))) * h u‖ ≤ ε * ‖h‖ := by
    have hm1 : mk2 u.1 (γ u + τ * h u) ∈ K := fun i _ => by
      fin_cases i
      · simp [mk2]; exact u.2
      · change γ u + τ * h u ∈ Icc (-R₀) R₀
        refine abs_le.mp ?_
        have hγu : |γ u| ≤ ‖γ‖ := by simpa [Real.norm_eq_abs] using γ.norm_coe_le_norm u
        have hhu : |h u| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm u
        calc |γ u + τ * h u| ≤ |γ u| + |τ * h u| := abs_add_le _ _
          _ = |γ u| + τ * |h u| := by rw [abs_mul, abs_of_nonneg hτ.1]
          _ ≤ ‖γ‖ + 1 * ‖h‖ := add_le_add hγu (mul_le_mul hτ.2 hhu (abs_nonneg _) zero_le_one)
          _ ≤ R₀ := by dsimp [R₀]; linarith
    have hm2 : mk2 u.1 (γ u) ∈ K := fun i _ => by
      fin_cases i
      · simp [mk2]; exact u.2
      · change γ u ∈ Icc (-R₀) R₀
        exact abs_le.mp ((by simpa [Real.norm_eq_abs] using γ.norm_coe_le_norm u : |γ u| ≤ ‖γ‖).trans (by dsimp [R₀]; linarith))
    have hd_lt : dist (mk2 u.1 (γ u + τ * h u)) (mk2 u.1 (γ u)) < δ := by
      rw [dist_eq_norm]
      have hle : ‖mk2 u.1 (γ u + τ * h u) - mk2 u.1 (γ u)‖ ≤ ‖h‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => by
          fin_cases i
          · simp [mk2]
          · change ‖(γ u + τ * h u) - γ u‖ ≤ ‖h‖
            rw [add_sub_cancel_left, norm_mul, Real.norm_of_nonneg hτ.1]
            exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (h.norm_coe_le_norm u)
      exact lt_of_le_of_lt hle hhδ
    have hlt := hδ _ hm1 _ hm2 hd_lt
    rw [dist_eq_norm] at hlt
    rw [norm_mul]
    exact mul_le_mul hlt.le (h.norm_coe_le_norm u) (norm_nonneg _) hε.le
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1) (f := φ)
    (f' := fun τ => (partial2 g (mk2 u.1 (γ u + τ * h u)) - partial2 g (mk2 u.1 (γ u))) * h u)
    (C := ε * ‖h‖) (x := 0) (y := 1)
    (fun τ _ => (hφ_d τ).hasDerivWithinAt) (fun τ hτ => hbd_τ τ hτ)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ10 : φ 1 - φ 0 = g (mk2 u.1 (γ u + h u)) - g (mk2 u.1 (γ u)) - partial2 g (mk2 u.1 (γ u)) * h u := by
    simp [φ]; ring
  rw [hφ10] at hmv
  simpa using hmv

lemma contDiff_compC {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (compC g hg) := by
  have hnat (m : ℕ) : ∀ {h : R 2 → ℝ} (hh : ContDiff ℝ ∞ h), ContDiff ℝ m (compC h hh) := by
    induction m with
    | zero => intro h hh; exact contDiff_zero.mpr (continuous_compC hh)
    | succ m ih =>
      intro h hh
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun γ => (hasFDerivAt_compC hh γ).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (compC h hh) = fun γ => mulCLM (compC (partial2 h) (contDiff_partial2 hh) γ) from
        funext fun γ => (hasFDerivAt_compC hh γ).fderiv]
      exact (mulCLM.contDiff.of_le (by simp : (m : ℕ∞ω) ≤ ∞)).comp (ih (contDiff_partial2 hh))
  exact contDiff_infty.mpr fun m => hnat m hg

def intOp : CSpace →L[ℝ] CSpace :=
  LinearMap.mkContinuous
    { toFun := fun g =>
        ⟨fun u => ∫ τ in (0 : ℝ)..u.1, g (clamp2 τ), by
          have hg_c : Continuous (fun τ : ℝ => g (clamp2 τ)) :=
            g.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
          exact (intervalIntegral.continuous_primitive (fun a b => hg_c.intervalIntegrable a b) 0).comp
            continuous_subtypeVal⟩
      map_add' := fun g h => by
        ext u
        have hg_c : Continuous (fun τ : ℝ => g (clamp2 τ)) :=
          g.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
        have hh_c : Continuous (fun τ : ℝ => h (clamp2 τ)) :=
          h.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
        exact intervalIntegral.integral_add (hg_c.intervalIntegrable _ _) (hh_c.intervalIntegrable _ _)
      map_smul' := fun r g => by
        ext u
        exact intervalIntegral.integral_const_mul r _ }
    2 (fun g => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg g))).mpr fun u => ?_
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u.1)
        (f := fun τ => g (clamp2 τ)) (C := ‖g‖) (fun τ _ => g.norm_coe_le_norm (clamp2 τ))
      have hu : |u.1 - 0| ≤ 2 := by rw [sub_zero]; exact abs_le.mpr u.2
      exact hle.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg g) |>.trans_eq (mul_comm _ _)))

lemma intOp_apply (g : CSpace) (u : DomI) : intOp g u = ∫ τ in (0 : ℝ)..u.1, g (clamp2 τ) := rfl

lemma norm_intOp_le : ‖intOp‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g =>
    (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg g))).mpr fun u => by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u.1)
        (f := fun τ => g (clamp2 τ)) (C := ‖g‖) (fun τ _ => g.norm_coe_le_norm (clamp2 τ))
      have hu : |u.1 - 0| ≤ 2 := by rw [sub_zero]; exact abs_le.mpr u.2
      exact hle.trans ((mul_le_mul_of_nonneg_left hu (norm_nonneg g)).trans_eq (mul_comm _ _))

def constOp : ℝ →L[ℝ] CSpace :=
  LinearMap.mkContinuous
    { toFun := fun s => ContinuousMap.const DomI s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun s => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg s)).mpr fun _ => le_rfl)

def picard (f : R 2 → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) (γ : CSpace) : CSpace :=
  constOp s + intOp (compC f hf γ)

lemma contracting_picard {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4) (s : ℝ) :
    ContractingWith (1 / 2 : NNReal) (picard f hf s) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(constOp s + intOp (compC f hf γ₁)) - (constOp s + intOp (compC f hf γ₂))‖ ≤
    (1 / 2 : ℝ) * ‖γ₁ - γ₂‖
  rw [add_sub_add_left_eq_sub, ← map_sub]
  refine (intOp.le_opNorm _).trans ?_
  have hcomp : ‖compC f hf γ₁ - compC f hf γ₂‖ ≤ (1 / 4 : ℝ) * ‖γ₁ - γ₂‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun u => ?_
    change ‖f (mk2 u.1 (γ₁ u)) - f (mk2 u.1 (γ₂ u))‖ ≤ (1 / 4 : ℝ) * ‖γ₁ - γ₂‖
    have hfs : ContDiff ℝ ∞ (fun r : ℝ => f (mk2 u.1 r)) := hf.comp (contDiff_mk2_prod contDiff_const contDiff_id)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := fun r => f (mk2 u.1 r))
      (C := 1 / 4) (x := γ₂ u) (y := γ₁ u)
      (fun r _ => hfs.differentiable (by simp) r)
      (fun r _ => by rw [← partial2_slice_eq hf u.1 r, Real.norm_eq_abs]; exact hfd _)
      convex_univ trivial trivial
    exact hmv.trans (mul_le_mul_of_nonneg_left ((γ₁ - γ₂).norm_coe_le_norm u) (by norm_num))
  calc ‖intOp‖ * ‖compC f hf γ₁ - compC f hf γ₂‖
      ≤ 2 * ((1 / 4 : ℝ) * ‖γ₁ - γ₂‖) :=
        mul_le_mul norm_intOp_le hcomp (norm_nonneg _) (by norm_num)
    _ = (1 / 2 : ℝ) * ‖γ₁ - γ₂‖ := by ring

def flowMap (f : R 2 → ℝ) (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (s : ℝ) : CSpace :=
  (contracting_picard hf hfd s).fixedPoint (picard f hf s)

lemma flowMap_eq {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (s : ℝ) (u : DomI) :
    flowMap f hf hfd s u = s + ∫ τ in (0 : ℝ)..u.1, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) := by
  have h := congrArg (fun γ : CSpace => γ u) ((contracting_picard hf hfd s).fixedPoint_isFixedPt).symm
  change flowMap f hf hfd s u = s + ∫ τ in (0 : ℝ)..u.1, f (mk2 (clamp2 τ).1 (flowMap f hf hfd s (clamp2 τ))) at h
  rw [h]; congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  have ht : τ ∈ Icc (-2 : ℝ) 2 := by
    rcases le_or_gt 0 u.1 with h0 | h0
    · rw [uIcc_of_le h0] at hτ; exact ⟨by linarith [hτ.1], hτ.2.trans u.2.2⟩
    · rw [uIcc_of_ge h0.le] at hτ; exact ⟨u.2.1.trans hτ.1, by linarith [hτ.2]⟩
  rw [clamp2_of_mem ht]

lemma flowMap_unique {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (s : ℝ) (γ : CSpace) (hγ : picard f hf s γ = γ) :
    γ = flowMap f hf hfd s :=
  (contracting_picard hf hfd s).fixedPoint_unique hγ

def charPhi (f : R 2 → ℝ) (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (x : R 2) : ℝ :=
  flowMap f hf hfd (x 1) (clamp2 (x 0))

lemma charPhi_zero {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (s : ℝ) : charPhi f hf hfd (mk2 0 s) = s := by
  have h0 : (clamp2 0 : ℝ) = 0 := clamp2_of_mem ⟨by norm_num, by norm_num⟩
  simp [charPhi, mk2_zero, mk2_one, flowMap_eq hf hfd s (clamp2 0), h0]

lemma charPhi_integral_eq {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (u s : ℝ) :
    charPhi f hf hfd (mk2 u s) = s + ∫ τ in (0 : ℝ)..u, f (mk2 τ (charPhi f hf hfd (mk2 τ s))) := by
  dsimp only [charPhi]; rw [mk2_zero, mk2_one, flowMap_eq hf hfd s (clamp2 u)]
  congr 1
  have hcongr : ∀ τ : ℝ, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) =
      f (mk2 τ (charPhi f hf hfd (mk2 τ s))) := fun τ => by simp [charPhi, mk2_zero, mk2_one]
  have hcongr_r : ∫ τ in (0 : ℝ)..u, f (mk2 τ (charPhi f hf hfd (mk2 τ s))) =
      ∫ τ in (0 : ℝ)..u, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) :=
    intervalIntegral.integral_congr fun τ _ => (hcongr τ).symm
  have hcont : Continuous (fun τ : ℝ => f (mk2 τ (flowMap f hf hfd s (clamp2 τ)))) :=
    hf.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact (flowMap f hf hfd s).continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
  have hcongr_l : ∫ τ in (0 : ℝ)..u, f (mk2 τ (charPhi f hf hfd (mk2 τ s))) =
      ∫ τ in (0 : ℝ)..u, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) := hcongr_r
  change ∫ τ in (0 : ℝ)..(clamp2 u).1, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) = ∫ τ in (0 : ℝ)..u, f (mk2 τ (charPhi f hf hfd (mk2 τ s)))
  rw [hcongr_l]
  by_cases hlo : u < -2
  · rw [clamp2_of_le hlo.le]
    symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := -2)
      (hcont.intervalIntegrable 0 (-2)) (hcont.intervalIntegrable (-2) u)]
    have h0 : ∫ τ in (-2 : ℝ)..u, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) = 0 := by
      refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_ge hlo.le] at hτ
      exact hsupp _ (by rw [mk2_zero, abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2])
    rw [h0, add_zero]
  · by_cases hhi : 2 < u
    · rw [clamp2_of_ge hhi.le]
      symm
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2)
        (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 u)]
      have h0 : ∫ τ in (2 : ℝ)..u, f (mk2 τ (flowMap f hf hfd s (clamp2 τ))) = 0 := by
        refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le hhi.le] at hτ
        exact hsupp _ (by rw [mk2_zero, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1])
      rw [h0, add_zero]
    · push Not at hlo hhi
      rw [clamp2_of_mem ⟨hlo, hhi⟩]

lemma hasDerivAt_charPhi_u {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (u s : ℝ) :
    HasDerivAt (fun τ => charPhi f hf hfd (mk2 τ s)) (f (mk2 u (charPhi f hf hfd (mk2 u s)))) u := by
  have heq : (fun τ => charPhi f hf hfd (mk2 τ s)) =
      fun τ => s + ∫ t in (0 : ℝ)..τ, f (mk2 t (charPhi f hf hfd (mk2 t s))) :=
    funext fun τ => charPhi_integral_eq hf hfd hsupp τ s
  rw [heq]
  have hcont : Continuous (fun t : ℝ => f (mk2 t (charPhi f hf hfd (mk2 t s)))) :=
    hf.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact (flowMap f hf hfd s).continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add s

lemma charPhi_sub_le {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    |charPhi f hf hfd x - x 1| ≤ 1 / 64 := by
  rw [← mk2_eta x, charPhi_integral_eq hf hfd hsupp (x 0) (x 1), mk2_one, add_sub_cancel_left]
  let c := clamp2 (x 0)
  have heq_i : ∫ τ in (0 : ℝ)..x 0, f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1)))) =
      ∫ τ in (0 : ℝ)..c.1, f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1)))) := by
    have h1 := flowMap_eq hf hfd (x 1) c
    have h2 := charPhi_integral_eq hf hfd hsupp (x 0) (x 1)
    have hc_eq : ∫ τ in (0 : ℝ)..c.1, f (mk2 τ (flowMap f hf hfd (x 1) (clamp2 τ))) =
        ∫ τ in (0 : ℝ)..c.1, f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1)))) :=
      intervalIntegral.integral_congr fun τ _ => by simp [charPhi, mk2_zero, mk2_one]
    rw [hc_eq] at h1
    change charPhi f hf hfd (mk2 (x 0) (x 1)) = _ at h1
    linarith
  rw [heq_i]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := c.1)
    (f := fun τ => f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1))))) (C := 1 / 128) (fun τ _ => by rw [Real.norm_eq_abs]; exact hf0 _)
  rw [Real.norm_eq_abs, sub_zero] at hle
  have hc : |c.1| ≤ 2 := abs_le.mpr c.2
  linarith

lemma contDiff_flowMap {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4) :
    ContDiff ℝ ∞ (flowMap f hf hfd) := by
  let F : ℝ × CSpace → CSpace := fun p => p.2 - constOp p.1 - intOp (compC f hf p.2)
  have hF_cd : ContDiff ℝ ∞ F :=
    contDiff_snd.sub (constOp.contDiff.comp contDiff_fst)
      |>.sub (intOp.contDiff.comp ((contDiff_compC hf).comp contDiff_snd))
  rw [contDiff_iff_contDiffAt]
  intro s₀
  let γ₀ : CSpace := flowMap f hf hfd s₀
  have hF0 : F (s₀, γ₀) = 0 := by
    dsimp only [F]; rw [sub_sub, sub_eq_zero]
    exact (contracting_picard hf hfd s₀).fixedPoint_isFixedPt.symm
  let K : CSpace →L[ℝ] CSpace := intOp.comp (mulCLM (compC (partial2 f) (contDiff_partial2 hf) γ₀))
  have hK_lt : ‖K‖ < 1 := by
    have h1 : ‖K‖ ≤ ‖intOp‖ * ‖mulCLM (compC (partial2 f) (contDiff_partial2 hf) γ₀)‖ :=
      intOp.opNorm_comp_le _
    have h2 : ‖mulCLM (compC (partial2 f) (contDiff_partial2 hf) γ₀)‖ ≤ 1 / 4 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h =>
        (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg h))).mpr fun u => by
          change ‖partial2 f (mk2 u.1 (γ₀ u)) * h u‖ ≤ (1 / 4 : ℝ) * ‖h‖
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hfd _) (h.norm_coe_le_norm u) (norm_nonneg _) (by norm_num)
    calc ‖K‖ ≤ ‖intOp‖ * ‖mulCLM (compC (partial2 f) (contDiff_partial2 hf) γ₀)‖ := h1
      _ ≤ 2 * (1 / 4 : ℝ) := mul_le_mul norm_intOp_le h2 (norm_nonneg (mulCLM (compC (partial2 f) (contDiff_partial2 hf) γ₀))) (by norm_num : (0 : ℝ) ≤ 2)
      _ < 1 := by norm_num
  have hunit : IsUnit (ContinuousLinearMap.id ℝ CSpace - K) :=
    isUnit_one_sub_of_norm_lt_one (R := CSpace →L[ℝ] CSpace) hK_lt
  let e : CSpace ≃L[ℝ] CSpace := ContinuousLinearEquiv.unitsEquivAut ℝ hunit.unit
  have he_eq : (e : CSpace →L[ℝ] CSpace) = ContinuousLinearMap.id ℝ CSpace - K := rfl
  have hD_F : HasFDerivAt F
      (ContinuousLinearMap.coprod (-constOp) (ContinuousLinearMap.id ℝ CSpace - K)) (s₀, γ₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × CSpace => p.2 - constOp p.1)
        (ContinuousLinearMap.snd ℝ ℝ CSpace - constOp.comp (ContinuousLinearMap.fst ℝ ℝ CSpace)) (s₀, γ₀) :=
      (hasFDerivAt_snd).sub (constOp.hasFDerivAt.comp (s₀, γ₀) hasFDerivAt_fst)
    have h2 : HasFDerivAt (fun p : ℝ × CSpace => intOp (compC f hf p.2))
        (K.comp (ContinuousLinearMap.snd ℝ ℝ CSpace)) (s₀, γ₀) :=
      intOp.hasFDerivAt.comp (s₀, γ₀) ((hasFDerivAt_compC hf γ₀).comp (s₀, γ₀) hasFDerivAt_snd)
    refine (h1.sub h2).congr_fderiv ?_
    ext ⟨ds, dh⟩; simp [ContinuousLinearMap.coprod_apply, sub_eq_add_neg]; abel
  let G : ℝ × CSpace → ℝ × CSpace := fun p => (p.1, F p)
  have hG_cd : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF_cd
  let DG_to : ℝ × CSpace →L[ℝ] ℝ × CSpace :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ CSpace)
      ((-constOp).coprod e.toContinuousLinearMap)
  let DG_inv : ℝ × CSpace →L[ℝ] ℝ × CSpace :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ CSpace)
      (e.symm.toContinuousLinearMap.comp
        ((constOp.comp (ContinuousLinearMap.fst ℝ ℝ CSpace)) + ContinuousLinearMap.snd ℝ ℝ CSpace))
  let DG : (ℝ × CSpace) ≃L[ℝ] (ℝ × CSpace) :=
    ContinuousLinearEquiv.equivOfInverse DG_to DG_inv
      (fun ⟨ds, dh⟩ => by
        refine Prod.ext rfl ?_
        simp [DG_to, DG_inv, ContinuousLinearMap.coprod_apply, add_comm, add_left_comm])
      (fun ⟨ds, dh⟩ => by
        refine Prod.ext rfl ?_
        simp [DG_to, DG_inv, ContinuousLinearMap.coprod_apply])
  have hD_G : HasFDerivAt G (DG : ℝ × CSpace →L[ℝ] ℝ × CSpace) (s₀, γ₀) :=
    hasFDerivAt_fst.prodMk hD_F
  have hG0 : G (s₀, γ₀) = (s₀, 0) := Prod.ext rfl hF0
  have hcd_inv : ContDiffAt ℝ ∞ (hG_cd.contDiffAt.localInverse hD_G (by simp)) (s₀, 0) := by
    rw [← hG0]; exact hG_cd.contDiffAt.to_localInverse hD_G (by simp)
  let g_loc : ℝ → CSpace := fun s => (hG_cd.contDiffAt.localInverse hD_G (by simp) (s, 0)).2
  have hcd_loc : ContDiffAt ℝ ∞ g_loc s₀ :=
    contDiffAt_snd.comp s₀ (hcd_inv.comp s₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hev_ri : ∀ᶠ q : ℝ × CSpace in 𝓝 (G (s₀, γ₀)), G (hG_cd.contDiffAt.localInverse hD_G (by simp) q) = q :=
    (hG_cd.contDiffAt.hasStrictFDerivAt hD_G (by simp)).eventually_right_inverse
  rw [hG0] at hev_ri
  have hev_s : ∀ᶠ s : ℝ in 𝓝 s₀, G (hG_cd.contDiffAt.localInverse hD_G (by simp) (s, 0)) = (s, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hev_ri
  have hev : flowMap f hf hfd =ᶠ[𝓝 s₀] g_loc := by
    filter_upwards [hev_s] with s hs
    have h1 : (hG_cd.contDiffAt.localInverse hD_G (by simp) (s, 0)).1 = s := congrArg Prod.fst hs
    have h2 : F (s, g_loc s) = 0 := by
      have h2' : F (hG_cd.contDiffAt.localInverse hD_G (by simp) (s, 0)) = 0 := congrArg Prod.snd hs
      rwa [show hG_cd.contDiffAt.localInverse hD_G (by simp) (s, 0) = (s, g_loc s) from Prod.ext h1 rfl] at h2'
    have hfp : picard f hf s (g_loc s) = g_loc s := by
      dsimp only [F, picard] at h2 ⊢
      rw [sub_sub, sub_eq_zero] at h2
      exact h2.symm
    exact (flowMap_unique hf hfd s (g_loc s) hfp).symm
  exact hcd_loc.congr_of_eventuallyEq hev

private lemma partial2_eq_zero_of_supp {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) {x : R 2} (hx : 7 / 4 ≤ |x 0|) :
    partial2 f x = 0 := by
  rw [← mk2_eta x, partial2_slice_eq hf (x 0) (x 1)]
  have heq : (fun r : ℝ => f (mk2 (x 0) r)) = fun _ => 0 :=
    funext fun r => hsupp _ (by simpa [mk2_zero] using hx)
  rw [heq, deriv_const]

lemma hasDerivAt_charPhi_s {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (u s : ℝ) :
    HasDerivAt (fun r => charPhi f hf hfd (mk2 u r))
      ((fderiv ℝ (flowMap f hf hfd) s 1) (clamp2 u)) s := by
  let ev : CSpace →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (clamp2 u)
  have h1 : HasDerivAt (flowMap f hf hfd) (fderiv ℝ (flowMap f hf hfd) s 1) s :=
    ((contDiff_flowMap hf hfd).differentiable (by simp) s).hasFDerivAt.hasDerivAt
  have h2 := ev.hasFDerivAt.comp_hasDerivAt s h1
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [charPhi, mk2_zero, mk2_one, ev])

lemma charPhi_deriv_s_eq_exp {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (u s : ℝ) :
    (fderiv ℝ (flowMap f hf hfd) s 1) (clamp2 u) =
      Real.exp (∫ τ in (0 : ℝ)..u, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) := by
  let wC : CSpace := fderiv ℝ (flowMap f hf hfd) s 1
  let w : ℝ → ℝ := fun τ => wC (clamp2 τ)
  let a : ℝ → ℝ := fun τ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))
  have hw_cont : Continuous w :=
    wC.continuous.comp (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
  have ha_cont : Continuous a :=
    (contDiff_partial2 hf).continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact (flowMap f hf hfd s).continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
  have hD_rhs : HasDerivAt (fun r => picard f hf r (flowMap f hf hfd r))
      (constOp 1 + intOp (mulCLM (compC (partial2 f) (contDiff_partial2 hf) (flowMap f hf hfd s)) wC)) s := by
    have h1 : HasDerivAt constOp (constOp 1) s := constOp.hasFDerivAt.hasDerivAt
    have h2 : HasDerivAt (flowMap f hf hfd) wC s :=
      ((contDiff_flowMap hf hfd).differentiable (by simp) s).hasFDerivAt.hasDerivAt
    have h3 : HasDerivAt (fun r => compC f hf (flowMap f hf hfd r))
        (mulCLM (compC (partial2 f) (contDiff_partial2 hf) (flowMap f hf hfd s)) wC) s :=
      (hasFDerivAt_compC hf (flowMap f hf hfd s)).comp_hasDerivAt s h2
    exact h1.add (intOp.hasFDerivAt.comp_hasDerivAt s h3)
  have hD_lhs : HasDerivAt (fun r => picard f hf r (flowMap f hf hfd r)) wC s :=
    (((contDiff_flowMap hf hfd).differentiable (by simp) s).hasFDerivAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun r => (contracting_picard hf hfd r).fixedPoint_isFixedPt)
  have hw_eq_c (τ : ℝ) : w τ = 1 + ∫ t in (0 : ℝ)..(clamp2 τ).1, a t * w t := by
    have heq := hD_lhs.unique hD_rhs
    have hpt := congrArg (fun γ : CSpace => γ (clamp2 τ)) heq
    change wC (clamp2 τ) = 1 + ∫ t in (0 : ℝ)..(clamp2 τ).1,
      (partial2 f (mk2 (clamp2 t).1 (flowMap f hf hfd s (clamp2 t)))) * wC (clamp2 t) at hpt
    have ha_supp : ∀ t : ℝ, 7 / 4 ≤ |t| → a t = 0 := fun t ht =>
      partial2_eq_zero_of_supp hf hsupp (by simpa [mk2_zero] using ht)
    have hcongr : ∫ t in (0 : ℝ)..(clamp2 τ).1,
        partial2 f (mk2 (clamp2 t).1 (flowMap f hf hfd s (clamp2 t))) * wC (clamp2 t) =
        ∫ t in (0 : ℝ)..(clamp2 τ).1, a t * w t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_mem : t ∈ Icc (-2 : ℝ) 2 := by
        rcases le_or_gt 0 (clamp2 τ).1 with h0 | h0
        · rw [uIcc_of_le h0] at ht; exact ⟨by linarith [ht.1], ht.2.trans (clamp2 τ).2.2⟩
        · rw [uIcc_of_ge h0.le] at ht; exact ⟨(clamp2 τ).2.1.trans ht.1, by linarith [ht.2]⟩
      simp [a, w, charPhi, mk2_zero, mk2_one, clamp2_of_mem ht_mem]
    rwa [hcongr] at hpt
  have hw_eq (τ : ℝ) : w τ = 1 + ∫ t in (0 : ℝ)..τ, a t * w t := by
    rw [hw_eq_c τ]; congr 1
    have hprod_c : Continuous (fun t => a t * w t) := ha_cont.mul hw_cont
    by_cases hlo : τ < -2
    · rw [clamp2_of_le hlo.le]; symm
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := -2)
        (hprod_c.intervalIntegrable 0 (-2)) (hprod_c.intervalIntegrable (-2) τ)]
      have h0 : ∫ t in (-2 : ℝ)..τ, a t * w t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_ge hlo.le] at ht
        have := partial2_eq_zero_of_supp hf hsupp (x := mk2 t (charPhi f hf hfd (mk2 t s)))
          (by rw [mk2_zero, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        simp [a, this]
      rw [h0, add_zero]
    · by_cases hhi : 2 < τ
      · rw [clamp2_of_ge hhi.le]; symm
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2)
          (hprod_c.intervalIntegrable 0 2) (hprod_c.intervalIntegrable 2 τ)]
        have h0 : ∫ t in (2 : ℝ)..τ, a t * w t = 0 := by
          refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
          rw [uIcc_of_le hhi.le] at ht
          have := partial2_eq_zero_of_supp hf hsupp (x := mk2 t (charPhi f hf hfd (mk2 t s)))
            (by rw [mk2_zero, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
          simp [a, this]
        rw [h0, add_zero]
      · push Not at hlo hhi; rw [clamp2_of_mem ⟨hlo, hhi⟩]
  let H : ℝ → ℝ := fun τ => ∫ t in (0 : ℝ)..τ, a t
  let q : ℝ → ℝ := fun τ => w τ * Real.exp (-H τ)
  have hq_d (τ : ℝ) : HasDerivAt q 0 τ := by
    have hw_d : HasDerivAt w (a τ * w τ) τ := by
      have hfun : w = fun r => 1 + ∫ t in (0 : ℝ)..r, a t * w t := funext hw_eq
      rw [hfun]
      exact ((intervalIntegral.integral_hasDerivAt_right (f := fun t => a t * w t) ((ha_cont.mul hw_cont).intervalIntegrable 0 τ)
        ((ha_cont.mul hw_cont).stronglyMeasurableAtFilter _ _) (ha_cont.mul hw_cont).continuousAt).const_add 1).congr_deriv (by ring)
    have hH_d : HasDerivAt H (a τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 τ)
        (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt
    exact (hw_d.mul ((Real.hasDerivAt_exp _).comp τ hH_d.neg)).congr_deriv (by change a τ * w τ * Real.exp (-H τ) + w τ * (Real.exp (-H τ) * -a τ) = 0; ring)
  have hq_const : q u = q 0 := is_const_of_deriv_eq_zero (fun τ => (hq_d τ).differentiableAt) (fun τ => (hq_d τ).deriv) u 0
  have hq0 : q 0 = 1 := by simp [q, H, hw_eq 0]
  rw [hq0] at hq_const
  calc w u = (w u * Real.exp (-H u)) * Real.exp (H u) := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = q u * Real.exp (H u) := rfl
    _ = 1 * Real.exp (H u) := by rw [hq_const]
    _ = Real.exp (H u) := one_mul _

lemma partial2_charPhi_bounds {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (u s : ℝ) :
    Real.exp (-(1 / 2 : ℝ)) ≤ (fderiv ℝ (flowMap f hf hfd) s 1) (clamp2 u) ∧
      (fderiv ℝ (flowMap f hf hfd) s 1) (clamp2 u) ≤ Real.exp (1 / 2 : ℝ) := by
  rw [charPhi_deriv_s_eq_exp hf hfd hsupp u s]
  let a : ℝ → ℝ := fun τ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))
  have ha_cont : Continuous a :=
    (contDiff_partial2 hf).continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_id
      · exact (flowMap f hf hfd s).continuous.comp
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _))
  have hint_eq : ∫ τ in (0 : ℝ)..u, a τ = ∫ τ in (0 : ℝ)..(clamp2 u).1, a τ := by
    by_cases hlo : u < -2
    · rw [clamp2_of_le hlo.le, ← intervalIntegral.integral_add_adjacent_intervals (b := -2)
        (ha_cont.intervalIntegrable 0 (-2)) (ha_cont.intervalIntegrable (-2) u)]
      have h0 : ∫ τ in (-2 : ℝ)..u, a τ = 0 := by
        refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_ge hlo.le] at hτ
        exact partial2_eq_zero_of_supp hf hsupp (by rw [mk2_zero, abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2])
      rw [h0, add_zero]
    · by_cases hhi : 2 < u
      · rw [clamp2_of_ge hhi.le, ← intervalIntegral.integral_add_adjacent_intervals (b := 2)
          (ha_cont.intervalIntegrable 0 2) (ha_cont.intervalIntegrable 2 u)]
        have h0 : ∫ τ in (2 : ℝ)..u, a τ = 0 := by
          refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
          rw [uIcc_of_le hhi.le] at hτ
          exact partial2_eq_zero_of_supp hf hsupp (by rw [mk2_zero, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1])
        rw [h0, add_zero]
      · push Not at hlo hhi; rw [clamp2_of_mem ⟨hlo, hhi⟩]
  have habs : |∫ τ in (0 : ℝ)..u, a τ| ≤ 1 / 2 := by
    rw [hint_eq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (clamp2 u).1)
      (f := a) (C := 1 / 4) (fun τ _ => by rw [Real.norm_eq_abs]; exact hfd _)
    rw [Real.norm_eq_abs, sub_zero] at hle
    have hc : |(clamp2 u).1| ≤ 2 := abs_le.mpr (clamp2 u).2
    linarith
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩

lemma hasFDerivAt_charPhi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    HasFDerivAt (charPhi f hf hfd)
      (f (mk2 (x 0) (charPhi f hf hfd x)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        ((fderiv ℝ (flowMap f hf hfd) (x 1) 1) (clamp2 (x 0))) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) x := by
  let a : ℝ := f (mk2 (x 0) (charPhi f hf hfd x))
  let b : ℝ := (fderiv ℝ (flowMap f hf hfd) (x 1) 1) (clamp2 (x 0))
  have hΦ_cont : Continuous (charPhi f hf hfd) :=
    continuous_eval_c.comp
      (((contDiff_flowMap hf hfd).continuous.comp (continuous_apply 1)).prodMk
        (Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_apply 0))) _))
  have hF_cont : Continuous (fun p : R 2 => f (mk2 (p 0) (charPhi f hf hfd p))) :=
    hf.continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_apply 0; exact hΦ_cont)
  have hds := hasDerivAt_charPhi_s hf hfd (x 0) (x 1)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hF_uc⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (ε / 2) (by linarith)
  obtain ⟨δ₂, hδ₂, hs_ev⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO_nhds_zero.mp hds).bound (show 0 < ε / 2 by linarith))
  refine Filter.eventually_of_mem (ball_mem_nhds (0 : R 2) (lt_min hδ₁ hδ₂)) fun h hh => ?_
  rw [mem_ball_zero_iff] at hh
  have hh₁ : ‖h‖ < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₂ : ‖h‖ < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
  have hsplit : charPhi f hf hfd (x + h) - charPhi f hf hfd x - (a * h 0 + b * h 1) =
      (charPhi f hf hfd (mk2 (x 0 + h 0) (x 1 + h 1)) - charPhi f hf hfd (mk2 (x 0) (x 1 + h 1)) - a * h 0) +
      (charPhi f hf hfd (mk2 (x 0) (x 1 + h 1)) - charPhi f hf hfd (mk2 (x 0) (x 1)) - b * h 1) := by
    have h1 : mk2 (x 0 + h 0) (x 1 + h 1) = x + h := by funext i; fin_cases i <;> simp [mk2]
    have h2 : mk2 (x 0) (x 1) = x := mk2_eta x
    rw [h1, h2]; ring
  have hgoal_eq : ((a • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      b • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) : R 2 →L[ℝ] ℝ)) h = a * h 0 + b * h 1 := by
    simp [ContinuousLinearMap.proj_apply]
  rw [hgoal_eq, hsplit]
  have hbr1 : ‖charPhi f hf hfd (mk2 (x 0 + h 0) (x 1 + h 1)) - charPhi f hf hfd (mk2 (x 0) (x 1 + h 1)) - a * h 0‖ ≤
      (ε / 2) * ‖h‖ := by
    have hcont_t : Continuous (fun τ : ℝ => f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1 + h 1))))) :=
      hf.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact hΦ_cont.comp (continuous_pi fun j => by fin_cases j; exact continuous_id; exact continuous_const))
    have hi1 := charPhi_integral_eq hf hfd hsupp (x 0 + h 0) (x 1 + h 1)
    have hi2 := charPhi_integral_eq hf hfd hsupp (x 0) (x 1 + h 1)
    have hdiff : charPhi f hf hfd (mk2 (x 0 + h 0) (x 1 + h 1)) - charPhi f hf hfd (mk2 (x 0) (x 1 + h 1)) - a * h 0 =
        ∫ τ in (x 0)..(x 0 + h 0), (f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1 + h 1)))) - a) := by
      rw [hi1, hi2, intervalIntegral.integral_sub (hcont_t.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hcont_t.intervalIntegrable 0 (x 0)) (hcont_t.intervalIntegrable (x 0) (x 0 + h 0))]
      ring
    rw [hdiff]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x 0) (b := x 0 + h 0)
      (f := fun τ => f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1 + h 1)))) - a) (C := ε / 2) fun τ hτ => by
      have hdist : dist (mk2 τ (x 1 + h 1)) x < δ₁ := by
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun i => ?_) hh₁
        fin_cases i
        · change |τ - x 0| ≤ ‖h‖
          have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
          rcases le_or_gt 0 (h 0) with hp | hn
          · rw [uIoc_of_le (by linarith)] at hτ
            rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2, abs_of_nonneg hp]
          · rw [uIoc_of_ge (by linarith)] at hτ
            rw [abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.1, abs_of_neg hn]
        · simpa [mk2] using norm_le_pi_norm h 1
      have hlt := hF_uc hdist
      rw [dist_eq_norm] at hlt
      simpa [a, mk2_zero, mk2_one] using hlt.le
    rw [add_sub_cancel_left] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0) (by linarith))
  have hbr2 : ‖charPhi f hf hfd (mk2 (x 0) (x 1 + h 1)) - charPhi f hf hfd (mk2 (x 0) (x 1)) - b * h 1‖ ≤
      (ε / 2) * ‖h‖ := by
    have hh1_lt : dist (h 1) 0 < δ₂ := by
      rw [dist_zero_right]; exact lt_of_le_of_lt (norm_le_pi_norm h 1) hh₂
    have := hs_ev hh1_lt
    simp only [smul_eq_mul, mul_comm (h 1) b] at this
    exact this.trans (mul_le_mul_of_nonneg_left (show ‖h 1‖ ≤ ‖h‖ from norm_le_pi_norm h 1) (by linarith))
  exact (norm_add_le _ _).trans (by linarith)

private lemma contDiff_integral_Ioc_fin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∀ {g : ℝ × E → ℝ}, ContDiff ℝ n g →
      ContDiff ℝ n (fun x : E => ∫ σ in Ioc (0 : ℝ) 1, g (σ, x)) := by
  induction n with
  | zero =>
    intro g hg
    refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x₀ => ?_)
    let K : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall x₀ 1
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
    exact (continuousOn_of_dominated (bound := fun _ => M)
      (fun x _ => (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun x hx => ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ =>
        hM (σ, x) ⟨Ioc_subset_Icc_self hσ, hx⟩)
      (integrableOn_const (by simp [Real.volume_Ioc]))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun σ _ =>
        (hg.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)).continuousAt
      (closedBall_mem_nhds x₀ zero_lt_one)
  | succ n ih =>
    intro g hg
    let dg : ℝ × E → (E →L[ℝ] ℝ) := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hdg_cd : ContDiff ℝ n dg :=
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.comp
        (hg.fderiv_right (by exact_mod_cast le_rfl))
    have hhd (x₀ : E) : HasFDerivAt (fun x : E => ∫ σ in Ioc (0 : ℝ) 1, g (σ, x))
        (∫ σ in Ioc (0 : ℝ) 1, dg (σ, x₀)) x₀ := by
      let K : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall x₀ 1
      have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hdg_cd.continuous.continuousOn
      exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x σ => g (σ, x))
        (F' := fun x σ => dg (σ, x)) (s := ball x₀ 1)
        (ball_mem_nhds x₀ zero_lt_one)
        (Eventually.of_forall fun x => (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (by
          obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E))).exists_bound_of_continuousOn hg.continuous.continuousOn
          exact (integrableOn_const (by simp [Real.volume_Ioc]) : IntegrableOn (fun _ : ℝ => M0) (Ioc 0 1)).mono'
            (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ => hM0 (σ, x₀) ⟨Ioc_subset_Icc_self hσ, rfl⟩))
        (hdg_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ x hx =>
          hM (σ, x) ⟨Ioc_subset_Icc_self hσ, ball_subset_closedBall hx⟩)
        (integrableOn_const (by simp [Real.volume_Ioc]))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ _ x _ =>
          (hg.differentiable (by exact_mod_cast Nat.succ_ne_zero n) (σ, x)).hasFDerivAt.comp x
            ((hasFDerivAt_const σ x).prodMk (hasFDerivAt_id x))))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hhd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x : E => ∫ σ in Ioc (0 : ℝ) 1, g (σ, x)) =
        fun x => ∫ σ in Ioc (0 : ℝ) 1, dg (σ, x) from funext fun x => (hhd x).fderiv]
    let b := Module.finBasis ℝ E
    have hsum (x : E) : (∫ σ in Ioc (0 : ℝ) 1, dg (σ, x)) =
        ∑ i, (∫ σ in Ioc (0 : ℝ) 1, dg (σ, x) (b i)) • (b.coord i).toContinuousLinearMap := by
      have hint_dg : IntegrableOn (fun σ => dg (σ, x)) (Ioc (0 : ℝ) 1) := by
        obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({x} : Set E))).exists_bound_of_continuousOn hdg_cd.continuous.continuousOn
        exact (integrableOn_const (by simp [Real.volume_Ioc]) : IntegrableOn (fun _ : ℝ => M) (Ioc 0 1)).mono'
          (hdg_cd.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ => hM (σ, x) ⟨Ioc_subset_Icc_self hσ, rfl⟩)
      ext v
      have hLHS : (∫ σ in Ioc (0 : ℝ) 1, dg (σ, x)) v = ∫ σ in Ioc (0 : ℝ) 1, dg (σ, x) v :=
        (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_dg |>.symm
      rw [hLHS]; change _ = ∑ i, ((∫ σ in Ioc (0 : ℝ) 1, dg (σ, x) (b i)) • (b.coord i).toContinuousLinearMap) v
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']
      have hv := (b.sum_repr v).symm
      conv_lhs => rw [hv]
      simp_rw [map_sum, map_smul, smul_eq_mul]
      rw [integral_finset_sum Finset.univ fun i _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp hint_dg).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, mul_comm]
    simp_rw [hsum]
    refine ContDiff.sum fun i _ => (ih ?_).smul (contDiff_const (c := (b.coord i).toContinuousLinearMap))
    exact ((ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.of_le (by simp)).comp hdg_cd

lemma contDiff_charPhi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) :
    ContDiff ℝ ∞ (charPhi f hf hfd) := by
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hnat (n : ℕ) : ContDiff ℝ n (charPhi f hf hfd) := by
    induction n with
    | zero =>
      exact contDiff_zero.mpr (continuous_eval_c.comp
        (((contDiff_flowMap hf hfd).continuous.comp (continuous_apply 1)).prodMk
          (Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_apply 0))) _)))
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hasFDerivAt_charPhi hf hfd hsupp x).differentiableAt, by simp, ?_⟩
      rw [show fderiv ℝ (charPhi f hf hfd) = fun x =>
          f (mk2 (x 0) (charPhi f hf hfd x)) • p0 +
          Real.exp (∫ τ in (0 : ℝ)..x 0, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1))))) • p1
        from funext fun x => by
          rw [(hasFDerivAt_charPhi hf hfd hsupp x).fderiv, charPhi_deriv_s_eq_exp hf hfd hsupp (x 0) (x 1)]; rfl]
      have h1 : ContDiff ℝ n (fun x : R 2 => f (mk2 (x 0) (charPhi f hf hfd x))) :=
        (hf.of_le (by simp)).comp (contDiff_pi.mpr fun i => by fin_cases i; · exact p0.contDiff.of_le (by simp); · exact ih)
      have hH_eq : (fun x : R 2 => ∫ τ in (0 : ℝ)..x 0, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1))))) =
          fun x : R 2 => x 0 * ∫ σ in Ioc (0 : ℝ) 1, partial2 f (mk2 (σ * x 0) (charPhi f hf hfd (mk2 (σ * x 0) (x 1)))) := by
        funext x
        rw [← intervalIntegral.integral_of_le zero_le_one]
        by_cases hx : x 0 = 0
        · simp [hx]
        · have hc := intervalIntegral.integral_comp_mul_right
            (fun τ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1))))) hx (a := (0 : ℝ)) (b := 1)
          simp only [zero_mul, one_mul, smul_eq_mul] at hc
          rw [hc, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      have h2 : ContDiff ℝ n (fun x : R 2 => Real.exp (∫ τ in (0 : ℝ)..x 0, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1)))))) := by
        rw [hH_eq]
        refine (Real.contDiff_exp.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp ((p0.contDiff.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).mul ?_)
        refine contDiff_integral_Ioc_fin n ?_
        have harg : ContDiff ℝ n (fun q : ℝ × R 2 => mk2 (q.1 * q.2 0) (q.2 1)) :=
          contDiff_pi.mpr fun i => by
            fin_cases i
            · exact contDiff_fst.mul ((p0.contDiff.of_le (by simp)).comp contDiff_snd)
            · exact (p1.contDiff.of_le (by simp)).comp contDiff_snd
        exact ((contDiff_partial2 hf).of_le (by simp)).comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact contDiff_fst.mul ((p0.contDiff.of_le (by simp)).comp contDiff_snd)
          · exact ih.comp harg)
      exact (h1.smul (contDiff_const)).add (h2.smul (contDiff_const))
  exact contDiff_infty.mpr hnat

lemma partial1_charPhi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    partial1 (charPhi f hf hfd) x = f (mk2 (x 0) (charPhi f hf hfd x)) := by
  dsimp only [partial1]; rw [(hasFDerivAt_charPhi hf hfd hsupp x).fderiv]; simp [mk2]

lemma partial2_charPhi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    partial2 (charPhi f hf hfd) x =
      Real.exp (∫ τ in (0 : ℝ)..x 0, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (x 1))))) := by
  dsimp only [partial2]
  rw [(hasFDerivAt_charPhi hf hfd hsupp x).fderiv, charPhi_deriv_s_eq_exp hf hfd hsupp (x 0) (x 1)]
  simp [mk2, partial2]

lemma partial2_charPhi_ge {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    Real.exp (-(1 / 2 : ℝ)) ≤ partial2 (charPhi f hf hfd) x := by
  dsimp only [partial2]
  rw [(hasFDerivAt_charPhi hf hfd hsupp x).fderiv]
  simpa [mk2] using (partial2_charPhi_bounds hf hfd hsupp (x 0) (x 1)).1

lemma partial2_charPhi_le {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    partial2 (charPhi f hf hfd) x ≤ Real.exp (1 / 2 : ℝ) := by
  dsimp only [partial2]
  rw [(hasFDerivAt_charPhi hf hfd hsupp x).fderiv]
  simpa [mk2] using (partial2_charPhi_bounds hf hfd hsupp (x 0) (x 1)).2

lemma existsUnique_charPhi_inv {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (u v : ℝ) :
    ∃! s : ℝ, charPhi f hf hfd (mk2 u s) = v := by
  have hΦ := contDiff_charPhi hf hfd hsupp
  let g : ℝ → ℝ := fun s => charPhi f hf hfd (mk2 u s)
  have hg_d (s : ℝ) : HasDerivAt g (partial2 (charPhi f hf hfd) (mk2 u s)) s := by
    have hg_cd : ContDiff ℝ ∞ g := hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id)
    rw [partial2_slice_eq hΦ u s]; exact (hg_cd.differentiable (by simp) s).hasDerivAt
  have hg_strict : StrictMono g :=
    strictMono_of_deriv_pos fun s => by rw [(hg_d s).deriv]; exact (Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp _)
  have hlo : g (v - 1) ≤ v := by
    have := charPhi_sub_le hf hf0 hfd hsupp (mk2 u (v - 1))
    rw [mk2_one] at this; linarith [(abs_le.mp this).2]
  have hhi : v ≤ g (v + 1) := by
    have := charPhi_sub_le hf hf0 hfd hsupp (mk2 u (v + 1))
    rw [mk2_one] at this; linarith [(abs_le.mp this).1]
  have hcont : ContinuousOn g (Icc (v - 1) (v + 1)) :=
    (hΦ.continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_id)).continuousOn
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩
  exact ⟨s, hs, fun s' hs' => hg_strict.injective (hs'.trans hs.symm)⟩

def charPsi (f : R 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) : ℝ :=
  Classical.choose (existsUnique_charPhi_inv hf hf0 hfd hsupp (x 0) (x 1))

lemma charPhi_charPsi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    charPhi f hf hfd (mk2 (x 0) (charPsi f hf hf0 hfd hsupp x)) = x 1 :=
  (Classical.choose_spec (existsUnique_charPhi_inv hf hf0 hfd hsupp (x 0) (x 1))).1

lemma charPsi_charPhi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    charPsi f hf hf0 hfd hsupp (mk2 (x 0) (charPhi f hf hfd x)) = x 1 := by
  have hu := Classical.choose_spec (existsUnique_charPhi_inv hf hf0 hfd hsupp (x 0) (charPhi f hf hfd x))
  have h1 : charPhi f hf hfd (mk2 (x 0) (charPsi f hf hf0 hfd hsupp (mk2 (x 0) (charPhi f hf hfd x)))) =
      charPhi f hf hfd (mk2 (x 0) (x 1)) := by
    have := charPhi_charPsi hf hf0 hfd hsupp (mk2 (x 0) (charPhi f hf hfd x))
    rw [mk2_zero, mk2_one] at this; rw [this, mk2_eta]
  exact ((existsUnique_charPhi_inv hf hf0 hfd hsupp (x 0) (charPhi f hf hfd x)).unique
    (by rw [mk2_eta x] at h1; exact h1) (by rw [mk2_eta]))

lemma charPsi_zero {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (v : ℝ) :
    charPsi f hf hf0 hfd hsupp (mk2 0 v) = v := by
  have := charPsi_charPhi hf hf0 hfd hsupp (mk2 0 v)
  rwa [mk2_zero, mk2_one, charPhi_zero] at this

lemma charPsi_sub_le {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) (x : R 2) :
    |charPsi f hf hf0 hfd hsupp x - x 1| ≤ 1 / 64 := by
  have h := charPhi_sub_le hf hf0 hfd hsupp (mk2 (x 0) (charPsi f hf hf0 hfd hsupp x))
  rw [charPhi_charPsi hf hf0 hfd hsupp x, mk2_one, abs_sub_comm] at h
  exact h

lemma contDiff_charPsi {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128) (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0) :
    ContDiff ℝ ∞ (charPsi f hf hf0 hfd hsupp) := by
  let Φ := charPhi f hf hfd
  let Ψ := charPsi f hf hf0 hfd hsupp
  let E : R 2 → R 2 := fun x => mk2 (x 0) (Φ x)
  have hΦ := contDiff_charPhi hf hfd hsupp
  have hE : ContDiff ℝ ∞ E := contDiff_mk2_prod (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : R 2 →L[ℝ] ℝ).contDiff hΦ
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let x₀ : R 2 := mk2 (y₀ 0) (Ψ y₀)
  have hEx₀ : E x₀ = y₀ := by
    funext i; fin_cases i
    · simp [E, x₀, mk2]
    · simpa [E, x₀, mk2] using charPhi_charPsi hf hf0 hfd hsupp y₀
  let a := partial1 Φ x₀
  let b := partial2 Φ x₀
  have hb_ne : b ≠ 0 := ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp x₀)).ne'
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  let DE_to : R 2 →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then p0 else a • p0 + b • p1
  let DE_inv : R 2 →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then p0 else (-a / b) • p0 + b⁻¹ • p1
  let DE : R 2 ≃L[ℝ] R 2 := ContinuousLinearEquiv.equivOfInverse DE_to DE_inv
    (fun v => by funext i; fin_cases i <;> simp [DE_to, DE_inv, p0, p1]; field_simp [hb_ne]; ring)
    (fun v => by funext i; fin_cases i <;> simp [DE_to, DE_inv, p0, p1]; field_simp [hb_ne]; ring)
  have hD_E : HasFDerivAt E (DE : R 2 →L[ℝ] R 2) x₀ := by
    have hD_Φ : HasFDerivAt Φ (a • p0 + b • p1) x₀ := by
      refine (hasFDerivAt_charPhi hf hfd hsupp x₀).congr_fderiv ?_
      have ha : a = f (mk2 (x₀ 0) (Φ x₀)) := partial1_charPhi hf hfd hsupp x₀
      have hb : b = (fderiv ℝ (flowMap f hf hfd) (x₀ 1) 1) (clamp2 (x₀ 0)) := by
        dsimp only [b, partial2]; rw [(hasFDerivAt_charPhi hf hfd hsupp x₀).fderiv]; simp [mk2]
      rw [ha, hb]
    exact hasFDerivAt_pi.mpr fun i => by
      fin_cases i
      · have := p0.hasFDerivAt (x := x₀); convert this using 1; ext v; simp [DE, DE_to, p0]
      · convert hD_Φ using 1; ext v; simp [DE, DE_to, p0, p1]
  have hcd_inv : ContDiffAt ℝ ∞ (hE.contDiffAt.localInverse hD_E (by simp)) y₀ := by
    rw [← hEx₀]; exact hE.contDiffAt.to_localInverse hD_E (by simp)
  have hev_ri : ∀ᶠ y : R 2 in 𝓝 (E x₀), E (hE.contDiffAt.localInverse hD_E (by simp) y) = y :=
    (hE.contDiffAt.hasStrictFDerivAt hD_E (by simp)).eventually_right_inverse
  rw [hEx₀] at hev_ri
  have hev : Ψ =ᶠ[𝓝 y₀] fun y => (hE.contDiffAt.localInverse hD_E (by simp) y) 1 := by
    filter_upwards [hev_ri] with y hy
    let z := hE.contDiffAt.localInverse hD_E (by simp) y
    have hz0 : z 0 = y 0 := by simpa [E, mk2] using congrFun hy 0
    have hz1 : Φ z = y 1 := by have h := congrFun hy 1; change Φ z = y 1 at h; exact h
    have hψ := charPsi_charPhi hf hf0 hfd hsupp z
    rw [hz0, hz1] at hψ; exact hψ
  exact (p1.contDiff.contDiffAt.comp y₀ hcd_inv).congr_of_eventuallyEq hev

lemma charPhi_transport {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
    (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0)
    {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : R 2) :
    partial1 (fun y => g (mk2 (y 0) (charPhi f hf hfd y))) x =
      partial1 g (mk2 (x 0) (charPhi f hf hfd x)) +
      f (mk2 (x 0) (charPhi f hf hfd x)) * partial2 g (mk2 (x 0) (charPhi f hf hfd x)) := by
  let Φ := charPhi f hf hfd
  have hΦ := contDiff_charPhi hf hfd hsupp
  let E : R 2 → R 2 := fun y => mk2 (y 0) (Φ y)
  have hE : ContDiff ℝ ∞ E := contDiff_mk2_prod (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : R 2 →L[ℝ] ℝ).contDiff hΦ
  rw [← mk2_eta x, partial1_slice_eq (hg.comp hE) (x 0) (x 1)]
  have h1 : HasDerivAt (fun r => mk2 r (Φ (mk2 r (x 1)))) (mk2 1 (f (E (mk2 (x 0) (x 1))))) (x 0) :=
    hasDerivAt_mk2_fn (hasDerivAt_id (x 0)) (hasDerivAt_charPhi_u hf hfd hsupp (x 0) (x 1))
  have hd := (hg.differentiable (by simp) (E (mk2 (x 0) (x 1)))).hasFDerivAt.comp_hasDerivAt (x 0) h1
  rw [hd.deriv, mk2_eta]
  have hvec : mk2 1 (f (E x)) = mk2 1 0 + f (E x) • mk2 0 1 := by funext i; fin_cases i <;> simp [mk2]
  rw [hvec, map_add, map_smul, smul_eq_mul]; rfl

lemma tame_comp_tame_bound {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃ M : ℝ → ℝ → ℝ, (∀ A B, 1 ≤ A → 1 ≤ B → 1 ≤ M A B) ∧
      ∀ {f : R 2 → F} {g : F → G} {x : R 2} {A B t : ℝ} (s : ℕ),
        ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → 1 ≤ t → 1 ≤ A → 1 ≤ B →
        (∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i f x‖ ≤ A * t ^ (i - k)) →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B * t ^ (i + s - k)) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ M A B * t ^ (i + s - k) := by
  induction m generalizing G with
  | zero =>
    refine ⟨fun _ B => B, fun _ B _ hB => hB, fun {f g x A B t} s _ _ _ _ _ _ hgb i hi => ?_⟩
    rw [Nat.le_zero.mp hi, norm_iteratedFDeriv_zero]
    simpa using hgb 0 le_rfl
  | succ m ih =>
    let Lcomp : (F →L[ℝ] G) →L[ℝ] (R 2 →L[ℝ] F) →L[ℝ] (R 2 →L[ℝ] G) :=
      ContinuousLinearMap.compL ℝ (R 2) F G
    obtain ⟨M₀, hM₀_one, hM₀⟩ := ih (G := F →L[ℝ] G)
    let M : ℝ → ℝ → ℝ := fun A B => max B (max (M₀ A B) (2 ^ m * M₀ A B * A))
    refine ⟨M, fun A B hA hB => hB.trans (le_max_left _ _),
      fun {f g x A B t} s hf hg ht hA hB hfb hgb i hi => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    cases i with
    | zero =>
      rw [Function.comp_apply, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := g) (x := f x)]
      exact (hgb 0 (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0 _))
    | succ r =>
      have hfd_eq : fderiv ℝ (g ∘ f) = fun y => Lcomp (fderiv ℝ g (f y)) (fderiv ℝ f y) :=
        funext fun y => fderiv_comp y (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)
      have hnorm : ‖iteratedFDeriv ℝ (r + 1) (g ∘ f) x‖ =
          ‖iteratedFDeriv ℝ r (fun y => Lcomp (fderiv ℝ g (f y)) (fderiv ℝ f y)) x‖ := by
        rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
      rw [hnorm]
      have hdg_cd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
      have hdf_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      have hle := Lcomp.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        (hdg_cd.comp hf).contDiffOn hdf_cd.contDiffOn isOpen_univ.uniqueDiffOn (mem_univ x) (n := r) (by simp)
        (ContinuousLinearMap.norm_compL_le ℝ (R 2) F G)
      simp only [iteratedFDerivWithin_univ] at hle
      refine hle.trans ?_
      have hdg_bd : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fderiv ℝ g) (f x)‖ ≤ B * t ^ (j + (s + 1) - k) :=
        fun j hj => by rw [norm_iteratedFDeriv_fderiv]; have heq : j + (s + 1) - k = j + 1 + s - k := by omega
        rw [heq]; exact hgb (j + 1) (by omega)
      have hsum : ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fderiv ℝ g ∘ f) x‖ *
            ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖ ≤
          2 ^ m * M₀ A B * A * t ^ (r + 1 + s - k) := by
        calc ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fderiv ℝ g ∘ f) x‖ *
                ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖
            ≤ ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * (M₀ A B * t ^ (a + (s + 1) - k)) * (A * t ^ (r - a + 1 - k)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              have h1 := hM₀ (s + 1) hf hdg_cd ht hA hB (fun j hj1 hj2 => hfb j hj1 (by omega)) hdg_bd a (by omega)
              have h2 : ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖ ≤ A * t ^ (r - a + 1 - k) := by
                rw [norm_iteratedFDeriv_fderiv]; exact hfb (r - a + 1) (by omega) (by omega)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (hM₀_one A B hA hB)) (pow_nonneg ht0 _)))
          _ ≤ ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * (M₀ A B * A * t ^ (r + 1 + s - k)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              have hpow : t ^ (a + (s + 1) - k) * t ^ (r - a + 1 - k) ≤ t ^ (r + 1 + s - k) := by
                rw [← pow_add]; exact pow_le_pow_right₀ ht (by omega)
              calc (r.choose a : ℝ) * (M₀ A B * t ^ (a + (s + 1) - k)) * (A * t ^ (r - a + 1 - k))
                  = (r.choose a : ℝ) * (M₀ A B * A) * (t ^ (a + (s + 1) - k) * t ^ (r - a + 1 - k)) := by ring
                _ ≤ (r.choose a : ℝ) * (M₀ A B * A) * t ^ (r + 1 + s - k) :=
                    mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (hM₀_one A B hA hB)) hA0))
                _ = (r.choose a : ℝ) * (M₀ A B * A * t ^ (r + 1 + s - k)) := by ring
          _ = 2 ^ r * M₀ A B * A * t ^ (r + 1 + s - k) := by
              have hc : ∑ a ∈ Finset.range (r + 1), (r.choose a : ℝ) = 2 ^ r := by
                rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
              rw [← Finset.sum_mul, hc]; ring
          _ ≤ 2 ^ m * M₀ A B * A * t ^ (r + 1 + s - k) := by
              have h2r : (2 : ℝ) ^ r ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
              gcongr
      exact hsum.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg ht0 _))

private lemma iteratedDeriv_partial2_eq {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : ℕ) (u s : ℝ) :
    iteratedDeriv l (fun r => g (mk2 u r)) s = partial2^[l] g (mk2 u s) := by
  induction l generalizing g s with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have h1 : (fun r => deriv (fun t => g (mk2 u t)) r) = fun r => partial2 g (mk2 u r) :=
      funext fun r => (partial2_slice_eq hg u r).symm
    rw [h1, ih (contDiff_partial2 hg) s]

private lemma partial1_partial2_comm {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : R 2) :
    partial1 (partial2 g) x = partial2 (partial1 g) x := by
  have hsym := hg.contDiffAt.isSymmSndFDerivAt (by simp) (mk2 1 0) (mk2 0 1)
  have h1 : partial1 (partial2 g) x = fderiv ℝ (fderiv ℝ g) x (mk2 1 0) (mk2 0 1) := by
    have hd : HasFDerivAt (partial2 g) ((ContinuousLinearMap.apply ℝ ℝ (mk2 0 1)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (mk2 0 1)).hasFDerivAt.comp x ((hg.fderiv_right (by simp)).differentiable (by simp) x).hasFDerivAt
    dsimp only [partial1]; rw [hd.fderiv]; rfl
  have h2 : partial2 (partial1 g) x = fderiv ℝ (fderiv ℝ g) x (mk2 0 1) (mk2 1 0) := by
    have hd : HasFDerivAt (partial1 g) ((ContinuousLinearMap.apply ℝ ℝ (mk2 1 0)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (mk2 1 0)).hasFDerivAt.comp x ((hg.fderiv_right (by simp)).differentiable (by simp) x).hasFDerivAt
    dsimp only [partial2]; rw [hd.fderiv]; rfl
  rw [h1, h2, hsym]

private lemma partial1_partial2_iter_comm {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : ℕ) :
    partial1 (partial2^[l] g) = partial2^[l] (partial1 g) := by
  induction l generalizing g with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := ih (contDiff_partial2 hg)
    rw [h1]
    exact congrArg (partial2^[l]) (funext fun x => partial1_partial2_comm hg x)

private lemma norm_iteratedFDeriv_of_partials {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (x : R 2) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j + 1) g x‖ ≤
      ‖iteratedFDeriv ℝ j (partial1 g) x‖ + ‖iteratedFDeriv ℝ j (partial2 g) x‖ := by
  let p0 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let p1 : R 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v 0
  have hp1 : ‖p1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_le_pi_norm v 1
  have hfd : fderiv ℝ g = fun y => partial1 g y • p0 + partial2 g y • p1 := funext fun y => by
    ext v
    have hv : v = v 0 • mk2 1 0 + v 1 • mk2 0 1 := by funext i; fin_cases i <;> simp [mk2]
    conv_lhs => rw [hv]
    simp [partial1, partial2, p0, p1, smul_eq_mul, mul_comm]
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  have h1 : ContDiff ℝ ∞ (fun y => partial1 g y • p0) := (contDiff_partial1 hg).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun y => partial2 g y • p1) := (contDiff_partial2 hg).smul contDiff_const
  rw [iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · let L0 : ℝ →L[ℝ] (R 2 →L[ℝ] ℝ) := (ContinuousLinearMap.smulRightL ℝ (R 2) ℝ p0)
    have hL0 : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun v => by
        change ‖r * v 0‖ ≤ ‖r‖ * ‖v‖; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 0) (norm_nonneg r))
    have heq : (fun y => partial1 g y • p0) = L0 ∘ partial1 g := by funext y; ext v; simp [L0, p0, smul_eq_mul]
    rw [heq]
    exact (L0.norm_iteratedFDeriv_comp_left (contDiff_partial1 hg).contDiffAt (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL0)
  · let L1 : ℝ →L[ℝ] (R 2 →L[ℝ] ℝ) := (ContinuousLinearMap.smulRightL ℝ (R 2) ℝ p1)
    have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun v => by
        change ‖r * v 1‖ ≤ ‖r‖ * ‖v‖; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 1) (norm_nonneg r))
    have heq : (fun y => partial2 g y • p1) = L1 ∘ partial2 g := by funext y; ext v; simp [L1, p1, smul_eq_mul]
    rw [heq]
    exact (L1.norm_iteratedFDeriv_comp_left (contDiff_partial2 hg).contDiffAt (by simp)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL1)

private lemma norm_iteratedFDeriv_partial2_iter_le {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l j : ℕ) (x : R 2) :
    ‖iteratedFDeriv ℝ j (partial2^[l] g) x‖ ≤ ‖iteratedFDeriv ℝ (j + l) g x‖ := by
  induction l generalizing g j with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (contDiff_partial2 hg) j
    have h2 := norm_iteratedFDeriv_partial_le hg (mk2 0 1) (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) x (j + l)
    exact h1.trans (by simpa [Nat.add_assoc] using h2)

private lemma contDiff_intervalIntegral_deriv {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (n : ℕ) (a b s : ℝ) :
    iteratedDeriv n (fun r => ∫ τ in a..b, G (τ, r)) s =
      ∫ τ in a..b, iteratedDeriv n (fun r => G (τ, r)) s := by
  have hchg (f : ℝ → ℝ) (hf : Continuous f) :
      ∫ τ in a..b, f τ = (b - a) * ∫ σ in Ioc (0 : ℝ) 1, f (a + σ * (b - a)) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases hab : b - a = 0
    · have : b = a := by linarith
      simp [this]
    · have hc := intervalIntegral.integral_comp_mul_right (fun x => f (a + x)) hab (a := (0 : ℝ)) (b := 1)
      have hc2 := intervalIntegral.integral_comp_add_left f a (a := (0 : ℝ)) (b := b - a)
      simp only [zero_mul, one_mul, add_zero, show a + (b - a) = b by ring, smul_eq_mul] at hc hc2
      rw [show (fun x => f (a + x * (b - a))) = fun x => (fun y => f (a + y)) (x * (b - a)) from rfl, hc, hc2]
      rw [← mul_assoc, mul_inv_cancel₀ hab, one_mul]
  induction n generalizing G s with
  | zero => simp
  | succ n ih =>
    let G' : ℝ × ℝ → ℝ := fun p => deriv (fun r => G (p.1, r)) p.2
    have hG'_cd : ContDiff ℝ ∞ G' := by
      have heq : G' = fun p => (fderiv ℝ G p) (0, 1) := funext fun p => by
        have h1 : HasDerivAt (fun r => (p.1, r)) (0, 1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact ((hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 h1).deriv
      rw [heq]; exact (hG.fderiv_right (by simp)).clm_apply contDiff_const
    have hd_all (r₀ : ℝ) : HasDerivAt (fun r => ∫ τ in a..b, G (τ, r)) (∫ τ in a..b, G' (τ, r₀)) r₀ := by
      have hfun : (fun r => ∫ τ in a..b, G (τ, r)) = fun r => (b - a) * ∫ σ in Ioc (0 : ℝ) 1, G (a + σ * (b - a), r) :=
        funext fun r => hchg (fun τ => G (τ, r)) (hG.continuous.comp (continuous_id.prodMk continuous_const))
      rw [hfun, hchg (fun τ => G' (τ, r₀)) (hG'_cd.continuous.comp (continuous_id.prodMk continuous_const))]
      let F : ℝ → ℝ → ℝ := fun r σ => G (a + σ * (b - a), r)
      let F' : ℝ → ℝ → ℝ := fun r σ => G' (a + σ * (b - a), r)
      have hF_c : Continuous (Function.uncurry F) := hG.continuous.comp ((continuous_const.add (continuous_snd.mul continuous_const)).prodMk continuous_fst)
      have hF'_c : Continuous (Function.uncurry F') := hG'_cd.continuous.comp ((continuous_const.add (continuous_snd.mul continuous_const)).prodMk continuous_fst)
      obtain ⟨M, hM⟩ := (isCompact_closedBall r₀ 1 |>.prod isCompact_Icc : IsCompact (closedBall r₀ 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hF'_c.continuousOn
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (F := F) (F' := F') (s := ball r₀ 1) (x₀ := r₀) (bound := fun _ => M)
        (ball_mem_nhds r₀ zero_lt_one)
        (Eventually.of_forall fun r => (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (by
          obtain ⟨M0, hM0⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn (hF_c.comp (continuous_const.prodMk continuous_id)).continuousOn
          exact (integrableOn_const (by simp [Real.volume_Ioc]) : IntegrableOn (fun _ : ℝ => M0) (Ioc 0 1)).mono'
            (hF_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
            (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ => hM0 σ (Ioc_subset_Icc_self hσ)))
        (hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ r hr => hM (r, σ) ⟨ball_subset_closedBall hr, Ioc_subset_Icc_self hσ⟩)
        (integrableOn_const (by simp [Real.volume_Ioc]))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun σ _ r _ =>
          ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) r).hasDerivAt)
      exact hdom.const_mul (b - a)
    rw [iteratedDeriv_succ', show deriv (fun r => ∫ τ in a..b, G (τ, r)) = fun r => ∫ τ in a..b, G' (τ, r) from
      funext fun r => (hd_all r).deriv, ih hG'_cd s]
    exact intervalIntegral.integral_congr fun τ _ => (iteratedDeriv_succ').symm

lemma charPhi_slice_tame_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃ M : ℝ → ℝ, (∀ B, 1 ≤ B → 1 ≤ M B) ∧
      ∀ {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
        (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
        (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0)
        {B t : ℝ}, 1 ≤ t → 1 ≤ B →
        (∀ x : R 2, ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        ∀ u s : ℝ, ∀ b, 1 ≤ b → b ≤ m →
          |iteratedDeriv b (fun r => charPhi f hf hfd (mk2 u r)) s| ≤ M B * t ^ (b - k) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 1, fun _ _ => le_rfl, fun _ _ _ _ _ _ _ _ b hb1 hb2 => by omega⟩
  | succ m ih =>
    obtain ⟨M₀, hM₀_one, hM₀⟩ := ih
    obtain ⟨Mc, hMc_one, hMc⟩ := tame_comp_tame_bound (F := R 2) (G := ℝ) hk m
    let M : ℝ → ℝ := fun B => max (max 2 (M₀ B)) (4 * (2 ^ m * Mc (max 1 (M₀ B)) B * max 2 (M₀ B)))
    refine ⟨M, fun B hB => (hM₀_one B hB).trans ((le_max_right _ _).trans (le_max_left _ _)),
      fun {f} hf hfd hsupp {B t} ht hB hfb u s b hb1 hb2 => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hΦ := contDiff_charPhi hf hfd hsupp
    by_cases hbm : b ≤ m
    · exact (hM₀ hf hfd hsupp ht hB (fun x i hi => hfb x i (by omega)) u s b hb1 hbm).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg ht0 _))
    have hbeq : b = m + 1 := by omega
    subst hbeq
    cases m with
    | zero =>
      rw [iteratedDeriv_one, ← partial2_slice_eq hΦ u s]
      have hle := (partial2_charPhi_le hf hfd hsupp (mk2 u s)).trans (by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          rw [Real.exp_neg] at h1
          have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
          rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
        exact this)
      rw [abs_of_pos ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp _))]
      have hM2 : (2 : ℝ) ≤ M B := (le_max_left _ _).trans (le_max_left _ _)
      have ht1 : (1 : ℝ) ≤ t ^ (0 + 1 - k) := one_le_pow₀ ht
      nlinarith
    | succ r =>
      have hlow (τ : ℝ) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ r + 1) :
          |iteratedDeriv c (fun r' => charPhi f hf hfd (mk2 τ r')) s| ≤ max 2 (M₀ B) * t ^ (c - k) :=
        (hM₀ hf hfd hsupp ht hB (fun x i hi => hfb x i (by omega)) τ s c hc1 hc2).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _))
      have hD_int (τ : ℝ) :
          iteratedDeriv (r + 2) (fun σ => charPhi f hf hfd (mk2 τ σ) - σ) s =
            ∫ t' in (0 : ℝ)..τ, iteratedDeriv (r + 2) (fun σ => f (mk2 t' (charPhi f hf hfd (mk2 t' σ)))) s := by
        have hfun : (fun σ => charPhi f hf hfd (mk2 τ σ) - σ) =
            fun σ => ∫ t' in (0 : ℝ)..τ, f (mk2 t' (charPhi f hf hfd (mk2 t' σ))) :=
          funext fun σ => by rw [charPhi_integral_eq hf hfd hsupp τ σ]; ring
        rw [hfun]
        have hG : ContDiff ℝ ∞ (Function.uncurry fun t' σ => f (mk2 t' (charPhi f hf hfd (mk2 t' σ)))) :=
          hf.comp (contDiff_mk2_prod contDiff_fst (hΦ.comp (contDiff_mk2_prod contDiff_fst contDiff_snd)))
        exact (contDiff_intervalIntegral_deriv hG (r + 2) 0 τ s).symm
      let C_rem : ℝ := 2 ^ (r + 1) * Mc (max 1 (M₀ B)) B * max 2 (M₀ B) * t ^ (r + 2 - k)
      have hrem_bd (τ : ℝ) :
          |iteratedDeriv (r + 2) (fun σ => f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) s -
            partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s))) *
              iteratedDeriv (r + 2) (fun σ => charPhi f hf hfd (mk2 τ σ)) s| ≤ C_rem := by
        have hdt_eq : deriv (fun σ => f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) =
            fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ))) *
              deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ := funext fun σ => by
          have ha : HasDerivAt (fun ρ => charPhi f hf hfd (mk2 τ ρ))
              (deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ) σ :=
            ((hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id)).differentiable (by simp) σ).hasDerivAt
          have hb : HasDerivAt (fun y => f (mk2 τ y)) (partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ))))
              (charPhi f hf hfd (mk2 τ σ)) := by
            rw [partial2_slice_eq hf τ _]
            exact ((hf.comp (contDiff_mk2_prod contDiff_const contDiff_id)).differentiable (by simp) _).hasDerivAt
          exact (hb.comp σ ha).deriv
        rw [iteratedDeriv_succ' (n := r + 1), hdt_eq]
        have hu1 : ContDiff ℝ ∞ (fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) :=
          (contDiff_partial2 hf).comp (contDiff_mk2_prod contDiff_const (hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id)))
        have hu2 : ContDiff ℝ ∞ (fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ) :=
          ((contDiff_infty_iff_deriv.mp (hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id))).2)
        rw [iteratedDeriv_mul (hu1.contDiffAt.of_le (by simp)) (hu2.contDiffAt.of_le (by simp))]
        have hterm0 : (r + 1).choose 0 *
            iteratedDeriv 0 (fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) s *
            iteratedDeriv (r + 1) (fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ) s =
            partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s))) *
              iteratedDeriv (r + 2) (fun σ => charPhi f hf hfd (mk2 τ σ)) s := by
          simp [← iteratedDeriv_succ']
        rw [Finset.sum_range_succ', hterm0, add_sub_cancel_right]
        refine (norm_sum_le _ _).trans ?_
        have hsum_bd : ∑ a ∈ Finset.range (r + 1),
            ‖((r + 1).choose (a + 1) : ℝ) *
              iteratedDeriv (a + 1) (fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) s *
              iteratedDeriv (r - a) (fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ) s‖ ≤
            ∑ a ∈ Finset.range (r + 1),
              ((r + 1).choose (a + 1) : ℝ) *
                (Mc (max 1 (M₀ B)) B * t ^ (a + 1 + 1 - k)) *
                (max 2 (M₀ B) * t ^ (r - a + 1 - k)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.norm_eq_abs]
          have hA1 : 1 ≤ max 1 (M₀ B) := le_max_left _ _
          let hmap : R 2 → R 2 := fun z => mk2 τ (charPhi f hf hfd (mk2 τ (z 0)))
          let p2f : R 2 → ℝ := partial2 f
          have hh_cd : ContDiff ℝ ∞ hmap :=
            contDiff_mk2_prod contDiff_const (hΦ.comp (contDiff_mk2_prod contDiff_const (ContinuousLinearMap.proj (0 : Fin 2)).contDiff))
          have hh_bd : ∀ j, 1 ≤ j → j ≤ r + 1 → ‖iteratedFDeriv ℝ j hmap (mk2 s 0)‖ ≤ max 1 (M₀ B) * t ^ (j - k) := by
            intro j hj1 hj2
            have hsc_bd : ‖iteratedFDeriv ℝ j (fun z : R 2 => charPhi f hf hfd (mk2 τ (z 0))) (mk2 s 0)‖ ≤
                M₀ B * t ^ (j - k) := by
              have hcomp := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).iteratedFDeriv_comp_right
                (hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id)) (mk2 s 0) (i := j) (by simp)
              rw [show (fun z : R 2 => charPhi f hf hfd (mk2 τ (z 0))) =
                (fun ρ => charPhi f hf hfd (mk2 τ ρ)) ∘ (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) from rfl,
                hcomp]
              refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
              have hp0 : ∏ _ : Fin j, ‖ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)‖ ≤ 1 := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                  rw [one_mul]; exact norm_le_pi_norm v 0)
              have heq_d : ‖iteratedFDeriv ℝ j (fun ρ => charPhi f hf hfd (mk2 τ ρ)) s‖ =
                  |iteratedDeriv j (fun ρ => charPhi f hf hfd (mk2 τ ρ)) s| := by
                rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
              exact (mul_le_of_le_one_right (norm_nonneg _) hp0).trans
                (by simpa [mk2, heq_d] using hM₀ hf hfd hsupp ht hB (fun x i hi => hfb x i (by omega)) τ s j hj1 hj2)
            let L1 : ℝ →L[ℝ] R 2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (mk2 0 1)
            have hsm_eq : hmap = (fun _ : R 2 => mk2 τ 0) +
                (L1 ∘ fun z : R 2 => charPhi f hf hfd (mk2 τ (z 0))) := by
              funext z; funext i; fin_cases i <;> simp [hmap, L1, mk2]
            rw [hsm_eq, iteratedFDeriv_add_apply (contDiff_const.contDiffAt.of_le (by simp))
              ((L1.contDiff.comp (hΦ.comp (contDiff_mk2_prod contDiff_const (ContinuousLinearMap.proj (0 : Fin 2)).contDiff))).contDiffAt.of_le (by simp)),
              iteratedFDeriv_const_of_ne (by omega : j ≠ 0), zero_add]
            have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ => by
              rw [one_mul]
              exact (pi_norm_le_iff_of_nonneg (norm_nonneg ρ)).mpr fun i => by fin_cases i <;> simp [L1, mk2]
            exact (L1.norm_iteratedFDeriv_comp_left
              (hΦ.comp (contDiff_mk2_prod contDiff_const (ContinuousLinearMap.proj (0 : Fin 2)).contDiff)).contDiffAt
              (by simp)).trans ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans
                (hsc_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _))))
          have hg_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j p2f (hmap (mk2 s 0))‖ ≤ B * t ^ (j + 1 - k) :=
            fun j hj => (norm_iteratedFDeriv_partial_le hf (mk2 0 1) (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) _ j).trans
              (hfb _ (j + 1) (by omega))
          have hcm := hMc 1 hh_cd (contDiff_partial2 hf) ht hA1 hB hh_bd hg_bd (a + 1) (by omega)
          have h1 : |iteratedDeriv (a + 1) (fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) s| ≤
              Mc (max 1 (M₀ B)) B * t ^ (a + 1 + 1 - k) := by
            have heq_sl : iteratedDeriv (a + 1) (fun σ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ σ)))) s =
                iteratedDeriv (a + 1) (fun σ => (p2f ∘ hmap) (mk2 σ 0)) s := by
              congr 1; funext σ; simp [p2f, hmap, mk2]
            rw [heq_sl, ← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            let L0 : ℝ →L[ℝ] R 2 := ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0
            have hL0 : ‖L0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ => by
              rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg ρ)).mpr fun i => by fin_cases i <;> simp [L0]
            have hcmp0 := L0.iteratedFDeriv_comp_right ((contDiff_partial2 hf).comp hh_cd) s (i := a + 1) (by simp)
            rw [show (fun σ => (p2f ∘ hmap) (mk2 σ 0)) = (p2f ∘ hmap) ∘ L0 from by
              funext σ; congr 1; funext i; fin_cases i <;> simp [L0, mk2], hcmp0]
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            have hp0 : ∏ _ : Fin (a + 1), ‖L0‖ ≤ 1 := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_one₀ (norm_nonneg _) hL0
            exact (mul_le_of_le_one_right (norm_nonneg _) hp0).trans (by simpa [show L0 s = mk2 s 0 by funext i; fin_cases i <;> simp [L0, mk2]] using hcm)
          have h2 : |iteratedDeriv (r - a) (fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ) s| ≤
              max 2 (M₀ B) * t ^ (r - a + 1 - k) := by
            rw [← iteratedDeriv_succ']
            exact hlow τ (r - a + 1) (by omega) (by omega)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (hMc_one _ _ hA1 hB)) (pow_nonneg ht0 _)))
        refine hsum_bd.trans ?_
        calc ∑ a ∈ Finset.range (r + 1),
              ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * t ^ (a + 1 + 1 - k)) *
                (max 2 (M₀ B) * t ^ (r - a + 1 - k))
            ≤ ∑ a ∈ Finset.range (r + 1),
              ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * max 2 (M₀ B) * t ^ (r + 2 - k)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              have hpow : t ^ (a + 1 + 1 - k) * t ^ (r - a + 1 - k) ≤ t ^ (r + 2 - k) := by
                rw [← pow_add]; exact pow_le_pow_right₀ ht (by omega)
              calc ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * t ^ (a + 1 + 1 - k)) *
                    (max 2 (M₀ B) * t ^ (r - a + 1 - k))
                  = ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * max 2 (M₀ B)) *
                    (t ^ (a + 1 + 1 - k) * t ^ (r - a + 1 - k)) := by ring
                _ ≤ ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * max 2 (M₀ B)) * t ^ (r + 2 - k) :=
                    mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (hMc_one _ _ (le_max_left _ _) hB)) (by positivity)))
                _ = ((r + 1).choose (a + 1) : ℝ) * (Mc (max 1 (M₀ B)) B * max 2 (M₀ B) * t ^ (r + 2 - k)) := by ring
          _ ≤ (∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℝ)) * (Mc (max 1 (M₀ B)) B * max 2 (M₀ B) * t ^ (r + 2 - k)) := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (zero_le_one.trans (hMc_one _ _ (le_max_left _ _) hB)) (by positivity)) (pow_nonneg ht0 _))
              rw [Finset.sum_range_succ']; linarith
          _ = C_rem := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; dsimp only [C_rem]; ring
      let ψ : ℝ → ℝ := fun τ => iteratedDeriv (r + 2) (fun σ => charPhi f hf hfd (mk2 τ σ)) s
      have hψ_cont : Continuous ψ := by
        have h1 : ψ = fun τ => partial2^[r + 2] (charPhi f hf hfd) (mk2 τ s) :=
          funext fun τ => iteratedDeriv_partial2_eq hΦ (r + 2) τ s
        rw [h1]
        have hcd_it : ∀ l, ∀ {g : R 2 → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (partial2^[l] g) := fun l => by
          induction l with
          | zero => intro g hg; exact hg
          | succ l ih => intro g hg; rw [Function.iterate_succ_apply]; exact ih (contDiff_partial2 hg)
        exact (hcd_it (r + 2) hΦ).continuous.comp (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
      obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hψ_cont.abs.continuousOn
      have hψ_eq_c (τ : ℝ) : ψ τ = ψ (clamp2 τ).1 := by
        have h1 : ∀ σ, charPhi f hf hfd (mk2 τ σ) = charPhi f hf hfd (mk2 (clamp2 τ).1 σ) := fun σ => by
          simp [charPhi, mk2_zero, mk2_one]
        simp only [ψ, show (fun σ => charPhi f hf hfd (mk2 τ σ)) = fun σ => charPhi f hf hfd (mk2 (clamp2 τ).1 σ) from funext h1]
      have hψ_bd (τ : ℝ) (hτ : τ ∈ Icc (-2 : ℝ) 2) : |ψ τ| ≤ 2 * C_rem + (1 / 2) * |ψ τ₀| := by
        have hder_eq : iteratedDeriv (r + 2) (fun σ => charPhi f hf hfd (mk2 τ σ) - σ) s = ψ τ := by
          have hd : (fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ) - ρ) σ) =
              fun σ => deriv (fun ρ => charPhi f hf hfd (mk2 τ ρ)) σ - 1 := funext fun σ =>
            (((hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id)).differentiable (by simp) σ).hasDerivAt.sub (hasDerivAt_id σ)).deriv
          rw [iteratedDeriv_succ', hd, iteratedDeriv_sub
            ((((contDiff_infty_iff_deriv.mp (hΦ.comp (contDiff_mk2_prod contDiff_const contDiff_id))).2)).contDiffAt.of_le (by simp))
            contDiff_const.contDiffAt,
            iteratedDeriv_const, ite_eq_right (by omega), sub_zero, ← iteratedDeriv_succ']
        have hstep' : ψ τ = ∫ t' in (0 : ℝ)..τ, iteratedDeriv (r + 2) (fun σ => f (mk2 t' (charPhi f hf hfd (mk2 t' σ)))) s := by
          rw [← hder_eq, hD_int τ]
        rw [hstep']
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
          (C := C_rem + (1 / 4) * |ψ τ₀|) fun t' ht' => by
            have ht'_mem : t' ∈ Icc (-2 : ℝ) 2 := by
              rcases le_or_gt 0 τ with h0 | h0
              · rw [uIoc_of_le h0] at ht'; exact ⟨by linarith [ht'.1], ht'.2.trans hτ.2⟩
              · rw [uIoc_of_ge h0.le] at ht'; exact ⟨hτ.1.trans ht'.1.le, by linarith [ht'.2]⟩
            have hrem := hrem_bd t'
            have hlin : |partial2 f (mk2 t' (charPhi f hf hfd (mk2 t' s))) * ψ t'| ≤ (1 / 4) * |ψ τ₀| := by
              rw [abs_mul]
              exact mul_le_mul (hfd _) (hmax ht'_mem) (abs_nonneg _) (by norm_num)
            rw [Real.norm_eq_abs]
            have htri := abs_add_le
              (iteratedDeriv (r + 2) (fun σ => f (mk2 t' (charPhi f hf hfd (mk2 t' σ)))) s -
                partial2 f (mk2 t' (charPhi f hf hfd (mk2 t' s))) * ψ t')
              (partial2 f (mk2 t' (charPhi f hf hfd (mk2 t' s))) * ψ t')
            rw [sub_add_cancel] at htri
            linarith
        rw [Real.norm_eq_abs, sub_zero] at hle
        have hτ_abs : |τ| ≤ 2 := abs_le.mpr hτ
        have hC_nn : 0 ≤ C_rem := by dsimp [C_rem]; positivity
        nlinarith
      have hmax_le : |ψ τ₀| ≤ 4 * C_rem := by linarith [hψ_bd τ₀ hτ₀]
      have hres : |ψ u| ≤ 4 * C_rem := by rw [hψ_eq_c u]; exact (hmax (clamp2 u).2).trans hmax_le
      have h4C : 4 * C_rem = (4 * (2 ^ (r + 1) * Mc (max 1 (M₀ B)) B * max 2 (M₀ B))) * t ^ (r + 1 + 1 - k) := by dsimp [C_rem]; ring
      rw [h4C] at hres
      exact hres.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _))

private lemma contDiff_partial2_iter {g : R 2 → ℝ} (hg : ContDiff ℝ ∞ g) (l : ℕ) :
    ContDiff ℝ ∞ (partial2^[l] g) := by
  induction l with
  | zero => exact hg
  | succ l ih => rw [Function.iterate_succ_apply']; exact contDiff_partial2 ih

private lemma intervalIntegral_deriv_eq_r {g : ℝ → R 2 → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (l : ℕ) (u s : ℝ) :
    iteratedDeriv l (fun r => ∫ τ in (0 : ℝ)..u, g τ (mk2 u r)) s =
      ∫ τ in (0 : ℝ)..u, iteratedDeriv l (fun r => g τ (mk2 u r)) s := by
  have hG : ContDiff ℝ ∞ (Function.uncurry fun τ r => g τ (mk2 u r)) :=
    hg.comp (contDiff_fst.prodMk (contDiff_mk2_prod contDiff_const contDiff_snd))
  exact contDiff_intervalIntegral_deriv hG l 0 u s

lemma charPhi_tame_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃ M : ℝ → ℝ, (∀ B, 1 ≤ B → 1 ≤ M B) ∧
      ∀ {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
        (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128)
        (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
        (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0)
        {B t : ℝ}, 1 ≤ t → 1 ≤ B →
        (∀ x : R 2, ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        ∀ x : R 2, ∀ i, 1 ≤ i → i ≤ m →
          ‖iteratedFDeriv ℝ i (charPhi f hf hfd) x‖ ≤ M B * t ^ (i - k) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 1, fun _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ i hi1 hi2 => by omega⟩
  | succ m ih =>
    obtain ⟨M₀, hM₀_one, hM₀⟩ := ih
    obtain ⟨Ms, hMs_one, hMs⟩ := charPhi_slice_tame_bound hk (m + 1)
    obtain ⟨Mc, hMc_one, hMc⟩ := tame_comp_tame_bound (F := R 2) (G := ℝ) hk m
    obtain ⟨Me, hMe_one, hMe⟩ := exp_tame_bound (n := 2) m (k - 1)
    let A : ℝ → ℝ := fun B => 1 + M₀ B
    let CH0 : ℝ → ℝ := fun B => max 1 (2 * Mc (A B) B)
    let CH : ℝ → ℝ := fun B => 2 ^ (m + 1) * CH0 B
    let M : ℝ → ℝ := fun B => max (max 3 (M₀ B)) (Mc (A B) B + Me (CH B) * Real.exp (CH B))
    refine ⟨M, fun B hB => (by norm_num : (1 : ℝ) ≤ 3).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun {f} hf hf0 hfd hsupp {B t} ht hB hfb x i hi1 hi2 => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hΦ := contDiff_charPhi hf hfd hsupp
    by_cases him : i ≤ m
    · exact (hM₀ hf hf0 hfd hsupp ht hB (fun y j hj => hfb y j (by omega)) x i hi1 him).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg ht0 _))
    have hieq : i = m + 1 := by omega
    subst hieq
    cases m with
    | zero =>
      have hfd1 := norm_iteratedFDeriv_of_partials hΦ x 0
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hfd1
      have h1 : |partial1 (charPhi f hf hfd) x| ≤ 1 := by
        rw [partial1_charPhi hf hfd hsupp x]; linarith [hf0 (mk2 (x 0) (charPhi f hf hfd x))]
      have h2 : |partial2 (charPhi f hf hfd) x| ≤ 2 := by
        rw [abs_of_pos ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp x))]
        have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          rw [Real.exp_neg] at h1
          have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
          rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
        exact (partial2_charPhi_le hf hfd hsupp x).trans he2
      have h3 : (3 : ℝ) ≤ M B := (le_max_left _ _).trans (le_max_left _ _)
      have ht1 : (1 : ℝ) ≤ t ^ (0 + 1 - k) := one_le_pow₀ ht
      nlinarith
    | succ r =>
      have hA1 : 1 ≤ A B := by dsimp [A]; linarith [hM₀_one B hB]
      let E : R 2 → R 2 := fun y => mk2 (y 0) (charPhi f hf hfd y)
      have hE_cd : ContDiff ℝ ∞ E := contDiff_mk2_prod (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : R 2 →L[ℝ] ℝ).contDiff hΦ
      have hE_bd (y : R 2) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r + 1) :
          ‖iteratedFDeriv ℝ j E y‖ ≤ A B * t ^ (j - k) := by
        let L0 : R 2 →L[ℝ] R 2 := ContinuousLinearMap.pi fun idx => if idx = 0 then ContinuousLinearMap.proj (0 : Fin 2) else 0
        let L1 : ℝ →L[ℝ] R 2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (mk2 0 1)
        have hE_eq : E = (L0 : R 2 → R 2) + (L1 ∘ charPhi f hf hfd) := by
          funext z; funext idx; fin_cases idx <;> simp [E, L0, L1, mk2]
        rw [hE_eq, iteratedFDeriv_add_apply (L0.contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
          ((L1.contDiff.comp hΦ).contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞))]
        have hL0_bd : ‖iteratedFDeriv ℝ j (L0 : R 2 → R 2) y‖ ≤ if j = 1 then 1 else 0 := by
          cases j with
          | zero => omega
          | succ j' => cases j' with
            | zero =>
              simp only [↓reduceIte]; rw [norm_iteratedFDeriv_one, L0.hasFDerivAt.fderiv]
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun idx => by
                  fin_cases idx <;> simp [L0, norm_le_pi_norm v 0]
            | succ j'' =>
              simp only [show j'' + 1 + 1 ≠ 1 by omega, ↓reduceIte, ← norm_iteratedFDeriv_fderiv,
                show fderiv ℝ (L0 : R 2 → R 2) = fun _ => L0 from funext fun _ => L0.hasFDerivAt.fderiv,
                iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'')]
              simp
        have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ => by
          rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg ρ)).mpr fun idx => by fin_cases idx <;> simp [L1, mk2]
        have hL1_bd : ‖iteratedFDeriv ℝ j (L1 ∘ charPhi f hf hfd) y‖ ≤ M₀ B * t ^ (j - k) :=
          (L1.norm_iteratedFDeriv_comp_left hΦ.contDiffAt (by simp)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans
              (hM₀ hf hf0 hfd hsupp ht hB (fun z a ha => hfb z a (by omega)) y j hj1 hj2))
        refine (norm_add_le _ _).trans ?_
        by_cases hj1' : j = 1
        · subst hj1'
          rw [if_pos rfl] at hL0_bd
          have ht1 : (1 : ℝ) ≤ t ^ (1 - k) := one_le_pow₀ ht
          dsimp [A]; nlinarith [ht1]
        · rw [ite_eq_right hj1'] at hL0_bd
          dsimp [A]; nlinarith [pow_nonneg ht0 (j - k)]
      have hfd_step := norm_iteratedFDeriv_of_partials hΦ x (r + 1)
      have hp1_bd : ‖iteratedFDeriv ℝ (r + 1) (partial1 (charPhi f hf hfd)) x‖ ≤
          Mc (A B) B * t ^ (r + 2 - k) := by
        have heq : partial1 (charPhi f hf hfd) = f ∘ E :=
          funext fun y => partial1_charPhi hf hfd hsupp y
        rw [heq]
        exact (hMc 0 hE_cd hf ht hA1 hB (hE_bd x) (fun j hj => by simpa using hfb (E x) j (by omega)) (r + 1) le_rfl).trans
          (mul_le_mul_of_nonneg_right (le_rfl) (pow_le_pow_right₀ ht (by omega)))
      let H : R 2 → ℝ := fun y => ∫ τ in (0 : ℝ)..y 0, partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (y 1))))
      have hH_cd : ContDiff ℝ ∞ H := by
        have hH_eq : H = fun y : R 2 => y 0 * ∫ σ in Ioc (0 : ℝ) 1,
            partial2 f (mk2 (σ * y 0) (charPhi f hf hfd (mk2 (σ * y 0) (y 1)))) := by
          funext y
          rw [← intervalIntegral.integral_of_le zero_le_one]
          by_cases hy : y 0 = 0
          · simp [H, hy]
          · have hc := intervalIntegral.integral_comp_mul_right
              (fun τ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (y 1))))) hy (a := (0 : ℝ)) (b := 1)
            simp only [zero_mul, one_mul, smul_eq_mul] at hc
            rw [hc, ← mul_assoc, mul_inv_cancel₀ hy, one_mul]
        rw [hH_eq]
        refine (ContinuousLinearMap.proj (0 : Fin 2)).contDiff.mul (contDiff_integral_const_Ioc_gen ?_)
        exact (contDiff_partial2 hf).comp (contDiff_mk2_prod
          (contDiff_fst.mul ((ContinuousLinearMap.proj (0 : Fin 2)).contDiff.comp contDiff_snd))
          (hΦ.comp (contDiff_mk2_prod
            (contDiff_fst.mul ((ContinuousLinearMap.proj (0 : Fin 2)).contDiff.comp contDiff_snd))
            ((ContinuousLinearMap.proj (1 : Fin 2)).contDiff.comp contDiff_snd))))
      have hp1H : partial1 H = partial2 f ∘ E := funext fun y => by
        rw [← mk2_eta y, partial1_slice_eq hH_cd (y 0) (y 1)]
        have hcont : Continuous (fun τ : ℝ => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ (y 1))))) :=
          (contDiff_partial2 hf).continuous.comp (continuous_pi fun idx => by
            fin_cases idx
            · exact continuous_id
            · exact hΦ.continuous.comp (continuous_pi fun j => by fin_cases j; exact continuous_id; exact continuous_const))
        exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (y 0))
          (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).deriv
      have hp1H_bd (y : R 2) (j : ℕ) (hj : j ≤ r + 1) :
          ‖iteratedFDeriv ℝ j (partial1 H) y‖ ≤ Mc (A B) B * t ^ (j + 1 - k) := by
        rw [hp1H]
        exact hMc 1 hE_cd (contDiff_partial2 hf) ht hA1 hB (hE_bd y)
          (fun a ha => (norm_iteratedFDeriv_partial_le hf (mk2 0 1) (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) _ a).trans
            (hfb _ (a + 1) (by omega))) j hj
      have hH_slice_bd (l : ℕ) (hl : l ≤ r + 1) (y : R 2) :
          |partial2^[l] H y| ≤ CH0 B * t ^ (l + 1 - k) := by
        have hseq : partial2^[l] H y = iteratedDeriv l (fun s => H (mk2 (y 0) s)) (y 1) := by
          rw [iteratedDeriv_partial2_eq hH_cd l (y 0) (y 1), mk2_eta]
        rw [hseq]
        have hG : ContDiff ℝ ∞ (Function.uncurry fun τ s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) :=
          (contDiff_partial2 hf).comp (contDiff_mk2_prod contDiff_fst (hΦ.comp (contDiff_mk2_prod contDiff_fst contDiff_snd)))
        rw [contDiff_intervalIntegral_deriv hG l 0 (y 0) (y 1)]
        have hint_eq : ∫ τ in (0 : ℝ)..y 0, iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1) =
            ∫ τ in (0 : ℝ)..(clamp2 (y 0)).1, iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1) := by
          have hc : Continuous (fun τ => iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1)) := by
            have heq : (fun τ => iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1)) =
                fun τ => partial2^[l] (fun z : R 2 => partial2 f (mk2 (z 0) (charPhi f hf hfd z))) (mk2 τ (y 1)) :=
              funext fun τ => iteratedDeriv_partial2_eq ((contDiff_partial2 hf).comp hE_cd) l τ (y 1)
            rw [heq]
            exact (contDiff_partial2_iter ((contDiff_partial2 hf).comp hE_cd) l).continuous.comp
              (continuous_pi fun idx => by fin_cases idx; exact continuous_id; exact continuous_const)
          by_cases hlo : y 0 < -2
          · rw [clamp2_of_le hlo.le, ← intervalIntegral.integral_add_adjacent_intervals (b := -2)
              (hc.intervalIntegrable 0 (-2)) (hc.intervalIntegrable (-2) (y 0))]
            have h0 : ∫ τ in (-2 : ℝ)..y 0, iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1) = 0 := by
              refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
              rw [uIcc_of_ge hlo.le] at hτ
              have hzero : (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) = fun _ => 0 :=
                funext fun s => partial2_eq_zero_of_supp hf hsupp (by rw [mk2_zero, abs_of_nonpos (by linarith [hτ.2])]; linarith [hτ.2])
              cases l <;> simp [hzero, iteratedDeriv_const]
            rw [h0, add_zero]
          · by_cases hhi : 2 < y 0
            · rw [clamp2_of_ge hhi.le, ← intervalIntegral.integral_add_adjacent_intervals (b := 2)
                (hc.intervalIntegrable 0 2) (hc.intervalIntegrable 2 (y 0))]
              have h0 : ∫ τ in (2 : ℝ)..y 0, iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1) = 0 := by
                refine (intervalIntegral.integral_congr fun τ hτ => ?_).trans intervalIntegral.integral_zero
                rw [uIcc_of_le hhi.le] at hτ
                have hzero : (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) = fun _ => 0 :=
                  funext fun s => partial2_eq_zero_of_supp hf hsupp (by rw [mk2_zero, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1])
                cases l <;> simp [hzero, iteratedDeriv_const]
              rw [h0, add_zero]
            · push Not at hlo hhi; rw [clamp2_of_mem ⟨hlo, hhi⟩]
        rw [hint_eq]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (clamp2 (y 0)).1)
          (C := Mc (A B) B * t ^ (l + 1 - k)) fun τ _ => by
            rw [Real.norm_eq_abs, iteratedDeriv_partial2_eq ((contDiff_partial2 hf).comp hE_cd) l τ (y 1)]
            exact (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
              norm_iteratedFDeriv_partial2_iter_le ((contDiff_partial2 hf).comp hE_cd) l 0 (mk2 τ (y 1))).trans
              (by simpa [hp1H] using hp1H_bd (mk2 τ (y 1)) l hl)
        rw [Real.norm_eq_abs, sub_zero] at hle
        have hc2 : |(clamp2 (y 0)).1| ≤ 2 := abs_le.mpr (clamp2 (y 0)).2
        have hMc_nn : 0 ≤ Mc (A B) B := zero_le_one.trans (hMc_one _ _ hA1 hB)
        have hCH_ge : 2 * Mc (A B) B ≤ CH0 B := le_max_right _ _
        calc |∫ τ in (0 : ℝ)..(clamp2 (y 0)).1, iteratedDeriv l (fun s => partial2 f (mk2 τ (charPhi f hf hfd (mk2 τ s)))) (y 1)|
            ≤ (Mc (A B) B * t ^ (l + 1 - k)) * |(clamp2 (y 0)).1| := hle
          _ ≤ (Mc (A B) B * t ^ (l + 1 - k)) * 2 := mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ = 2 * Mc (A B) B * t ^ (l + 1 - k) := by ring
          _ ≤ CH0 B * t ^ (l + 1 - k) := mul_le_mul_of_nonneg_right hCH_ge (pow_nonneg ht0 _)
      have hH_bd (j : ℕ) (hj : j ≤ r + 1) :
          ‖iteratedFDeriv ℝ j H x‖ ≤ CH B * t ^ (j - (k - 1)) := by
        have hgen : ∀ a : ℕ, ∀ l : ℕ, a + l ≤ r + 1 →
            ‖iteratedFDeriv ℝ a (partial2^[l] H) x‖ ≤ (2 ^ a * CH0 B) * t ^ (a + l + 1 - k) := by
          intro a
          induction a with
          | zero =>
            intro l hl; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
            simpa using hH_slice_bd l hl x
          | succ a iha =>
            intro l hl
            have hst := norm_iteratedFDeriv_of_partials (contDiff_partial2_iter hH_cd l) x a
            have h1 : ‖iteratedFDeriv ℝ a (partial1 (partial2^[l] H)) x‖ ≤ Mc (A B) B * t ^ (a + l + 1 - k) := by
              rw [partial1_partial2_iter_comm hH_cd l]
              exact (norm_iteratedFDeriv_partial2_iter_le (contDiff_partial1 hH_cd) l a x).trans
                (by simpa [Nat.add_assoc] using hp1H_bd x (a + l) (by omega))
            have h2 : ‖iteratedFDeriv ℝ a (partial2 (partial2^[l] H)) x‖ ≤ (2 ^ a * CH0 B) * t ^ (a + l + 2 - k) := by
              rw [← Function.iterate_succ_apply']
              exact (iha (l + 1) (by omega)).trans_eq (by congr 2; omega)
            have hCH0_ge : Mc (A B) B ≤ 2 ^ a * CH0 B := by
              have h1' : Mc (A B) B ≤ CH0 B := by
                have := le_max_right (1 : ℝ) (2 * Mc (A B) B)
                linarith [zero_le_one.trans (hMc_one _ _ hA1 hB)]
              exact h1'.trans (le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (one_le_pow₀ (by norm_num)))
            have h1' : ‖iteratedFDeriv ℝ a (partial1 (partial2^[l] H)) x‖ ≤ (2 ^ a * CH0 B) * t ^ (a + l + 2 - k) :=
              h1.trans (mul_le_mul hCH0_ge (pow_le_pow_right₀ ht (by omega)) (pow_nonneg ht0 _) (by positivity))
            calc ‖iteratedFDeriv ℝ (a + 1) (partial2^[l] H) x‖
                ≤ ‖iteratedFDeriv ℝ a (partial1 (partial2^[l] H)) x‖ + ‖iteratedFDeriv ℝ a (partial2 (partial2^[l] H)) x‖ := hst
              _ ≤ (2 ^ a * CH0 B) * t ^ (a + l + 2 - k) + (2 ^ a * CH0 B) * t ^ (a + l + 2 - k) := add_le_add h1' h2
              _ = (2 ^ (a + 1) * CH0 B) * t ^ (a + 1 + l + 1 - k) := by rw [pow_succ]; congr 1; ring; omega
        have hres := hgen j 0 (by simpa using hj)
        have hpow : (2 : ℝ) ^ j ≤ 2 ^ (r + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hCH0_nn : 0 ≤ CH0 B := zero_le_one.trans (le_max_left _ _)
        refine hres.trans ?_
        have heq_t : j + 0 + 1 - k = j - (k - 1) := by omega
        rw [heq_t]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hCH0_nn) (pow_nonneg ht0 _)
      have hCH1 : 1 ≤ CH B :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)
      have hp2_eq : partial2 (charPhi f hf hfd) = fun y => Real.exp (H y) :=
        funext fun y => partial2_charPhi hf hfd hsupp y
      have hp2_bd : ‖iteratedFDeriv ℝ (r + 1) (partial2 (charPhi f hf hfd)) x‖ ≤
          Me (CH B) * Real.exp (CH B) * t ^ (r + 2 - k) := by
        rw [hp2_eq]
        simpa [show r + 1 - (k - 1) = r + 2 - k by omega] using hMe hH_cd ht hCH1 hH_bd (r + 1) le_rfl
      have htot := hfd_step.trans (add_le_add hp1_bd hp2_bd)
      refine htot.trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _)

lemma charPsi_tame_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∃ M : ℝ → ℝ, (∀ B, 1 ≤ B → 1 ≤ M B) ∧
      ∀ {f : R 2 → ℝ} (hf : ContDiff ℝ ∞ f)
        (hf0 : ∀ x : R 2, |f x| ≤ 1 / 128)
        (hfd : ∀ x : R 2, |partial2 f x| ≤ 1 / 4)
        (hsupp : ∀ x : R 2, 7 / 4 ≤ |x 0| → f x = 0)
        {B t : ℝ}, 1 ≤ t → 1 ≤ B →
        (∀ x : R 2, ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        ∀ x : R 2, ∀ i, 1 ≤ i → i ≤ m →
          ‖iteratedFDeriv ℝ i (charPsi f hf hf0 hfd hsupp) x‖ ≤ M B * t ^ (i - k) := by
  induction m with
  | zero =>
    exact ⟨fun _ => 1, fun _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ i hi1 hi2 => by omega⟩
  | succ m ih =>
    obtain ⟨M₀, hM₀_one, hM₀⟩ := ih
    obtain ⟨MΦ, hMΦ_one, hMΦ⟩ := charPhi_tame_bound hk (m + 1)
    obtain ⟨Mc, hMc_one, hMc⟩ := tame_comp_tame_bound (F := R 2) (G := ℝ) hk m
    obtain ⟨Mi, hMi_one, hMi⟩ := inv_tame_bound (n := 2) m (k - 1)
    let A : ℝ → ℝ := fun B => 1 + M₀ B
    let Cp : ℝ → ℝ := fun B => Mc (A B) (MΦ B)
    let Ci : ℝ → ℝ := fun B => Mi (Real.exp (-(1 / 2 : ℝ))) (Cp B)
    let M : ℝ → ℝ := fun B => max (max 3 (M₀ B)) (2 ^ m * Cp B * Ci B + Ci B)
    refine ⟨M, fun B hB => (by norm_num : (1 : ℝ) ≤ 3).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun {f} hf hf0 hfd hsupp {B t} ht hB hfb x i hi1 hi2 => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hΦ := contDiff_charPhi hf hfd hsupp
    have hΨ := contDiff_charPsi hf hf0 hfd hsupp
    let Φ := charPhi f hf hfd
    let Ψ := charPsi f hf hf0 hfd hsupp
    let Fmap : R 2 → R 2 := fun y => mk2 (y 0) (Ψ y)
    have hF_cd : ContDiff ℝ ∞ Fmap := contDiff_mk2_prod (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : R 2 →L[ℝ] ℝ).contDiff hΨ
    have hp1_eq (y : R 2) : partial1 Ψ y = -partial1 Φ (Fmap y) * (partial2 Φ (Fmap y))⁻¹ := by
      have hcomp : (fun z : R 2 => Φ (Fmap z)) = fun z => z 1 :=
        funext fun z => charPhi_charPsi hf hf0 hfd hsupp z
      have h1 : HasDerivAt (fun r => Φ (Fmap (mk2 r (y 1)))) 0 (y 0) := by
        rw [show (fun r => Φ (Fmap (mk2 r (y 1)))) = fun _ => y 1 from funext fun r => by
          simpa [mk2_one] using congrFun hcomp (mk2 r (y 1))]
        exact hasDerivAt_const (y 0) (y 1)
      have h2 : HasDerivAt (fun r => Fmap (mk2 r (y 1))) (mk2 1 (partial1 Ψ y)) (y 0) :=
        hasDerivAt_mk2_fn (hasDerivAt_id (y 0)) (by
          rw [← mk2_eta y, partial1_slice_eq hΨ (y 0) (y 1)]
          exact ((hΨ.comp (contDiff_mk2_prod contDiff_id contDiff_const)).differentiable (by simp) (y 0)).hasDerivAt)
      have h3 := (hΦ.differentiable (by simp) (Fmap y)).hasFDerivAt.comp_hasDerivAt (y 0) (by simpa [mk2_eta] using h2)
      have heq := h3.unique (by simpa [mk2_eta] using h1)
      have hvec : mk2 1 (partial1 Ψ y) = mk2 1 0 + partial1 Ψ y • mk2 0 1 := by funext idx; fin_cases idx <;> simp [mk2]
      rw [hvec, map_add, map_smul, smul_eq_mul] at heq
      have hne : partial2 Φ (Fmap y) ≠ 0 := ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp _)).ne'
      change partial1 Φ (Fmap y) + partial1 Ψ y * partial2 Φ (Fmap y) = 0 at heq
      field_simp [hne]; linarith
    have hp2_eq (y : R 2) : partial2 Ψ y = (partial2 Φ (Fmap y))⁻¹ := by
      have hcomp : (fun z : R 2 => Φ (Fmap z)) = fun z => z 1 :=
        funext fun z => charPhi_charPsi hf hf0 hfd hsupp z
      have h1 : HasDerivAt (fun r => Φ (Fmap (mk2 (y 0) r))) 1 (y 1) := by
        rw [show (fun r => Φ (Fmap (mk2 (y 0) r))) = fun r => r from funext fun r => by
          simpa [mk2_one] using congrFun hcomp (mk2 (y 0) r)]
        exact hasDerivAt_id (y 1)
      have h2 : HasDerivAt (fun r => Fmap (mk2 (y 0) r)) (mk2 0 (partial2 Ψ y)) (y 1) :=
        hasDerivAt_mk2_fn (hasDerivAt_const (y 1) (y 0)) (by
          rw [← mk2_eta y, partial2_slice_eq hΨ (y 0) (y 1)]
          exact ((hΨ.comp (contDiff_mk2_prod contDiff_const contDiff_id)).differentiable (by simp) (y 1)).hasDerivAt)
      have h3 := (hΦ.differentiable (by simp) (Fmap y)).hasFDerivAt.comp_hasDerivAt (y 1) (by simpa [mk2_eta] using h2)
      have heq := h3.unique (by simpa [mk2_eta] using h1)
      have hvec : mk2 0 (partial2 Ψ y) = partial2 Ψ y • mk2 0 1 := by funext idx; fin_cases idx <;> simp [mk2]
      rw [hvec, map_smul, smul_eq_mul] at heq
      have hne : partial2 Φ (Fmap y) ≠ 0 := ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp _)).ne'
      change partial2 Ψ y * partial2 Φ (Fmap y) = 1 at heq
      field_simp [hne]; linarith
    by_cases him : i ≤ m
    · exact (hM₀ hf hf0 hfd hsupp ht hB (fun y j hj => hfb y j (by omega)) x i hi1 him).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (pow_nonneg ht0 _))
    have hieq : i = m + 1 := by omega
    subst hieq
    cases m with
    | zero =>
      have hfd1 := norm_iteratedFDeriv_of_partials hΨ x 0
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hfd1
      have hlow : Real.exp (-(1 / 2 : ℝ)) ≤ partial2 Φ (Fmap x) := partial2_charPhi_ge hf hfd hsupp _
      have he_inv : (Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 2 := by
        rw [← Real.exp_neg, neg_neg]
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at h1
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
        rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hm; linarith
      have hinv_le : |(partial2 Φ (Fmap x))⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr ((Real.exp_pos _).trans_le hlow))]
        exact (inv_anti₀ (Real.exp_pos _) hlow).trans he_inv
      have h1 : |partial1 Ψ x| ≤ 1 := by
        rw [hp1_eq x, abs_mul, abs_neg, partial1_charPhi hf hfd hsupp]
        have := hf0 (mk2 (Fmap x 0) (Φ (Fmap x)))
        nlinarith [abs_nonneg (f (mk2 (Fmap x 0) (Φ (Fmap x))))]
      have h2 : |partial2 Ψ x| ≤ 2 := by rw [hp2_eq x]; exact hinv_le
      have h3 : (3 : ℝ) ≤ M B := (le_max_left _ _).trans (le_max_left _ _)
      have ht1 : (1 : ℝ) ≤ t ^ (0 + 1 - k) := one_le_pow₀ ht
      nlinarith
    | succ r =>
      have hA1 : 1 ≤ A B := by dsimp [A]; linarith [hM₀_one B hB]
      have hF_bd (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ r + 1) :
          ‖iteratedFDeriv ℝ j Fmap x‖ ≤ A B * t ^ (j - k) := by
        let L0 : R 2 →L[ℝ] R 2 := ContinuousLinearMap.pi fun idx => if idx = 0 then ContinuousLinearMap.proj (0 : Fin 2) else 0
        let L1 : ℝ →L[ℝ] R 2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (mk2 0 1)
        have hF_eq : Fmap = (L0 : R 2 → R 2) + (L1 ∘ Ψ) := by
          funext z; funext idx; fin_cases idx <;> simp [Fmap, L0, L1, mk2]
        rw [hF_eq, iteratedFDeriv_add_apply (L0.contDiff.contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
          ((L1.contDiff.comp hΨ).contDiffAt.of_le (by simp : (j : ℕ∞ω) ≤ ∞))]
        have hL0_bd : ‖iteratedFDeriv ℝ j (L0 : R 2 → R 2) x‖ ≤ if j = 1 then 1 else 0 := by
          cases j with
          | zero => omega
          | succ j' => cases j' with
            | zero =>
              simp only [↓reduceIte]; rw [norm_iteratedFDeriv_one, L0.hasFDerivAt.fderiv]
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun idx => by
                  fin_cases idx <;> simp [L0, norm_le_pi_norm v 0]
            | succ j'' =>
              simp only [show j'' + 1 + 1 ≠ 1 by omega, ↓reduceIte, ← norm_iteratedFDeriv_fderiv,
                show fderiv ℝ (L0 : R 2 → R 2) = fun _ => L0 from funext fun _ => L0.hasFDerivAt.fderiv,
                iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'')]
              simp
        have hL1 : ‖L1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ρ => by
          rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg ρ)).mpr fun idx => by fin_cases idx <;> simp [L1, mk2]
        have hL1_bd : ‖iteratedFDeriv ℝ j (L1 ∘ Ψ) x‖ ≤ M₀ B * t ^ (j - k) :=
          (L1.norm_iteratedFDeriv_comp_left hΨ.contDiffAt (by simp)).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hL1).trans
              (hM₀ hf hf0 hfd hsupp ht hB (fun z a ha => hfb z a (by omega)) x j hj1 hj2))
        refine (norm_add_le _ _).trans ?_
        by_cases hj1' : j = 1
        · subst hj1'
          rw [if_pos rfl] at hL0_bd
          have ht1 : (1 : ℝ) ≤ t ^ (1 - k) := one_le_pow₀ ht
          dsimp [A]; nlinarith [ht1]
        · rw [ite_eq_right hj1'] at hL0_bd
          dsimp [A]; nlinarith [pow_nonneg ht0 (j - k)]
      have hfd_step := norm_iteratedFDeriv_of_partials hΨ x (r + 1)
      have hΦp1_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j (partial1 Φ) (Fmap x)‖ ≤ MΦ B * t ^ (j + 1 - k) :=
        fun j hj => (norm_iteratedFDeriv_partial_le hΦ (mk2 1 0) (norm_mk2_le_one 1 0 (by norm_num) (by norm_num)) _ j).trans
          (hMΦ hf hf0 hfd hsupp ht hB hfb (Fmap x) (j + 1) (by omega) (by omega))
      have hΦp2_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j (partial2 Φ) (Fmap x)‖ ≤ MΦ B * t ^ (j + 1 - k) :=
        fun j hj => (norm_iteratedFDeriv_partial_le hΦ (mk2 0 1) (norm_mk2_le_one 0 1 (by norm_num) (by norm_num)) _ j).trans
          (hMΦ hf hf0 hfd hsupp ht hB hfb (Fmap x) (j + 1) (by omega) (by omega))
      have hg1_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j (partial1 Φ ∘ Fmap) x‖ ≤ Cp B * t ^ (j - (k - 1)) :=
        fun j hj => by
          simpa [Cp, show j + 1 - k = j - (k - 1) by omega] using
            hMc 1 hF_cd (contDiff_partial1 hΦ) ht hA1 (hMΦ_one B hB) hF_bd hΦp1_bd j hj
      have hg2_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j (partial2 Φ ∘ Fmap) x‖ ≤ Cp B * t ^ (j - (k - 1)) :=
        fun j hj => by
          simpa [Cp, show j + 1 - k = j - (k - 1) by omega] using
            hMc 1 hF_cd (contDiff_partial2 hΦ) ht hA1 (hMΦ_one B hB) hF_bd hΦp2_bd j hj
      have hCp1 : 1 ≤ Cp B := hMc_one _ _ hA1 (hMΦ_one B hB)
      have hinv_bd : ∀ j ≤ r + 1, ‖iteratedFDeriv ℝ j (fun y => (partial2 Φ (Fmap y))⁻¹) x‖ ≤ Ci B * t ^ (j - (k - 1)) :=
        fun j hj => hMi ((contDiff_partial2 hΦ).comp hF_cd) (Real.exp_pos _)
          ((partial2_charPhi_ge hf hfd hsupp _).trans (le_abs_self _)) ht hCp1 hg2_bd j hj
      have hp2_bd : ‖iteratedFDeriv ℝ (r + 1) (partial2 Ψ) x‖ ≤ Ci B * t ^ (r + 2 - k) := by
        rw [show partial2 Ψ = fun y => (partial2 Φ (Fmap y))⁻¹ from funext hp2_eq]
        simpa [show r + 1 - (k - 1) = r + 2 - k by omega] using hinv_bd (r + 1) le_rfl
      have hp1_bd : ‖iteratedFDeriv ℝ (r + 1) (partial1 Ψ) x‖ ≤ (2 ^ (r + 1) * Cp B * Ci B) * t ^ (r + 2 - k) := by
        have heq : partial1 Ψ = -(fun y => (partial1 Φ ∘ Fmap) y * (partial2 Φ (Fmap y))⁻¹) :=
          funext fun y => by simp [hp1_eq y]
        rw [heq, iteratedFDeriv_neg_apply, norm_neg]
        simpa [show r + 1 - (k - 1) = r + 2 - k by omega] using
          mul_tame_bound ((contDiff_partial1 hΦ).comp hF_cd)
            (((contDiff_partial2 hΦ).comp hF_cd).inv fun y => ((Real.exp_pos _).trans_le (partial2_charPhi_ge hf hfd hsupp _)).ne')
            ht hg1_bd hinv_bd (r + 1) le_rfl
      have htot := hfd_step.trans (add_le_add hp1_bd hp2_bd)
      refine htot.trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht0 _)

end Gromov.EqualMetrics.CharFlow
end
