module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Metric Set Topology MeasureTheory

namespace Gromov.EqualMetrics.SmoothOde

private lemma ftaylor_const_smul {n : ℕ∞ω} {f : ℝ → ℝ} {p : ℝ → FormalMultilinearSeries ℝ ℝ ℝ}
    {S : Set ℝ} (h : HasFTaylorSeriesUpToOn n f p S) (c : ℝ) :
    HasFTaylorSeriesUpToOn n (fun y => c * f y) (fun y j => c • p y j) S where
  zero_eq x hx := by simp [← h.zero_eq x hx]
  fderivWithin i hi x hx := by
    have hd := (h.fderivWithin i hi x hx).const_smul c
    refine hd.congr_fderiv ?_
    ext; simp
  cont i hi := (h.cont i hi).const_smul c

lemma contDiff_integral_Ioc_weighted {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) 1))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s x) := by
  have hp_joint (k : ℕ) : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (g q.1) q.2) := by
    have hfst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (Function.uncurry g) q) :=
      hg.iteratedFDeriv_right (by simp)
    let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    have hcomp_eq (q : ℝ × ℝ) : iteratedFDeriv ℝ k (g q.1) q.2 =
        (iteratedFDeriv ℝ k (Function.uncurry g) q).compContinuousLinearMap (fun _ => inrL) := by
      have hiter : ∀ m : ℕ, ∀ x : ℝ,
          iteratedFDeriv ℝ m (fun y : ℝ => Function.uncurry g (q.1, y)) x =
            (iteratedFDeriv ℝ m (Function.uncurry g) (q.1, x)).compContinuousLinearMap (fun _ => inrL) := by
        intro m
        induction m with
        | zero => intro x; ext; simp [Function.uncurry]
        | succ m ih =>
          intro x
          have h1 : HasFDerivAt (fun y : ℝ => (q.1, y)) inrL x :=
            (hasFDerivAt_const q.1 x).prodMk (hasFDerivAt_id x)
          have h2 : HasFDerivAt (iteratedFDeriv ℝ m (Function.uncurry g))
              (fderiv ℝ (iteratedFDeriv ℝ m (Function.uncurry g)) (q.1, x)) (q.1, x) :=
            ((hg.iteratedFDeriv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) _).hasFDerivAt
          have hd := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)).hasFDerivAt.comp x (h2.comp x h1)
          have hfun : iteratedFDeriv ℝ m (fun y : ℝ => Function.uncurry g (q.1, y)) =
              (⇑(ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)) ∘
                iteratedFDeriv ℝ m (Function.uncurry g) ∘ Prod.mk q.1) :=
            funext ih
          ext
          rw [iteratedFDeriv_succ_apply_left, hfun, hd.fderiv]
          simp only [ContinuousLinearMap.comp_apply,
            ContinuousMultilinearMap.compContinuousLinearMapL_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply,
            iteratedFDeriv_succ_apply_left]
          rfl
      exact hiter k q.2
    rw [show (fun q : ℝ × ℝ => iteratedFDeriv ℝ k (g q.1) q.2) =
        fun q : ℝ × ℝ => (iteratedFDeriv ℝ k (Function.uncurry g) q).compContinuousLinearMap (fun _ => inrL) from
      funext hcomp_eq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => inrL)).continuous.comp hfst.continuous
  have hle (n : ℕ) : ContDiff ℝ n (fun x : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s x) := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let S : Set ℝ := ball x₀ 1
    let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ closedBall x₀ 1
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ 1)
    have hbd_ex (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ k (g s) x‖ ≤ M := by
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hp_joint k).continuousOn
      exact ⟨max 0 M, le_max_left _ _, fun s hs x hx =>
        (hM (s, x) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hx⟩).trans (le_max_right _ _)⟩
    choose M _ hM using hbd_ex
    have htay : HasFTaylorSeriesUpToOn n
        (fun x : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s x)
        (fun x k => ∫ s in Ioc (0 : ℝ) 1, w s • iteratedFDeriv ℝ k (g s) x) S := by
      refine hasFTaylorSeriesUpToOn_integral_of_le_bound
        (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (F := fun x s => w s * g s x)
        (p := fun x s k => w s • iteratedFDeriv ℝ k (g s) x)
        (bound := fun k s => ‖w s‖ * M k)
        isOpen_ball ?_ ?_ ?_ ?_
      · intro x _ k _
        exact hw_meas.smul ((hp_joint k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs x hx k _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM k s hs x hx) (norm_nonneg _)
      · intro k _; exact hw_int.norm.mul_const (M k)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        have hgs : ContDiff ℝ ∞ (g s) := hg.comp (contDiff_const.prodMk contDiff_id)
        have hts : HasFTaylorSeriesUpToOn n (g s) (fun y j => iteratedFDeriv ℝ j (g s) y) S := by
          have h0 := ((hgs.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono (subset_univ S)
          rw [ftaylorSeriesWithin_univ] at h0
          exact h0
        exact ftaylor_const_smul hts (w s)
    exact htay.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  exact contDiff_infty.mpr hle

lemma norm_iteratedFDeriv_integral_Ioc_weighted_le {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {k : ℕ} {x M : ℝ}
    (hw_nn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ w s)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) 1))
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hbd : ∀ s ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (g s) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s y) x‖ ≤
      M * ∫ s in Ioc (0 : ℝ) 1, w s := by
  let S : Set ℝ := ball x 1
  let inrL : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hp_joint (j : ℕ) : Continuous (fun q : ℝ × ℝ => iteratedFDeriv ℝ j (g q.1) q.2) := by
    have hfst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => iteratedFDeriv ℝ j (Function.uncurry g) q) :=
      hg.iteratedFDeriv_right (by simp)
    have hcomp_eq (q : ℝ × ℝ) : iteratedFDeriv ℝ j (g q.1) q.2 =
        (iteratedFDeriv ℝ j (Function.uncurry g) q).compContinuousLinearMap (fun _ => inrL) := by
      have hiter : ∀ m : ℕ, ∀ y : ℝ,
          iteratedFDeriv ℝ m (fun z : ℝ => Function.uncurry g (q.1, z)) y =
            (iteratedFDeriv ℝ m (Function.uncurry g) (q.1, y)).compContinuousLinearMap (fun _ => inrL) := by
        intro m
        induction m with
        | zero => intro y; ext; simp [Function.uncurry]
        | succ m ih =>
          intro y
          have h1 : HasFDerivAt (fun z : ℝ => (q.1, z)) inrL y :=
            (hasFDerivAt_const q.1 y).prodMk (hasFDerivAt_id y)
          have h2 : HasFDerivAt (iteratedFDeriv ℝ m (Function.uncurry g))
              (fderiv ℝ (iteratedFDeriv ℝ m (Function.uncurry g)) (q.1, y)) (q.1, y) :=
            ((hg.iteratedFDeriv_right (by simp) : ContDiff ℝ ∞ _).differentiable (by simp) _).hasFDerivAt
          have hd := (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)).hasFDerivAt.comp y (h2.comp y h1)
          have hfun : iteratedFDeriv ℝ m (fun z : ℝ => Function.uncurry g (q.1, z)) =
              (⇑(ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin m => inrL)) ∘
                iteratedFDeriv ℝ m (Function.uncurry g) ∘ Prod.mk q.1) :=
            funext ih
          ext
          rw [iteratedFDeriv_succ_apply_left, hfun, hd.fderiv]
          simp only [ContinuousLinearMap.comp_apply,
            ContinuousMultilinearMap.compContinuousLinearMapL_apply,
            ContinuousMultilinearMap.compContinuousLinearMap_apply,
            iteratedFDeriv_succ_apply_left]
          rfl
      exact hiter j q.2
    rw [show (fun q : ℝ × ℝ => iteratedFDeriv ℝ j (g q.1) q.2) =
        fun q : ℝ × ℝ => (iteratedFDeriv ℝ j (Function.uncurry g) q).compContinuousLinearMap (fun _ => inrL) from
      funext hcomp_eq]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => inrL)).continuous.comp hfst.continuous
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ closedBall x 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x 1)
  have hbd_ex (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ j (g s) y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hp_joint j).continuousOn
    exact ⟨max 0 B, le_max_left _ _, fun s hs y hy =>
      (hB (s, y) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hy⟩).trans (le_max_right _ _)⟩
  choose B _ hB using hbd_ex
  have htay : HasFTaylorSeriesUpToOn k
      (fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s y)
      (fun y j => ∫ s in Ioc (0 : ℝ) 1, w s • iteratedFDeriv ℝ j (g s) y) S := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun y s => w s * g s y)
      (p := fun y s j => w s • iteratedFDeriv ℝ j (g s) y)
      (bound := fun j s => ‖w s‖ * B j)
      isOpen_ball ?_ ?_ ?_ ?_
    · intro y _ j _
      exact hw_meas.smul ((hp_joint j).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy j _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB j s hs y hy) (norm_nonneg _)
    · intro j _; exact hw_int.norm.mul_const (B j)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      have hgs : ContDiff ℝ ∞ (g s) := hg.comp (contDiff_const.prodMk contDiff_id)
      have hts : HasFTaylorSeriesUpToOn k (g s) (fun y j => iteratedFDeriv ℝ j (g s) y) S := by
        have h0 := ((hgs.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).contDiffOn.ftaylorSeriesWithin uniqueDiffOn_univ).mono (subset_univ S)
        rw [ftaylorSeriesWithin_univ] at h0
        exact h0
      exact ftaylor_const_smul hts (w s)
  have heq : iteratedFDeriv ℝ k (fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s y) x =
      ∫ s in Ioc (0 : ℝ) 1, w s • iteratedFDeriv ℝ k (g s) x := by
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball (mem_ball_self zero_lt_one)]
    exact (htay.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl isOpen_ball.uniqueDiffOn (mem_ball_self zero_lt_one)).symm
  have hint_norm : IntegrableOn (fun s => ‖w s • iteratedFDeriv ℝ k (g s) x‖) (Ioc (0 : ℝ) 1) :=
    ((hw_int.norm.mul_const (B k)).mono'
      (hw_meas.smul ((hp_joint k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          change ‖w s • iteratedFDeriv ℝ k (g s) x‖ ≤ ‖w s‖ * B k
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hB k s hs x (mem_ball_self zero_lt_one)) (norm_nonneg _))).norm
  rw [heq]
  calc ‖∫ s in Ioc (0 : ℝ) 1, w s • iteratedFDeriv ℝ k (g s) x‖
      ≤ ∫ s in Ioc (0 : ℝ) 1, ‖w s • iteratedFDeriv ℝ k (g s) x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioc (0 : ℝ) 1, w s * M := by
        refine setIntegral_mono_on hint_norm (hw_int.mul_const M) measurableSet_Ioc fun s hs => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nn s hs)]
        exact mul_le_mul_of_nonneg_left (hbd s hs) (hw_nn s hs)
    _ = M * ∫ s in Ioc (0 : ℝ) 1, w s := by rw [integral_mul_const, mul_comm]

lemma hasDerivAt_integral_Ioc_weighted {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {x : ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioc (0 : ℝ) 1)))
    (hw_int : IntegrableOn w (Ioc (0 : ℝ) 1))
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    HasDerivAt (fun y : ℝ => ∫ s in Ioc (0 : ℝ) 1, w s * g s y)
      (∫ s in Ioc (0 : ℝ) 1, w s * deriv (g s) x) x := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ closedBall x 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x 1)
  have hdg : Continuous (fun q : ℝ × ℝ => deriv (g q.1) q.2) := by
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry g) q (0, 1)) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    refine h1.continuous.congr fun q => ?_
    have hd1 : HasFDerivAt (fun y : ℝ => (q.1, y)) ((ContinuousLinearMap.inr ℝ ℝ ℝ)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hd2 := (hg.differentiable (by simp) q).hasFDerivAt.comp q.2 hd1
    have hhd : HasDerivAt (g q.1) (fderiv ℝ (Function.uncurry g) q (0, 1)) q.2 := by
      convert hd2.hasDerivAt <;> rfl
    exact hhd.deriv.symm
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hdg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball x 1)
    (F := fun y s => w s * g s y) (F' := fun y s => w s * deriv (g s) y)
    (bound := fun s => ‖w s‖ * max 0 M1) (ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y =>
      hw_meas.mul (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · refine (hw_int.norm.mul_const (max 0 M0)).mono'
      (hw_meas.mul (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((hM0 (s, x) ⟨Ioc_subset_Icc_self hs, mem_closedBall_self zero_le_one⟩).trans (le_max_right _ _))
      (norm_nonneg _)
  · exact hw_meas.mul (hdg.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((hM1 (s, y) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hy⟩).trans (le_max_right _ _))
      (norm_nonneg _)
  · exact hw_int.norm.mul_const (max 0 M1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _ y _
    exact ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasDerivAt.const_mul (w s)

def singP (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * ∫ σ in Ioc (0 : ℝ) 1, ∫ τ in Ioc (0 : ℝ) 1, deriv β (σ * τ * t)

def singH (β G : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc (0 : ℝ) 1, (1 - τ) * deriv (deriv (fun u => Real.exp (singP β u) * G u)) (τ * t)

def singU (β G : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, s ^ (β 0 + 1) * singH β G (s * t)

def singW (β G : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-singP β t) * singU β G t

lemma contDiff_singP {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (singP β) := by
  have hdβ : ContDiff ℝ ∞ (deriv β) := hβ.deriv'
  have hinner : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∫ τ in Ioc (0 : ℝ) 1, deriv β (q.1 * τ * q.2)) :=
    (hdβ.comp (contDiff_fst.fst.mul contDiff_snd |>.mul contDiff_fst.snd)).parametric_integral
      isCompact_Icc Ioc_subset_Icc_self (by simp [Real.volume_Ioc])
  have houter : ContDiff ℝ ∞ (fun t : ℝ => ∫ σ in Ioc (0 : ℝ) 1, ∫ τ in Ioc (0 : ℝ) 1, deriv β (σ * τ * t)) :=
    (hinner.comp (contDiff_snd.prodMk contDiff_fst)).parametric_integral
      isCompact_Icc Ioc_subset_Icc_self (by simp [Real.volume_Ioc])
  exact contDiff_id.mul houter

lemma mul_deriv_singP {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (t : ℝ) :
    t * deriv (singP β) t = β t - β 0 := by
  have hdβ : Continuous (deriv β) := (hβ.deriv' : ContDiff ℝ ∞ (deriv β)).continuous
  have hinner_eq (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
      x * ∫ τ in Ioc (0 : ℝ) 1, deriv β (σ * τ * x) = (β (σ * x) - β 0) / σ := by
    have hftc : ∫ τ in (0 : ℝ)..1, (σ * x) * deriv β (τ * (σ * x)) = β (1 * (σ * x)) - β (0 * (σ * x)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => β (τ * (σ * x)))
        (fun τ _ => ((hβ.differentiable (by simp) _).hasDerivAt.comp τ ((hasDerivAt_id τ).mul_const (σ * x))).congr_deriv (by simp only [id_eq]; ring))
        ((continuous_const.mul (hdβ.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hftc
    have heq_i : ∫ τ in Ioc (0 : ℝ) 1, deriv β (τ * (σ * x)) = ∫ τ in Ioc (0 : ℝ) 1, deriv β (σ * τ * x) :=
      setIntegral_congr_fun measurableSet_Ioc fun τ _ => by congr 1; ring
    rw [heq_i] at hftc
    rw [eq_div_iff hσ.ne']; linarith
  have hsp_eq (x : ℝ) : singP β x = ∫ σ in Ioc (0 : ℝ) 1, (β (σ * x) - β 0) / σ := by
    dsimp [singP]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun σ hσ => hinner_eq x hσ.1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|t| + 1)) (b := |t| + 1)).exists_bound_of_continuousOn hdβ.continuousOn
  have hM_nn : 0 ≤ max 0 M := le_max_left _ _
  have hM_bd (u : ℝ) (hu : |u| ≤ |t| + 1) : ‖deriv β u‖ ≤ max 0 M :=
    (hM u (abs_le.mp hu)).trans (le_max_right _ _)
  have hd : HasDerivAt (fun x : ℝ => ∫ σ in Ioc (0 : ℝ) 1, (β (σ * x) - β 0) / σ)
      (∫ σ in Ioc (0 : ℝ) 1, deriv β (σ * t)) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun x σ => (β (σ * x) - β 0) / σ) (F' := fun x σ => deriv β (σ * x))
      (s := ball t 1) (bound := fun _ => max 0 M) (ball_mem_nhds t zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
    · exact Eventually.of_forall fun x =>
        (((hβ.continuous.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn.div
          continuousOn_id (fun σ (hσ : σ ∈ Ioc (0 : ℝ) 1) => hσ.1.ne')).aestronglyMeasurable measurableSet_Ioc
    · have hmeas : AEStronglyMeasurable (fun σ : ℝ => (β (σ * t) - β 0) / σ) (volume.restrict (Ioc 0 1)) :=
        (((hβ.continuous.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousOn.div
          continuousOn_id (fun σ (hσ : σ ∈ Ioc (0 : ℝ) 1) => hσ.1.ne')).aestronglyMeasurable measurableSet_Ioc
      refine (integrable_const (max 0 M * |t|)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (s := Icc (-(|t| + 1)) (|t| + 1)) (f := β) (C := max 0 M)
        (x := 0) (y := σ * t)
        (fun u _ => hβ.differentiable (by simp) u)
        (fun u hu => hM_bd u (abs_le.mpr hu))
        (convex_Icc _ _)
        ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
        (abs_le.mp (by rw [abs_mul, abs_of_pos hσ.1]; nlinarith [hσ.2, abs_nonneg t]))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hσ.1, div_le_iff₀ hσ.1]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_mul, abs_of_pos hσ.1] at hmv
      linarith
    · exact (hdβ.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ x hx
      have hx1 : |x| ≤ |t| + 1 := by
        have := mem_ball.mp hx; rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub x t]
      exact hM_bd (σ * x) (by rw [abs_mul, abs_of_pos hσ.1]; nlinarith [hσ.2, abs_nonneg x])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ x _
      exact ((((hβ.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul σ)).sub_const (β 0)).div_const σ).congr_deriv (by simp only [id_eq]; field_simp [hσ.1.ne'])
  rw [show singP β = fun x => ∫ σ in Ioc (0 : ℝ) 1, (β (σ * x) - β 0) / σ from funext hsp_eq, hd.deriv]
  have hftc : ∫ σ in (0 : ℝ)..1, t * deriv β (σ * t) = β (1 * t) - β (0 * t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ => β (σ * t))
      (fun σ _ => ((hβ.differentiable (by simp) _).hasDerivAt.comp σ ((hasDerivAt_id σ).mul_const t)).congr_deriv (by simp only [id_eq]; ring))
      ((continuous_const.mul (hdβ.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hftc
  exact hftc

lemma taylor_two_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0) (t : ℝ) :
    t ^ 2 * ∫ τ in Ioc (0 : ℝ) 1, (1 - τ) * deriv (deriv f) (τ * t) = f t := by
  have hdf : ContDiff ℝ ∞ (deriv f) := hf.deriv'
  have hd2f : Continuous (deriv (deriv f)) := (hdf.deriv' : ContDiff ℝ ∞ (deriv (deriv f))).continuous
  let g : ℝ → ℝ := fun τ => f (τ * t) + (1 - τ) * t * deriv f (τ * t)
  have hdg (τ : ℝ) : HasDerivAt g ((1 - τ) * t ^ 2 * deriv (deriv f) (τ * t)) τ := by
    have h1 := (hf.differentiable (by simp) (τ * t)).hasDerivAt.comp τ ((hasDerivAt_id τ).mul_const t)
    have h2a : HasDerivAt (fun s : ℝ => (1 - s) * t) (-t) τ :=
      (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).mul_const t).congr_deriv (by ring)
    have h2b := (hdf.differentiable (by simp) (τ * t)).hasDerivAt.comp τ ((hasDerivAt_id τ).mul_const t)
    exact (h1.add (h2a.mul h2b)).congr_deriv (by simp only [Function.comp_def, id_eq]; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun τ _ => hdg τ)
    (((continuous_const.sub continuous_id).mul continuous_const).mul
      (hd2f.comp (continuous_id.mul continuous_const)) |>.intervalIntegrable _ _)
  have hg1 : g 1 = f t := by simp [g]
  have hg0 : g 0 = 0 := by simp [g, hf0, hd0]
  rw [hg1, hg0, sub_zero, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hftc
  rw [← hftc, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring

lemma contDiff_singH {β G : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (singH β G) := by
  have hf : ContDiff ℝ ∞ (fun u => Real.exp (singP β u) * G u) :=
    (Real.contDiff_exp.comp (contDiff_singP hβ)).mul hG
  have hd2 : ContDiff ℝ ∞ (deriv (deriv (fun u => Real.exp (singP β u) * G u))) := hf.deriv'.deriv'
  exact contDiff_integral_Ioc_weighted (w := fun τ => 1 - τ) (g := fun τ t => deriv (deriv _) (τ * t))
    (continuous_const.sub continuous_id).aestronglyMeasurable
    ((continuous_const.sub continuous_id).integrableOn_Ioc)
    (hd2.comp (contDiff_fst.mul contDiff_snd))

lemma contDiff_singU {β G : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hα : -1 < β 0 + 1) : ContDiff ℝ ∞ (singU β G) := by
  have hH := contDiff_singH hβ hG
  have hw_meas : AEStronglyMeasurable (fun s : ℝ => s ^ (β 0 + 1)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (continuousOn_id.rpow_const (s := Ioc (0 : ℝ) 1) fun s hs => Or.inl hs.1.ne').aestronglyMeasurable measurableSet_Ioc
  have hw_int : IntegrableOn (fun s : ℝ => s ^ (β 0 + 1)) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  exact (contDiff_id.pow 2).mul
    (contDiff_integral_Ioc_weighted hw_meas hw_int (hH.comp (contDiff_fst.mul contDiff_snd)))

lemma contDiff_singW {β G : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hα : -1 < β 0 + 1) : ContDiff ℝ ∞ (singW β G) :=
  (Real.contDiff_exp.comp (contDiff_singP hβ).neg).mul (contDiff_singU hβ hG hα)

lemma singW_eq {β G : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hα : -1 < β 0 + 1) (hG0 : G 0 = 0) (hdG0 : deriv G 0 = 0) (t : ℝ) :
    t * deriv (singW β G) t + β t * singW β G t = G t := by
  have hP := contDiff_singP hβ
  have hH := contDiff_singH hβ hG
  let α : ℝ := β 0 + 1
  have hα_pos : 0 < α + 1 := by linarith
  have hw_meas : AEStronglyMeasurable (fun s : ℝ => s ^ α) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (continuousOn_id.rpow_const (s := Ioc (0 : ℝ) 1) fun s hs => Or.inl hs.1.ne').aestronglyMeasurable measurableSet_Ioc
  have hw_int : IntegrableOn (fun s : ℝ => s ^ α) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  let I : ℝ → ℝ := fun x => ∫ s in Ioc (0 : ℝ) 1, s ^ α * singH β G (s * x)
  have hI_d : HasDerivAt I (∫ s in Ioc (0 : ℝ) 1, s ^ α * (s * deriv (singH β G) (s * t))) t := by
    have h := hasDerivAt_integral_Ioc_weighted (w := fun s => s ^ α) (g := fun s x => singH β G (s * x))
      hw_meas hw_int (hH.comp (contDiff_fst.mul contDiff_snd)) (x := t)
    refine h.congr_deriv (setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_)
    have hd_s : HasDerivAt (fun x => singH β G (s * x)) (s * deriv (singH β G) (s * t)) t :=
      ((hH.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).const_mul s)).congr_deriv (by simp only [id_eq]; ring)
    rw [hd_s.deriv]
  have hU_d : HasDerivAt (singU β G) (2 * t * I t + t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, s ^ α * (s * deriv (singH β G) (s * t))) t :=
    (((hasDerivAt_pow 2 t).mul hI_d).congr_deriv (by ring))
  have hI_int : IntegrableOn (fun s : ℝ => s ^ α * singH β G (s * t)) (Ioc (0 : ℝ) 1) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hH.continuous.continuousOn
    refine (hw_int.norm.mul_const (max 0 M)).mono'
      (hw_meas.mul (hH.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul]
    have hsb : |s * t| ≤ |t| := by rw [abs_mul, abs_of_pos hs.1]; nlinarith [hs.2, abs_nonneg t]
    exact mul_le_mul_of_nonneg_left ((hM _ (abs_le.mp hsb)).trans (le_max_right _ _)) (norm_nonneg _)
  have hdH : ContDiff ℝ ∞ (deriv (singH β G)) := hH.deriv'
  have hI'_int : IntegrableOn (fun s : ℝ => s ^ α * (s * deriv (singH β G) (s * t))) (Ioc (0 : ℝ) 1) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_bound_of_continuousOn hdH.continuous.continuousOn
    refine (hw_int.norm.mul_const (max 0 M)).mono'
      (hw_meas.mul (continuous_id.mul (hdH.continuous.comp (continuous_id.mul continuous_const))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hs.1.le]
    have hsb : |s * t| ≤ |t| := by rw [abs_mul, abs_of_pos hs.1]; nlinarith [hs.2, abs_nonneg t]
    have h1 : s * ‖deriv (singH β G) (s * t)‖ ≤ max 0 M := by
      calc s * ‖deriv (singH β G) (s * t)‖
          ≤ 1 * max 0 M := mul_le_mul hs.2 ((hM _ (abs_le.mp hsb)).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one
        _ = max 0 M := one_mul _
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hU_eq : t * deriv (singU β G) t + β 0 * singU β G t = t ^ 2 * singH β G t := by
    rw [hU_d.deriv]
    have hcomb : (β 0 + 2) * I t + t * ∫ s in Ioc (0 : ℝ) 1, s ^ α * (s * deriv (singH β G) (s * t)) =
        ∫ s in Ioc (0 : ℝ) 1, (α + 1) * s ^ α * singH β G (s * t) + s ^ (α + 1) * (t * deriv (singH β G) (s * t)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hI_int.const_mul (β 0 + 2)) (hI'_int.const_mul t)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      dsimp [α]; simp only [Real.rpow_add hs.1, Real.rpow_one]; ring
    have hftc : ∫ s in Ioc (0 : ℝ) 1, ((α + 1) * s ^ α * singH β G (s * t) +
        s ^ (α + 1) * (t * deriv (singH β G) (s * t))) = singH β G t := by
      let φ : ℝ → ℝ := fun s => s ^ (α + 1) * singH β G (s * t)
      have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
        (continuousOn_id.rpow_const fun _ _ => Or.inr hα_pos.le).mul
          (hH.continuous.comp (continuous_id.mul continuous_const)).continuousOn
      have hφ_d (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
          HasDerivAt φ ((α + 1) * s ^ α * singH β G (s * t) + s ^ (α + 1) * (t * deriv (singH β G) (s * t))) s := by
        have h1 : HasDerivAt (fun u : ℝ => u ^ (α + 1)) ((α + 1) * s ^ α) s := by
          simpa using Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := α + 1)
        have h2 : HasDerivAt (fun u : ℝ => singH β G (u * t)) (t * deriv (singH β G) (s * t)) s :=
          ((hH.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).mul_const t)).congr_deriv (by simp only [id_eq]; ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hInt : IntervalIntegrable (fun s => (α + 1) * s ^ α * singH β G (s * t) +
          s ^ (α + 1) * (t * deriv (singH β G) (s * t))) volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
        have h1 : IntegrableOn (fun s => (α + 1) * (s ^ α * singH β G (s * t))) (Ioc 0 1) := hI_int.const_mul _
        have h2 : IntegrableOn (fun s => t * (s ^ α * (s * deriv (singH β G) (s * t)))) (Ioc 0 1) := hI'_int.const_mul _
        exact (h1.add h2).congr_fun (fun s hs => by dsimp only [Pi.add_apply, α]; simp only [Real.rpow_add hs.1, Real.rpow_one]; ring) measurableSet_Ioc
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0 : ℝ) ≤ 1)
        hφ_cont hφ_d hInt
      rw [intervalIntegral.integral_of_le zero_le_one] at h
      simpa [φ, Real.zero_rpow hα_pos.ne'] using h
    dsimp [singU]
    calc t * (2 * t * I t + t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, s ^ α * (s * deriv (singH β G) (s * t))) +
            β 0 * (t ^ 2 * I t)
        = t ^ 2 * ((β 0 + 2) * I t + t * ∫ s in Ioc (0 : ℝ) 1, s ^ α * (s * deriv (singH β G) (s * t))) := by ring
      _ = t ^ 2 * singH β G t := by rw [hcomb, hftc]
  have hf_tay : t ^ 2 * singH β G t = Real.exp (singP β t) * G t :=
    taylor_two_eq ((Real.contDiff_exp.comp hP).mul hG) (by simp [hG0])
      (by have hd := ((Real.hasDerivAt_exp _).comp 0 (hP.differentiable (by simp) 0).hasDerivAt).mul (hG.differentiable (by simp) 0).hasDerivAt
          show deriv ((Real.exp ∘ singP β) * G) 0 = 0
          rw [hd.deriv]; simp [hG0, hdG0]) t
  have hW_d : HasDerivAt (singW β G)
      (-deriv (singP β) t * Real.exp (-singP β t) * singU β G t +
        Real.exp (-singP β t) * deriv (singU β G) t) t := by
    have he : HasDerivAt (fun x => Real.exp (-singP β x)) (-deriv (singP β) t * Real.exp (-singP β t)) t :=
      ((Real.hasDerivAt_exp _).comp t (hP.differentiable (by simp) t).hasDerivAt.neg).congr_deriv (by simp only [Pi.neg_apply]; ring)
    exact (he.mul (hU_d.congr_deriv hU_d.deriv.symm)).congr_deriv (by ring)
  rw [hW_d.deriv]
  have hPd := mul_deriv_singP hβ t
  calc t * (-deriv (singP β) t * Real.exp (-singP β t) * singU β G t +
            Real.exp (-singP β t) * deriv (singU β G) t) +
          β t * (Real.exp (-singP β t) * singU β G t)
      = Real.exp (-singP β t) * (t * deriv (singU β G) t + (β t - t * deriv (singP β) t) * singU β G t) := by ring
    _ = Real.exp (-singP β t) * (t * deriv (singU β G) t + β 0 * singU β G t) := by rw [hPd]; ring
    _ = Real.exp (-singP β t) * (Real.exp (singP β t) * G t) := by rw [hU_eq, hf_tay]
    _ = G t := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

lemma singW_zero (β G : ℝ → ℝ) : singW β G 0 = 0 := by simp [singW, singU]

lemma deriv_singW_zero {β G : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hG : ContDiff ℝ ∞ G)
    (hα : -1 < β 0 + 1) : deriv (singW β G) 0 = 0 := by
  have hP := contDiff_singP hβ
  have hH := contDiff_singH hβ hG
  let α : ℝ := β 0 + 1
  have hw_meas : AEStronglyMeasurable (fun s : ℝ => s ^ α) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (continuousOn_id.rpow_const (s := Ioc (0 : ℝ) 1) fun s hs => Or.inl hs.1.ne').aestronglyMeasurable measurableSet_Ioc
  have hw_int : IntegrableOn (fun s : ℝ => s ^ α) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  have hI_d := hasDerivAt_integral_Ioc_weighted (w := fun s => s ^ α) (g := fun s x => singH β G (s * x))
    hw_meas hw_int (hH.comp (contDiff_fst.mul contDiff_snd)) (x := 0)
  have hU_d : HasDerivAt (singU β G) 0 0 := by
    have := (hasDerivAt_pow 2 (0 : ℝ)).mul hI_d
    exact this.congr_deriv (by simp)
  have hW_d := ((Real.hasDerivAt_exp _).comp (0 : ℝ) (hP.differentiable (by simp) 0).hasDerivAt.neg).mul hU_d
  show deriv ((Real.exp ∘ (-singP β)) * singU β G) 0 = 0
  rw [hW_d.deriv]; simp [singU]

def linSol (a b : ℝ → ℝ) (x₀ u₀ x : ℝ) : ℝ :=
  Real.exp (∫ t in x₀..x, a t) * (u₀ + ∫ t in x₀..x, Real.exp (-(∫ s in x₀..t, a s)) * b t)

lemma contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x₀ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in x₀..x, f t) := by
  have heq (x : ℝ) : ∫ t in x₀..x, f t = (x - x₀) * ∫ s in Ioc (0 : ℝ) 1, f (x₀ + s * (x - x₀)) := by
    by_cases hx : x = x₀
    · subst hx; simp
    · have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      have h1 := intervalIntegral.integral_comp_mul_add (f := f) (a := (0 : ℝ)) (b := 1) (c := x - x₀) (d := x₀) hsub
      simp only [mul_zero, zero_add, smul_eq_mul,
        intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h1
      have heq_l : ∫ s in Ioc (0 : ℝ) 1, f (x₀ + s * (x - x₀)) = ∫ s in Ioc (0 : ℝ) 1, f ((x - x₀) * s + x₀) :=
        setIntegral_congr_fun measurableSet_Ioc fun s _ => by congr 1; ring
      rw [heq_l, h1, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul, mul_one, sub_add_cancel]
  rw [show (fun x => ∫ t in x₀..x, f t) = fun x => (x - x₀) * ∫ s in Ioc (0 : ℝ) 1, 1 * f (x₀ + s * (x - x₀)) from
    funext fun x => by simpa using heq x]
  exact (contDiff_id.sub contDiff_const).mul
    (contDiff_integral_Ioc_weighted (w := fun _ => 1) aestronglyMeasurable_const (integrableOn_const (by simp [Real.volume_Ioc]))
      (hf.comp (contDiff_const.add (contDiff_fst.mul (contDiff_snd.sub contDiff_const)))))

lemma hasDerivAt_linSol {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x₀ u₀ x : ℝ) :
    HasDerivAt (linSol a b x₀ u₀) (a x * linSol a b x₀ u₀ x + b x) x := by
  let A : ℝ → ℝ := fun t => ∫ s in x₀..t, a s
  have hA : HasDerivAt A (a x) x :=
    intervalIntegral.integral_hasDerivAt_right (ha.continuous.intervalIntegrable x₀ x)
      (ha.continuous.stronglyMeasurableAtFilter _ _) ha.continuous.continuousAt
  have hB : HasDerivAt (fun t => u₀ + ∫ s in x₀..t, Real.exp (-A s) * b s) (Real.exp (-A x) * b x) x := by
    have hcont : Continuous (fun s => Real.exp (-A s) * b s) :=
      (Real.continuous_exp.comp (contDiff_intervalIntegral ha x₀).continuous.neg).mul hb.continuous
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x₀ x)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_add u₀
  have htot := ((Real.hasDerivAt_exp (A x)).comp x hA).mul hB
  exact htot.congr_deriv (by
    dsimp [linSol]
    have : Real.exp (A x) * Real.exp (-A x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination b x * this)

lemma contDiff_linSol {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x₀ u₀ : ℝ) :
    ContDiff ℝ ∞ (linSol a b x₀ u₀) :=
  (Real.contDiff_exp.comp (contDiff_intervalIntegral ha x₀)).mul
    (contDiff_const.add (contDiff_intervalIntegral
      ((Real.contDiff_exp.comp (contDiff_intervalIntegral ha x₀).neg).mul hb) x₀))

lemma linSol_init (a b : ℝ → ℝ) (x₀ u₀ : ℝ) : linSol a b x₀ u₀ x₀ = u₀ := by
  simp [linSol]

lemma linSol_zero_of_support {a b : ℝ → ℝ} {L R : ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hbl : ∀ x ≤ L, b x = 0) (hbr : ∀ x ≥ R, b x = 0)
    (hint : ∫ t in L..R, Real.exp (-(∫ s in L..t, a s)) * b t = 0) :
    (∀ x ≤ L, linSol a b L 0 x = 0) ∧ (∀ x ≥ R, linSol a b L 0 x = 0) := by
  have hcont : Continuous (fun t => Real.exp (-(∫ s in L..t, a s)) * b t) :=
    (Real.continuous_exp.comp (contDiff_intervalIntegral ha L).continuous.neg).mul hb.continuous
  constructor
  · intro x hx
    dsimp [linSol]; rw [zero_add]
    have h0 : ∫ t in L..x, Real.exp (-(∫ s in L..t, a s)) * b t = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_ge hx] at ht; simp [hbl t ht.2]
    rw [h0, mul_zero]
  · intro x hx
    dsimp [linSol]; rw [zero_add]
    have hsplit : ∫ t in L..x, Real.exp (-(∫ s in L..t, a s)) * b t =
        (∫ t in L..R, Real.exp (-(∫ s in L..t, a s)) * b t) +
        (∫ t in R..x, Real.exp (-(∫ s in L..t, a s)) * b t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable L R) (hcont.intervalIntegrable R x)).symm
    have h0 : ∫ t in R..x, Real.exp (-(∫ s in L..t, a s)) * b t = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hx] at ht; simp [hbr t ht.1]
    rw [hsplit, hint, h0, add_zero, mul_zero]

end Gromov.EqualMetrics.SmoothOde
end
