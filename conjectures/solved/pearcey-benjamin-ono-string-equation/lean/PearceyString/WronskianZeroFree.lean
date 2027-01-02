module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Filter Set Topology

namespace PearceyString

def wronskianForm (f : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℝ :=
  2 * ‖deriv f z‖ ^ 2 - 4 * (deriv (deriv f) z * starRingEnd ℂ (f z)).re - T * ‖f z‖ ^ 2

private lemma differentiable_deriv_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (deriv f) := by
  intro z
  exact ((hf.analyticAt z).deriv).differentiableAt

private lemma hasDerivAt_comp_add_mul_I {g : ℂ → ℂ} (hg : Differentiable ℂ g) (X Y : ℝ) :
    HasDerivAt (fun x : ℝ => g ((x : ℂ) + (Y : ℂ) * I)) (deriv g ((X : ℂ) + (Y : ℂ) * I)) X := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (Y : ℂ) * I) 1 X := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := X)).add_const ((Y : ℂ) * I)
  have h2 : HasDerivAt g (deriv g ((X : ℂ) + (Y : ℂ) * I)) ((X : ℂ) + (Y : ℂ) * I) :=
    (hg ((X : ℂ) + (Y : ℂ) * I)).hasDerivAt
  have hcomp := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt X h1
  simpa [Function.comp_def] using hcomp

private lemma hasDerivAt_comp_ofReal_add_I_mul {g : ℂ → ℂ} (hg : Differentiable ℂ g) (X Y : ℝ) :
    HasDerivAt (fun y : ℝ => g ((X : ℂ) + (y : ℂ) * I))
      (I * deriv g ((X : ℂ) + (Y : ℂ) * I)) Y := by
  have h1 : HasDerivAt (fun y : ℝ => (X : ℂ) + (y : ℂ) * I) I Y := by
    simpa using (hasDerivAt_const Y (X : ℂ)).fun_add
      ((Complex.ofRealCLM.hasDerivAt (x := Y)).mul_const I)
  have h2 : HasDerivAt g (deriv g ((X : ℂ) + (Y : ℂ) * I)) ((X : ℂ) + (Y : ℂ) * I) :=
    (hg ((X : ℂ) + (Y : ℂ) * I)).hasDerivAt
  have hcomp := (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt Y h1
  simpa [Function.comp_def, mul_comm] using hcomp

private lemma hasDerivAt_re_comp {φ : ℝ → ℂ} {φ' : ℂ} {x : ℝ} (h : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => (φ t).re) φ'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_im_comp {φ : ℝ → ℂ} {φ' : ℂ} {x : ℝ} (h : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => (φ t).im) φ'.im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

private lemma hasDerivAt_norm_sq_comp {φ : ℝ → ℂ} {φ' : ℂ} {x : ℝ} (h : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => ‖φ t‖ ^ 2) (2 * ((φ x).re * φ'.re + (φ x).im * φ'.im)) x := by
  have hrew : (fun t => ‖φ t‖ ^ 2) = fun t => (φ t).re * (φ t).re + (φ t).im * (φ t).im := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hrew]
  have hre := (hasDerivAt_re_comp h).fun_mul (hasDerivAt_re_comp h)
  have him := (hasDerivAt_im_comp h).fun_mul (hasDerivAt_im_comp h)
  convert hre.fun_add him using 1
  ring

private lemma hasDerivAt_re_mul_conj_comp {φ ψ : ℝ → ℂ} {φ' ψ' : ℂ} {x : ℝ}
    (hφ : HasDerivAt φ φ' x) (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (fun t => (φ t * starRingEnd ℂ (ψ t)).re)
      ((φ'.re * (ψ x).re + (φ x).re * ψ'.re) + (φ'.im * (ψ x).im + (φ x).im * ψ'.im)) x := by
  have hrew : (fun t => (φ t * starRingEnd ℂ (ψ t)).re) =
      fun t => (φ t).re * (ψ t).re + (φ t).im * (ψ t).im := by
    ext t
    simp [mul_re]
  rw [hrew]
  have h1 := (hasDerivAt_re_comp hφ).fun_mul (hasDerivAt_re_comp hψ)
  have h2 := (hasDerivAt_im_comp hφ).fun_mul (hasDerivAt_im_comp hψ)
  exact h1.fun_add h2

lemma hasDerivAt_wronskianForm_re {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (X Y : ℝ) :
    HasDerivAt (fun x : ℝ => wronskianForm f T ((x : ℂ) + (Y : ℂ) * I))
      (Y * ‖f ((X : ℂ) + (Y : ℂ) * I)‖ ^ 2) X := by
  have hf1 : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hf2 : Differentiable ℂ (deriv (deriv f)) := differentiable_deriv_of_differentiable hf1
  set z : ℂ := (X : ℂ) + (Y : ℂ) * I with hz_def
  have hd0 := hasDerivAt_comp_add_mul_I hf X Y
  have hd1 := hasDerivAt_comp_add_mul_I hf1 X Y
  have hd2 := hasDerivAt_comp_add_mul_I hf2 X Y
  have hA := (hasDerivAt_norm_sq_comp hd1).const_mul 2
  have hB := (hasDerivAt_re_mul_conj_comp hd2 hd0).const_mul 4
  have hC := (hasDerivAt_norm_sq_comp hd0).const_mul T
  have hcomb := (hA.fun_sub hB).fun_sub hC
  unfold wronskianForm
  convert hcomb using 1
  have hode_z := hode z
  have hre_ode : (4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z).re = 0 := by
    rw [hode_z, zero_re]
  have him_ode : (4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z).im = 0 := by
    rw [hode_z, zero_im]
  have hre_exp : 4 * (deriv (deriv (deriv f)) z).re + 2 * T * (deriv f z).re +
      Y * (f z).re + X * (f z).im = 0 := by
    have h4 : (4 * deriv (deriv (deriv f)) z).re = 4 * (deriv (deriv (deriv f)) z).re := by
      have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have h2 : (2 * (T : ℂ) * deriv f z).re = 2 * T * (deriv f z).re := by
      have : (2 : ℂ) * (T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; rfl
      rw [this, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hIz : (I * z * f z).re = -(Y * (f z).re + X * (f z).im) := by
      simp only [z, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [sub_re, add_re, h4, h2, hIz] at hre_ode
    linarith
  have him_exp : 4 * (deriv (deriv (deriv f)) z).im + 2 * T * (deriv f z).im -
      X * (f z).re + Y * (f z).im = 0 := by
    have h4 : (4 * deriv (deriv (deriv f)) z).im = 4 * (deriv (deriv (deriv f)) z).im := by
      have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have h2 : (2 * (T : ℂ) * deriv f z).im = 2 * T * (deriv f z).im := by
      have : (2 : ℂ) * (T : ℂ) = ((2 * T : ℝ) : ℂ) := by push_cast; rfl
      rw [this, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hIz : (I * z * f z).im = X * (f z).re - Y * (f z).im := by
      simp only [z, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [sub_im, add_im, h4, h2, hIz] at him_ode
    linarith
  simp only [← hz_def]
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination (f z).re * hre_exp + (f z).im * him_exp

lemma tendsto_wronskianForm_zero {f : ℂ → ℂ} {T Y : ℝ}
    (h0 : Tendsto (fun X : ℝ => f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h1 : Tendsto (fun X : ℝ => deriv f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h2 : Tendsto (fun X : ℝ => deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0)) :
    Tendsto (fun X : ℝ => wronskianForm f T ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0) := by
  have hn0 : Tendsto (fun X : ℝ => ‖f ((X : ℂ) + (Y : ℂ) * I)‖ ^ 2) atTop (nhds 0) := by
    simpa using (h0.norm.pow 2)
  have hn1 : Tendsto (fun X : ℝ => ‖deriv f ((X : ℂ) + (Y : ℂ) * I)‖ ^ 2) atTop (nhds 0) := by
    simpa using (h1.norm.pow 2)
  have hprod : Tendsto
      (fun X : ℝ => (deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (Y : ℂ) * I))).re) atTop (nhds 0) := by
    have hconj : Tendsto (fun X : ℝ => starRingEnd ℂ (f ((X : ℂ) + (Y : ℂ) * I)))
        atTop (nhds 0) := by
      have h := Complex.continuous_conj.continuousAt.tendsto.comp h0
      simpa [Function.comp_def] using h
    have hm := h2.mul hconj
    simp only [mul_zero] at hm
    have hr := Complex.continuous_re.continuousAt.tendsto.comp hm
    simpa [Function.comp_def] using hr
  have hall := ((hn1.const_mul 2).sub (hprod.const_mul 4)).sub (hn0.const_mul T)
  simpa [wronskianForm] using hall

lemma wronskianForm_real_eq_zero {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (h0 : Tendsto (fun X : ℝ => f (X : ℂ)) atTop (nhds 0))
    (h1 : Tendsto (fun X : ℝ => deriv f (X : ℂ)) atTop (nhds 0))
    (h2 : Tendsto (fun X : ℝ => deriv (deriv f) (X : ℂ)) atTop (nhds 0))
    (X : ℝ) :
    wronskianForm f T (X : ℂ) = 0 := by
  let g : ℝ → ℝ := fun x => wronskianForm f T (x : ℂ)
  have hgderiv : ∀ x : ℝ, HasDerivAt g 0 x := fun x => by
    have h := hasDerivAt_wronskianForm_re hf hode x 0
    simpa [g] using h
  have hconst : ∀ x : ℝ, g x = g X := fun x =>
    is_const_of_deriv_eq_zero (fun t => (hgderiv t).differentiableAt)
      (fun t => (hgderiv t).deriv) x X
  have hlim : Tendsto g atTop (nhds 0) := by
    have h := tendsto_wronskianForm_zero (T := T) (Y := 0) (by simpa using h0)
      (by simpa using h1) (by simpa using h2)
    simpa [g] using h
  have hlimC : Tendsto g atTop (nhds (g X)) := by
    have : g = fun _ => g X := funext hconst
    rw [this]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlimC hlim

lemma wronskianForm_uhp_nonpos {f : ℂ → ℂ} {T Y : ℝ} (hY : 0 ≤ Y) (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (h0 : Tendsto (fun X : ℝ => f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h1 : Tendsto (fun X : ℝ => deriv f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h2 : Tendsto (fun X : ℝ => deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (X : ℝ) :
    wronskianForm f T ((X : ℂ) + (Y : ℂ) * I) ≤ 0 := by
  let g : ℝ → ℝ := fun x => wronskianForm f T ((x : ℂ) + (Y : ℂ) * I)
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_wronskianForm_re hf hode x Y).differentiableAt) ?_
    intro x
    rw [(hasDerivAt_wronskianForm_re hf hode x Y).deriv]
    positivity
  have hlim : Tendsto g atTop (nhds 0) := tendsto_wronskianForm_zero h0 h1 h2
  exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop X] with x hx; exact hmono hx)

private lemma eq_zero_of_zero_on_ray {f : ℂ → ℂ} (hf : Differentiable ℂ f) (X₀ Y : ℝ)
    (hzero : ∀ x : ℝ, X₀ ≤ x → f ((x : ℂ) + (Y : ℂ) * I) = 0) :
    ∀ z : ℂ, f z = 0 := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  set z₀ : ℂ := ((X₀ + 1 : ℝ) : ℂ) + (Y : ℂ) * I
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    rcases hU with ⟨V, hVopen, hz₀V, hVU⟩
    rcases Metric.isOpen_iff.mp hVopen z₀ hz₀V with ⟨ε, hε, hball⟩
    set t : ℝ := X₀ + 1 + ε / 2 with ht_def
    set w : ℂ := (t : ℂ) + (Y : ℂ) * I
    have hw_ne : w ≠ z₀ := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [w, z₀, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero] at hre
      rw [ht_def] at hre
      linarith
    have hw_ball : w ∈ Metric.ball z₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - z₀ = ((ε / 2 : ℝ) : ℂ) := by
        simp only [w, z₀, ht_def]
        push_cast
        ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    exact ⟨w, hVU ⟨hball hw_ball, hw_ne⟩, hzero t (by rw [ht_def]; linarith)⟩
  have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z₀) hfreq
  intro z
  exact heq (mem_univ z)

lemma wronskianForm_uhp_neg {f : ℂ → ℂ} {T Y : ℝ} (hY : 0 < Y) (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (h0 : Tendsto (fun X : ℝ => f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h1 : Tendsto (fun X : ℝ => deriv f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h2 : Tendsto (fun X : ℝ => deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (hne : ∃ z : ℂ, f z ≠ 0) (X : ℝ) :
    wronskianForm f T ((X : ℂ) + (Y : ℂ) * I) < 0 := by
  let g : ℝ → ℝ := fun x => wronskianForm f T ((x : ℂ) + (Y : ℂ) * I)
  have hle : g X ≤ 0 := wronskianForm_uhp_nonpos hY.le hf hode h0 h1 h2 X
  refine lt_of_le_of_ne hle ?_
  intro heq0
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_wronskianForm_re hf hode x Y).differentiableAt) ?_
    intro x
    rw [(hasDerivAt_wronskianForm_re hf hode x Y).deriv]
    positivity
  have hzero_g : ∀ x : ℝ, X ≤ x → g x = 0 := fun x hx =>
    le_antisymm (wronskianForm_uhp_nonpos hY.le hf hode h0 h1 h2 x) (heq0 ▸ hmono hx)
  have hzero_f : ∀ x : ℝ, X + 1 ≤ x → f ((x : ℂ) + (Y : ℂ) * I) = 0 := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show X < x by linarith)] with t ht
      exact hzero_g t ht.le
    have hderiv0 : deriv g x = 0 := by
      rw [hev.deriv_eq]
      simp
    have hderiv1 : deriv g x = Y * ‖f ((x : ℂ) + (Y : ℂ) * I)‖ ^ 2 :=
      (hasDerivAt_wronskianForm_re hf hode x Y).deriv
    rw [hderiv1] at hderiv0
    have hnorm0 : ‖f ((x : ℂ) + (Y : ℂ) * I)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hderiv0).resolve_left hY.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  rcases hne with ⟨z, hz⟩
  exact hz (eq_zero_of_zero_on_ray hf (X + 1) Y hzero_f z)

lemma ne_zero_of_im_pos {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (h0 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h1 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => deriv f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h2 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (hne : ∃ z : ℂ, f z ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    f z ≠ 0 := by
  intro hf0
  have hneg := wronskianForm_uhp_neg hz hf hode (h0 z.im hz.le) (h1 z.im hz.le) (h2 z.im hz.le) hne z.re
  have hz_eq : ((z.re : ℂ) + (z.im : ℂ) * I) = z := Complex.re_add_im z
  rw [hz_eq] at hneg
  have hnonneg : 0 ≤ wronskianForm f T z := by
    unfold wronskianForm
    rw [hf0]
    simp only [map_zero, mul_zero, zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    positivity
  linarith

private lemma differentiable_iteratedDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    Differentiable ℂ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ m ihm =>
    rw [iteratedDeriv_succ]
    exact differentiable_deriv_of_differentiable ihm

private lemma iteratedDeriv_comp_iteratedDeriv (m k : ℕ) (f : ℂ → ℂ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma iteratedDeriv_id_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    ∀ z : ℂ, iteratedDeriv n (fun w => w * f w) z =
      z * iteratedDeriv n f z + (n : ℂ) * iteratedDeriv (n - 1) f z := by
  induction n with
  | zero =>
    intro z
    simp
  | succ n ih =>
    intro z
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w => w * f w) =
        fun w => w * iteratedDeriv n f w + (n : ℂ) * iteratedDeriv (n - 1) f w :=
      funext ih
    rw [hfun]
    have hdn : Differentiable ℂ (iteratedDeriv n f) := differentiable_iteratedDeriv hf n
    have hdn1 : Differentiable ℂ (iteratedDeriv (n - 1) f) := differentiable_iteratedDeriv hf (n - 1)
    have hd1 : HasDerivAt (fun w => w * iteratedDeriv n f w)
        (1 * iteratedDeriv n f z + z * deriv (iteratedDeriv n f) z) z :=
      (hasDerivAt_id z).fun_mul (hdn z).hasDerivAt
    have hd2 : HasDerivAt (fun w => (n : ℂ) * iteratedDeriv (n - 1) f w)
        ((n : ℂ) * deriv (iteratedDeriv (n - 1) f) z) z :=
      (hdn1 z).hasDerivAt.const_mul (n : ℂ)
    rw [(hd1.fun_add hd2).deriv]
    rw [← congrFun (iteratedDeriv_succ (n := n) (f := f)) z]
    cases n with
    | zero =>
      simp [add_comm]
    | succ m =>
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, ← congrFun (iteratedDeriv_succ (n := m) (f := f)) z]
      push_cast
      ring

private lemma eq_zero_of_ode_triple_zero {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (z₀ : ℂ) (h0 : f z₀ = 0) (h1 : deriv f z₀ = 0) (h2 : deriv (deriv f) z₀ = 0) :
    ∀ z : ℂ, f z = 0 := by
  have hall : ∀ n : ℕ, iteratedDeriv n f z₀ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simpa using h0
      | 1 => simpa [iteratedDeriv_one] using h1
      | 2 => simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2
      | m + 3 =>
        have hrel : (fun z => 4 * iteratedDeriv 3 f z) =
            fun z => (-2 * (T : ℂ)) * iteratedDeriv 1 f z + I * (z * f z) := by
          ext z
          have hz := hode z
          simp only [iteratedDeriv_succ, iteratedDeriv_zero]
          linear_combination hz
        have hiter := congrArg (fun g => iteratedDeriv m g z₀) hrel
        have hlhs : iteratedDeriv m (fun z => 4 * iteratedDeriv 3 f z) z₀ =
            4 * iteratedDeriv (m + 3) f z₀ := by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_iteratedDeriv]
        have hrhs1 : Differentiable ℂ (fun z => (-2 * (T : ℂ)) * iteratedDeriv 1 f z) := by
          have : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
          simpa [iteratedDeriv_one] using this.const_mul (-2 * (T : ℂ))
        have hrhs2 : Differentiable ℂ (fun z => I * (z * f z)) :=
          (differentiable_id.mul hf).const_mul I
        have hrhs : iteratedDeriv m (fun z => (-2 * (T : ℂ)) * iteratedDeriv 1 f z + I * (z * f z)) z₀ =
            (-2 * (T : ℂ)) * iteratedDeriv (m + 1) f z₀ +
              I * (z₀ * iteratedDeriv m f z₀ + (m : ℂ) * iteratedDeriv (m - 1) f z₀) := by
          have hcont1 : ContDiffAt ℂ m (fun z => (-2 * (T : ℂ)) * iteratedDeriv 1 f z) z₀ :=
            (hrhs1.analyticAt z₀).contDiffAt.of_le le_top
          have hcont2 : ContDiffAt ℂ m (fun z => I * (z * f z)) z₀ :=
            (hrhs2.analyticAt z₀).contDiffAt.of_le le_top
          have hadd := iteratedDeriv_add (n := m) hcont1 hcont2
          change iteratedDeriv m ((fun z => (-2 * (T : ℂ)) * iteratedDeriv 1 f z) +
            (fun z => I * (z * f z))) z₀ = _
          rw [hadd, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
            iteratedDeriv_comp_iteratedDeriv, iteratedDeriv_id_mul hf m z₀]
        rw [hlhs, hrhs] at hiter
        have hm1 : iteratedDeriv (m + 1) f z₀ = 0 := ih (m + 1) (by omega)
        have hm0 : iteratedDeriv m f z₀ = 0 := ih m (by omega)
        have hmm : iteratedDeriv (m - 1) f z₀ = 0 := ih (m - 1) (by omega)
        rw [hm1, hm0, hmm] at hiter
        simp only [mul_zero, add_zero] at hiter
        exact (mul_eq_zero.mp hiter).resolve_left (by norm_num)
  intro z
  have hz : z ∈ Metric.ball z₀ (‖z - z₀‖ + 1) := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have H := Complex.taylorSeries_eq_on_ball' hz hf.differentiableOn
  rw [← H]
  simp [hall]

private lemma hasDerivAt_wronskianForm_im {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (X Y : ℝ) :
    HasDerivAt (fun y : ℝ => wronskianForm f T ((X : ℂ) + (y : ℂ) * I))
      (8 * (I * deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I) *
        starRingEnd ℂ (deriv f ((X : ℂ) + (Y : ℂ) * I))).re -
       4 * (I * deriv (deriv (deriv f)) ((X : ℂ) + (Y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (Y : ℂ) * I))).re -
       2 * T * (I * deriv f ((X : ℂ) + (Y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (Y : ℂ) * I))).re) Y := by
  have hf1 : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hf2 : Differentiable ℂ (deriv (deriv f)) := differentiable_deriv_of_differentiable hf1
  set z : ℂ := (X : ℂ) + (Y : ℂ) * I
  have hd0 := hasDerivAt_comp_ofReal_add_I_mul hf X Y
  have hd1 := hasDerivAt_comp_ofReal_add_I_mul hf1 X Y
  have hd2 := hasDerivAt_comp_ofReal_add_I_mul hf2 X Y
  have hA := (hasDerivAt_norm_sq_comp hd1).const_mul 2
  have hB := (hasDerivAt_re_mul_conj_comp hd2 hd0).const_mul 4
  have hC := (hasDerivAt_norm_sq_comp hd0).const_mul T
  unfold wronskianForm
  convert (hA.fun_sub hB).fun_sub hC using 1
  simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

private lemma hasDerivAt_wronskianForm_im_second_at_double_zero {f : ℂ → ℂ} {T : ℝ}
    (hf : Differentiable ℂ f) (X : ℝ) (h0 : f (X : ℂ) = 0) (h1 : deriv f (X : ℂ) = 0) :
    HasDerivAt (fun y : ℝ =>
      8 * (I * deriv (deriv f) ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (deriv f ((X : ℂ) + (y : ℂ) * I))).re -
       4 * (I * deriv (deriv (deriv f)) ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (y : ℂ) * I))).re -
       2 * T * (I * deriv f ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (y : ℂ) * I))).re)
      (8 * ‖deriv (deriv f) (X : ℂ)‖ ^ 2) 0 := by
  have hf1 : Differentiable ℂ (deriv f) := differentiable_deriv_of_differentiable hf
  have hf2 : Differentiable ℂ (deriv (deriv f)) := differentiable_deriv_of_differentiable hf1
  have hf3 : Differentiable ℂ (deriv (deriv (deriv f))) := differentiable_deriv_of_differentiable hf2
  have hd0 := hasDerivAt_comp_ofReal_add_I_mul hf X 0
  have hd1 := hasDerivAt_comp_ofReal_add_I_mul hf1 X 0
  have hd2 := hasDerivAt_comp_ofReal_add_I_mul hf2 X 0
  have hd3 := hasDerivAt_comp_ofReal_add_I_mul hf3 X 0
  have hA := (hasDerivAt_re_mul_conj_comp (hd2.const_mul I) hd1).const_mul 8
  have hB := (hasDerivAt_re_mul_conj_comp (hd3.const_mul I) hd0).const_mul 4
  have hC := (hasDerivAt_re_mul_conj_comp (hd1.const_mul I) hd0).const_mul (2 * T)
  convert (hA.fun_sub hB).fun_sub hC using 1
  simp only [ofReal_zero, zero_mul, add_zero, h0, h1, zero_re, zero_im, mul_zero,
    sub_zero, mul_re, mul_im, I_re, I_im, one_mul, zero_sub]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem ne_zero_of_im_nonneg {f : ℂ → ℂ} {T : ℝ} (hf : Differentiable ℂ f)
    (hode : ∀ z : ℂ, 4 * deriv (deriv (deriv f)) z + 2 * (T : ℂ) * deriv f z - I * z * f z = 0)
    (h0 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h1 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => deriv f ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (h2 : ∀ Y : ℝ, 0 ≤ Y → Tendsto (fun X : ℝ => deriv (deriv f) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0))
    (hne : ∃ z : ℂ, f z ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) :
    f z ≠ 0 := by
  rcases lt_or_eq_of_le hz with hpos | him0
  · exact ne_zero_of_im_pos hf hode h0 h1 h2 hne hpos
  · intro hf0
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0.symm)
    set X : ℝ := z.re
    have hfX : f (X : ℂ) = 0 := by simpa [X, ← hz_eq] using hf0
    have hW0 : wronskianForm f T (X : ℂ) = 0 :=
      wronskianForm_real_eq_zero hf hode (by simpa using h0 0 le_rfl)
        (by simpa using h1 0 le_rfl) (by simpa using h2 0 le_rfl) X
    have hf1X : deriv f (X : ℂ) = 0 := by
      unfold wronskianForm at hW0
      rw [hfX] at hW0
      simp only [map_zero, mul_zero, zero_re, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero] at hW0
      have hsq : ‖deriv f (X : ℂ)‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hf2X : deriv (deriv f) (X : ℂ) ≠ 0 := by
      intro h20
      rcases hne with ⟨w, hw⟩
      exact hw (eq_zero_of_ode_triple_zero hf hode (X : ℂ) hfX hf1X h20 w)
    let h : ℝ → ℝ := fun y => wronskianForm f T ((X : ℂ) + (y : ℂ) * I)
    let h' : ℝ → ℝ := fun y =>
      8 * (I * deriv (deriv f) ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (deriv f ((X : ℂ) + (y : ℂ) * I))).re -
       4 * (I * deriv (deriv (deriv f)) ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (y : ℂ) * I))).re -
       2 * T * (I * deriv f ((X : ℂ) + (y : ℂ) * I) *
        starRingEnd ℂ (f ((X : ℂ) + (y : ℂ) * I))).re
    have hhderiv : ∀ y : ℝ, HasDerivAt h (h' y) y := fun y =>
      hasDerivAt_wronskianForm_im hf X y
    have hh'0 : h' 0 = 0 := by
      simp [h', hfX, hf1X]
    have hh''0 : HasDerivAt h' (8 * ‖deriv (deriv f) (X : ℂ)‖ ^ 2) 0 :=
      hasDerivAt_wronskianForm_im_second_at_double_zero hf X hfX hf1X
    have hpos2 : 0 < 8 * ‖deriv (deriv f) (X : ℂ)‖ ^ 2 := by
      have : 0 < ‖deriv (deriv f) (X : ℂ)‖ := norm_pos_iff.mpr hf2X
      positivity
    have hev_pos : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < h' y := by
      have hsl := hh''0.tendsto_slope_zero_right
      rw [hh'0] at hsl
      have hev := hsl.eventually (Ioi_mem_nhds hpos2)
      filter_upwards [hev, self_mem_nhdsWithin] with y hy hypos
      simp only [smul_eq_mul, zero_add, sub_zero, mem_Ioi] at hy hypos
      have hyinv : 0 < y⁻¹ := inv_pos.mpr hypos
      nlinarith
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
    rcases hev_pos with ⟨δ, hδ, hδ_pos⟩
    have hmono_h : StrictMonoOn h (Icc 0 (δ / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2)) ?_ ?_
      · exact fun y _ => (hhderiv y).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hhderiv y).deriv]
        exact hδ_pos (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]
          linarith [hy.2]) hy.1
    have hlt : h 0 < h (δ / 2) :=
      hmono_h (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity)) (by positivity)
    have hh0 : h 0 = 0 := by simpa [h] using hW0
    have hle : h (δ / 2) ≤ 0 :=
      wronskianForm_uhp_nonpos (by positivity) hf hode (h0 (δ / 2) (by positivity))
        (h1 (δ / 2) (by positivity)) (h2 (δ / 2) (by positivity)) X
    linarith

end PearceyString
