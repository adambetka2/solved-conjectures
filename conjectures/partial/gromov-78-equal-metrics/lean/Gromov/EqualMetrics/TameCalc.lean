module

public import Gromov.Products
public import Gromov.EqualMetrics.SmoothOde
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Metric Set Topology MeasureTheory Gromov.Targets Gromov.Nash

namespace Gromov.EqualMetrics.TameCalc

variable {n : ℕ}

private lemma reg_of_global {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) : Reg f x :=
  Eventually.of_forall fun _ => hf.contDiffAt

private lemma reg_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {u : F → G} {x : E} (hf : Reg f x) (hu : Reg u (f x)) : Reg (u ∘ f) x := by
  obtain ⟨U, hUo, hUx, hUs⟩ := hu.openSet
  filter_upwards [hf, hf.atPt.continuousAt.preimage_mem_nhds (hUo.mem_nhds hUx)] with y hy hyU
  exact (hUs.contDiffAt (hUo.mem_nhds hyU)).comp y hy

lemma comp_tame_bound {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} (m : ℕ) :
    ∃ M : ℝ → ℝ, (∀ B, 1 ≤ B → 1 ≤ M B) ∧
      ∀ {f : R n → F} {u : F → G} {x : R n} {B C t : ℝ},
        Reg f x → Reg u (f x) → 1 ≤ t → 1 ≤ B →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        Control m u (f x) C →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (u ∘ f) x‖ ≤ M B * C * t ^ (i - k) := by
  induction m generalizing G with
  | zero =>
    refine ⟨fun _ => 1, fun _ _ => le_rfl, fun {f u x B C t} _ _ _ _ _ hu i hi => ?_⟩
    rw [Nat.le_zero.mp hi, norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, one_mul, mul_one]
    exact hu.val
  | succ m ih =>
    let Lcomp : (F →L[ℝ] G) →L[ℝ] (R n →L[ℝ] F) →L[ℝ] (R n →L[ℝ] G) :=
      ContinuousLinearMap.compL ℝ (R n) F G
    have hLcomp_le : ∀ A : F →L[ℝ] G, ∀ B : R n →L[ℝ] F, ‖Lcomp A B‖ ≤ 1 * ‖A‖ * ‖B‖ :=
      fun A B => by change ‖A.comp B‖ ≤ 1 * ‖A‖ * ‖B‖; rw [one_mul]; exact A.opNorm_comp_le B
    obtain ⟨M₀, hM₀_one, hM₀⟩ := ih (G := F →L[ℝ] G)
    let M : ℝ → ℝ := fun B => max (M₀ B) (2 ^ m * M₀ B * B)
    refine ⟨M, fun B hB => (hM₀_one B hB).trans (le_max_left _ _),
      fun {f u x B C t} hf hu ht hB hfg huc i hi => ?_⟩
    have hC : 0 ≤ C := huc.nonneg
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one]
      calc ‖u (f x)‖ ≤ C := huc.val
        _ = 1 * C := (one_mul C).symm
        _ ≤ M B * C := mul_le_mul_of_nonneg_right ((hM₀_one B hB).trans (le_max_left _ _)) hC
    | succ r =>
      have hfd_eq : fderiv ℝ (u ∘ f) =ᶠ[𝓝 x] fun y => Lcomp (fderiv ℝ u (f y)) (fderiv ℝ f y) := by
        obtain ⟨U, hUo, hUx, hUs⟩ := hu.openSet
        obtain ⟨V, hVo, hVx, hVs⟩ := hf.openSet
        have hmem : ∀ᶠ y in 𝓝 x, f y ∈ U ∧ y ∈ V :=
          Filter.Eventually.and (hf.atPt.continuousAt.preimage_mem_nhds (hUo.mem_nhds hUx)) (hVo.mem_nhds hVx)
        filter_upwards [hmem] with y ⟨hyU, hyV⟩
        have hdu : DifferentiableAt ℝ u (f y) :=
          ((hUs.contDiffAt (hUo.mem_nhds hyU)).differentiableAt (by simp))
        have hdf : DifferentiableAt ℝ f y :=
          ((hVs.contDiffAt (hVo.mem_nhds hyV)).differentiableAt (by simp))
        exact fderiv_comp y hdu hdf
      have hdu_reg : Reg (fderiv ℝ u) (f x) := hu.mono fun _ hy => hy.fderiv_right (by simp)
      have hdu_ctrl : Control m (fderiv ℝ u) (f x) C := fun a ha => by
        rw [norm_iteratedFDeriv_fderiv]
        exact huc (a + 1) (by omega)
      have hnorm : ‖iteratedFDeriv ℝ (r + 1) (u ∘ f) x‖ =
          ‖iteratedFDeriv ℝ r (fun y => Lcomp (fderiv ℝ u (f y)) (fderiv ℝ f y)) x‖ := by
        rw [← norm_iteratedFDeriv_fderiv, (hfd_eq.iteratedFDeriv ℝ r).eq_of_nhds]
      rw [hnorm]
      have hfd_reg : Reg (fderiv ℝ f) x := hf.mono fun _ hy => hy.fderiv_right (by simp)
      obtain ⟨U, hUo, hUx, hUs⟩ := (reg_comp hf hdu_reg).openSet
      obtain ⟨V, hVo, hVx, hVs⟩ := hfd_reg.openSet
      have hW := hUo.inter hVo
      have hWx : x ∈ U ∩ V := ⟨hUx, hVx⟩
      have hle := Lcomp.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
        (hUs.mono inter_subset_left) (hVs.mono inter_subset_right)
        hW.uniqueDiffOn hWx (n := r) (by simp) (ContinuousLinearMap.norm_compL_le ℝ (R n) F G)
      have hrew (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (w : R n → A) (a : ℕ) :=
        iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := w) a hW hWx
      simp only [hrew] at hle
      refine hle.trans ?_
      have hsum : ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fderiv ℝ u ∘ f) x‖ *
            ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖ ≤
          2 ^ m * (M₀ B * C * B * t ^ (r + 1 - k)) := by
        calc ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fderiv ℝ u ∘ f) x‖ *
                ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖
            ≤ ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * (M₀ B * C * t ^ (a - k)) * (B * t ^ (r - a + 1 - k)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              have h1 := hM₀ hf hdu_reg ht hB (fun j hj => hfg j (by omega)) hdu_ctrl a (by omega)
              have h2 : ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖ ≤ B * t ^ (r - a + 1 - k) := by
                rw [norm_iteratedFDeriv_fderiv]; exact hfg (r - a + 1) (by omega)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
                (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (zero_le_one.trans (hM₀_one B hB)) hC) (pow_nonneg ht0 _)))
          _ ≤ ∑ a ∈ Finset.range (r + 1),
              (r.choose a : ℝ) * (M₀ B * C * B * t ^ (r + 1 - k)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have ha' := Finset.mem_range.mp ha
              have hpow : t ^ (a - k) * t ^ (r - a + 1 - k) ≤ t ^ (r + 1 - k) := by
                rw [← pow_add]; exact pow_le_pow_right₀ ht (by omega)
              have hcoeff : 0 ≤ (r.choose a : ℝ) * (M₀ B * C * B) :=
                mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (zero_le_one.trans (hM₀_one B hB)) hC) hB0)
              have heq : (r.choose a : ℝ) * (M₀ B * C * t ^ (a - k)) * (B * t ^ (r - a + 1 - k)) =
                  (r.choose a : ℝ) * (M₀ B * C * B) * (t ^ (a - k) * t ^ (r - a + 1 - k)) := by ring
              rw [heq]
              calc (r.choose a : ℝ) * (M₀ B * C * B) * (t ^ (a - k) * t ^ (r - a + 1 - k))
                  ≤ (r.choose a : ℝ) * (M₀ B * C * B) * t ^ (r + 1 - k) :=
                    mul_le_mul_of_nonneg_left hpow hcoeff
                _ = (r.choose a : ℝ) * (M₀ B * C * B * t ^ (r + 1 - k)) := by ring
          _ = 2 ^ r * (M₀ B * C * B * t ^ (r + 1 - k)) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ 2 ^ m * (M₀ B * C * B * t ^ (r + 1 - k)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (hM₀_one B hB)) hC) hB0) (pow_nonneg ht0 _))
      calc ∑ a ∈ Finset.range (r + 1),
            (r.choose a : ℝ) * ‖iteratedFDeriv ℝ a (fderiv ℝ u ∘ f) x‖ *
              ‖iteratedFDeriv ℝ (r - a) (fderiv ℝ f) x‖
          ≤ 2 ^ m * (M₀ B * C * B * t ^ (r + 1 - k)) := hsum
        _ = (2 ^ m * M₀ B * B) * C * t ^ (r + 1 - k) := by ring
        _ ≤ M B * C * t ^ (r + 1 - k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hC) (pow_nonneg ht0 _)

lemma integral_rpow_log_le (j : ℕ) :
    ∫ s in Ioc (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j ≤
      2 + (4 : ℝ) ^ (j + 1) * (j.factorial : ℝ) := by
  have hint_half : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hint_tq : IntegrableOn (fun s : ℝ => s ^ (-(3 / 4 : ℝ))) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hval_half : ∫ s in Ioc (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
    norm_num
  have hval_tq : ∫ s in Ioc (0 : ℝ) 1, s ^ (-(3 / 4 : ℝ)) = 4 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
    norm_num
  have hpt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j ≤
        s ^ (-(1 / 2 : ℝ)) + ((4 : ℝ) ^ j * (j.factorial : ℝ)) * s ^ (-(3 / 4 : ℝ)) := by
    have hlog_nn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2)
    have hlog_abs : |Real.log s| = -Real.log s := abs_of_nonpos (Real.log_nonpos hs.1.le hs.2)
    have hmax_le : (max 1 |Real.log s|) ^ j ≤ 1 + |Real.log s| ^ j := by
      rcases le_or_gt 1 |Real.log s| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h.le, one_pow]; linarith [pow_nonneg (abs_nonneg (Real.log s)) j]
    have hexp := Real.pow_div_factorial_le_exp (-Real.log s / 4) (by linarith) j
    have hexp_eq : Real.exp (-Real.log s / 4) = s ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_def_of_pos hs.1]; congr 1; ring
    have hpow_le : |Real.log s| ^ j ≤ (4 : ℝ) ^ j * (j.factorial : ℝ) * s ^ (-(1 / 4 : ℝ)) := by
      rw [hexp_eq, ← hlog_abs, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < j.factorial),
        div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ j)] at hexp
      linarith
    have hrp : s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 4 : ℝ)) = s ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hs.1]; norm_num
    have hs_nn : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.1.le _
    calc s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j
        ≤ s ^ (-(1 / 2 : ℝ)) * (1 + |Real.log s| ^ j) := mul_le_mul_of_nonneg_left hmax_le hs_nn
      _ ≤ s ^ (-(1 / 2 : ℝ)) * (1 + (4 : ℝ) ^ j * (j.factorial : ℝ) * s ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_nn
      _ = s ^ (-(1 / 2 : ℝ)) + ((4 : ℝ) ^ j * (j.factorial : ℝ)) * (s ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 4 : ℝ))) := by ring
      _ = s ^ (-(1 / 2 : ℝ)) + ((4 : ℝ) ^ j * (j.factorial : ℝ)) * s ^ (-(3 / 4 : ℝ)) := by rw [hrp]
  have hmeas : AEStronglyMeasurable (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((continuousOn_id.rpow_const (s := Ioc (0 : ℝ) 1) fun s hs => Or.inl hs.1.ne').mul
      ((ContinuousOn.sup continuousOn_const (Real.continuousOn_log.mono (fun s (hs : s ∈ Ioc (0 : ℝ) 1) => hs.1.ne')).abs).pow j)).aestronglyMeasurable
      measurableSet_Ioc
  have hint_dom : IntegrableOn (fun s : ℝ =>
      s ^ (-(1 / 2 : ℝ)) + ((4 : ℝ) ^ j * (j.factorial : ℝ)) * s ^ (-(3 / 4 : ℝ))) (Ioc (0 : ℝ) 1) :=
    hint_half.add (hint_tq.const_mul _)
  have hint_lhs : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j) (Ioc (0 : ℝ) 1) :=
    hint_dom.mono' hmeas (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.1.le _) (pow_nonneg (by positivity) j))]
      exact hpt s hs)
  calc ∫ s in Ioc (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ j
      ≤ ∫ s in Ioc (0 : ℝ) 1, (s ^ (-(1 / 2 : ℝ)) + ((4 : ℝ) ^ j * (j.factorial : ℝ)) * s ^ (-(3 / 4 : ℝ))) :=
        setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioc hpt
    _ = (∫ s in Ioc (0 : ℝ) 1, s ^ (-(1 / 2 : ℝ))) +
        ((4 : ℝ) ^ j * (j.factorial : ℝ)) * (∫ s in Ioc (0 : ℝ) 1, s ^ (-(3 / 4 : ℝ))) := by
        rw [integral_add hint_half (hint_tq.const_mul _), integral_const_mul]
    _ = 2 + (4 : ℝ) ^ (j + 1) * (j.factorial : ℝ) := by
        rw [hval_half, hval_tq, pow_succ]; ring

lemma rpow_exp_tame_bound (m k : ℕ) :
    ∃ M : ℝ → ℝ, (∀ b, 1 ≤ b → 1 ≤ M b) ∧
      ∀ {β₀ : R 2 → ℝ} {x : R 2} {B t s : ℝ},
        0 < s → s ≤ 1 →
        ContDiff ℝ ∞ β₀ →
        -(3 / 2 : ℝ) < β₀ x → β₀ x < -(1 / 2 : ℝ) →
        1 ≤ t → 1 ≤ B →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i β₀ x‖ ≤ B * t ^ (i - k)) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y : R 2 => s ^ (β₀ y + 1)) x‖ ≤
          M B * (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ m) * t ^ (i - k) := by
  obtain ⟨M₀, hM₀_one, hM₀⟩ := comp_tame_bound (n := 2) (F := ℝ) (G := ℝ) (k := k) m
  refine ⟨M₀, hM₀_one, fun {β₀ x B t s} hs0 hs1 hβ_cd hβ_lo _ ht hB hβ_bd i hi => ?_⟩
  let u : ℝ → ℝ := fun r => Real.exp ((r + 1) * Real.log s)
  have hu_eq : (fun y : R 2 => s ^ (β₀ y + 1)) = u ∘ β₀ := by
    funext y; simp [u, Real.rpow_def_of_pos hs0, mul_comm]
  rw [hu_eq]
  have hu_ctrl : Control m u (β₀ x) (s ^ (-(1 / 2 : ℝ)) * (max 1 |Real.log s|) ^ m) := by
    intro a ha
    have hiter : iteratedDeriv a u (β₀ x) = (Real.log s) ^ a * Real.exp ((β₀ x + 1) * Real.log s) := by
      have hgen : ∀ d : ℕ, ∀ r : ℝ, iteratedDeriv d u r = (Real.log s) ^ d * Real.exp ((r + 1) * Real.log s) := by
        intro d
        induction d with
        | zero => intro r; simp [u]
        | succ d ih =>
          intro r
          rw [iteratedDeriv_succ, show iteratedDeriv d u = fun z => (Real.log s) ^ d * Real.exp ((z + 1) * Real.log s) from funext ih]
          have hd : HasDerivAt (fun z : ℝ => (Real.log s) ^ d * Real.exp ((z + 1) * Real.log s))
              ((Real.log s) ^ d * (Real.exp ((r + 1) * Real.log s) * Real.log s)) r :=
            (((Real.hasDerivAt_exp _).comp r (((hasDerivAt_id r).add_const 1).mul_const (Real.log s))).const_mul _).congr_deriv (by simp only [id_eq]; ring)
          rw [hd.deriv, pow_succ]; ring
      exact hgen a (β₀ x)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp ((β₀ x + 1) * Real.log s) ≤ s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hs0, mul_comm]
      have hlog_np : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
      exact Real.exp_le_exp.mpr (by nlinarith [hβ_lo, hlog_np])
    have hpow_le : |Real.log s| ^ a ≤ (max 1 |Real.log s|) ^ m :=
      (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 _) a).trans
        (pow_le_pow_right₀ (le_max_left 1 _) ha)
    rw [mul_comm]
    exact mul_le_mul hexp_le hpow_le (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hs0.le _)
  exact hM₀ (reg_of_global hβ_cd x) (reg_of_global (Real.contDiff_exp.comp ((contDiff_id.add contDiff_const).mul contDiff_const)) _)
    ht hB hβ_bd hu_ctrl i hi

lemma mul_tame_bound {m k : ℕ} {f g : R n → ℝ} {x : R n} {B C t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (ht : 1 ≤ t)
    (hfb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k))
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ C * t ^ (i - k)) :
    ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤
      (2 ^ m * B * C) * t ^ (i - k) := by
  have hB : 0 ≤ B := by simpa using (norm_nonneg (iteratedFDeriv ℝ 0 f x)).trans (hfb 0 (Nat.zero_le m))
  have hC : 0 ≤ C := by simpa using (norm_nonneg (iteratedFDeriv ℝ 0 g x)).trans (hgb 0 (Nat.zero_le m))
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  intro i hi
  have hle := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (hf.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) (hg.of_le (by simp : (i : ℕ∞ω) ≤ ∞)) x (n := i) le_rfl
  refine hle.trans ?_
  calc ∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a f x‖ * ‖iteratedFDeriv ℝ (i - a) g x‖
      ≤ ∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) * (B * t ^ (a - k)) * (C * t ^ (i - a - k)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb a (by omega)) (by positivity))
          (hgb (i - a) (by omega)) (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hB (pow_nonneg ht0 _)))
    _ ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (B * C * t ^ (i - k)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        have hpow : t ^ (a - k) * t ^ (i - a - k) ≤ t ^ (i - k) := by
          rw [← pow_add]; exact pow_le_pow_right₀ ht (by omega)
        calc (i.choose a : ℝ) * (B * t ^ (a - k)) * (C * t ^ (i - a - k))
            = (i.choose a : ℝ) * (B * C) * (t ^ (a - k) * t ^ (i - a - k)) := by ring
          _ ≤ (i.choose a : ℝ) * (B * C) * t ^ (i - k) :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity) (mul_nonneg hB hC))
          _ = (i.choose a : ℝ) * (B * C * t ^ (i - k)) := by ring
    _ = 2 ^ i * B * C * t ^ (i - k) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]; ring
    _ ≤ (2 ^ m * B * C) * t ^ (i - k) := by gcongr; norm_num

lemma exp_tame_bound (m k : ℕ) :
    ∃ M : ℝ → ℝ, (∀ b, 1 ≤ b → 1 ≤ M b) ∧
      ∀ {f : R n → ℝ} {x : R n} {B t : ℝ},
        ContDiff ℝ ∞ f → 1 ≤ t → 1 ≤ B →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => Real.exp (f y)) x‖ ≤
          M B * Real.exp B * t ^ (i - k) := by
  obtain ⟨M₀, hM₀_one, hM₀⟩ := comp_tame_bound (n := n) (F := ℝ) (G := ℝ) (k := k) m
  refine ⟨M₀, hM₀_one, fun {f x B t} hf ht hB hfb i hi => ?_⟩
  have hfx : f x ≤ B := by
    have h0 := hfb 0 (Nat.zero_le m)
    rw [norm_iteratedFDeriv_zero, Nat.zero_sub, pow_zero, mul_one, Real.norm_eq_abs] at h0
    exact (abs_le.mp h0).2
  have hexp_iter (a : ℕ) : iteratedDeriv a Real.exp = Real.exp := by
    induction a with
    | zero => simp
    | succ a ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  have hctrl : Control m Real.exp (f x) (Real.exp B) := fun a _ => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hexp_iter, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hfx
  exact hM₀ (reg_of_global hf x) (reg_of_global Real.contDiff_exp _) ht hB hfb hctrl i hi

lemma inv_tame_bound (m k : ℕ) :
    ∃ M : ℝ → ℝ → ℝ, (∀ c b, 0 < c → 1 ≤ b → 1 ≤ M c b) ∧
      ∀ {f : R n → ℝ} {x : R n} {c B t : ℝ},
        ContDiff ℝ ∞ f → 0 < c → c ≤ |f x| → 1 ≤ t → 1 ≤ B →
        (∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ B * t ^ (i - k)) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => (f y)⁻¹) x‖ ≤
          M c B * t ^ (i - k) := by
  obtain ⟨M₀, hM₀_one, hM₀⟩ := comp_tame_bound (n := n) (F := ℝ) (G := ℝ) (k := k) m
  refine ⟨fun c b => M₀ b * max 1 ((m.factorial : ℝ) * max 1 (c⁻¹ ^ (m + 1))),
    fun c b _ hb => one_le_mul_of_one_le_of_one_le (hM₀_one b hb) (le_max_left _ _),
    fun {f x c B t} hf hc hcx ht hB hfb i hi => ?_⟩
  have hne : f x ≠ 0 := fun h => by rw [h, abs_zero] at hcx; linarith
  have hinv_iter (a : ℕ) (r : ℝ) (hr : r ≠ 0) :
      iteratedDeriv a (fun z : ℝ => z⁻¹) r = (-1 : ℝ) ^ a * (a.factorial : ℝ) * r⁻¹ ^ (a + 1) := by
    induction a generalizing r with
    | zero => simp
    | succ a ih =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv a (fun z : ℝ => z⁻¹) =ᶠ[𝓝 r]
          fun z : ℝ => (-1 : ℝ) ^ a * (a.factorial : ℝ) * z⁻¹ ^ (a + 1) :=
        Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) fun z hz => ih z hz
      rw [hev.deriv_eq]
      have hd : deriv (fun z : ℝ => (-1 : ℝ) ^ a * (a.factorial : ℝ) * z⁻¹ ^ (a + 1)) r =
          (-1 : ℝ) ^ a * (a.factorial : ℝ) * (((a + 1 : ℕ) : ℝ) * r⁻¹ ^ a * -(r ^ 2)⁻¹) :=
        (((hasDerivAt_inv hr).pow (a + 1)).const_mul ((-1 : ℝ) ^ a * (a.factorial : ℝ))).deriv
      rw [hd, Nat.factorial_succ]; push_cast
      have hpow : r⁻¹ ^ a * (-(r ^ 2)⁻¹) = -(r⁻¹ ^ (a + 2)) := by
        rw [inv_pow, inv_pow]; field_simp [hr]; ring
      calc (-1 : ℝ) ^ a * (a.factorial : ℝ) * (((a : ℝ) + 1) * r⁻¹ ^ a * -(r ^ 2)⁻¹)
          = (-1 : ℝ) ^ a * (a.factorial : ℝ) * ((a : ℝ) + 1) * (r⁻¹ ^ a * -(r ^ 2)⁻¹) := by ring
        _ = (-1 : ℝ) ^ a * (a.factorial : ℝ) * ((a : ℝ) + 1) * -(r⁻¹ ^ (a + 2)) := by rw [hpow]
        _ = (-1 : ℝ) ^ (a + 1) * (((a : ℝ) + 1) * (a.factorial : ℝ)) * r⁻¹ ^ (a + 1 + 1) := by
            rw [pow_succ]; ring
  have hctrl : Control m (fun z : ℝ => z⁻¹) (f x)
      (max 1 ((m.factorial : ℝ) * max 1 (c⁻¹ ^ (m + 1)))) := by
    intro a ha
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hinv_iter a (f x) hne, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ a.factorial), abs_pow, abs_inv]
    have h1 : (a.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
    have h2 : |f x|⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcx
    have h3 : |f x|⁻¹ ^ (a + 1) ≤ max 1 (c⁻¹ ^ (m + 1)) := by
      have hp : |f x|⁻¹ ^ (a + 1) ≤ c⁻¹ ^ (a + 1) := pow_le_pow_left₀ (by positivity) h2 _
      rcases le_or_gt 1 c⁻¹ with hc1 | hc1
      · exact (hp.trans (pow_le_pow_right₀ hc1 (by omega))).trans (le_max_right _ _)
      · exact (hp.trans (pow_le_one₀ (by positivity) hc1.le)).trans (le_max_left _ _)
    exact (mul_le_mul h1 h3 (by positivity) (by positivity)).trans (le_max_right _ _)
  have hreg_inv : Reg (fun z : ℝ => z⁻¹) (f x) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun z hz => contDiffAt_inv ℝ hz
  have hres := hM₀ (reg_of_global hf x) hreg_inv ht hB hfb hctrl i hi
  simpa only [Function.comp_def, mul_assoc] using hres

end Gromov.EqualMetrics.TameCalc
end
