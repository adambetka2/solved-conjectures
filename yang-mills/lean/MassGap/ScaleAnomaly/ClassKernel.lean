module

public import MassGap.QuantumRigidity.LoopEquations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift

namespace YMMassGap.ScaleAnomaly

section AxisMoments

def axisPart (h : SU2) : ℝ := h.1 0 ^ 2 + h.1 1 ^ 2

lemma continuous_axisPart : Continuous axisPart :=
  ((continuous_su2_coord 0).pow 2).add ((continuous_su2_coord 1).pow 2)

lemma axisPart_mem (h : SU2) : 0 ≤ axisPart h ∧ axisPart h ≤ 1 := by
  have := h.2
  unfold axisPart
  constructor <;> nlinarith [sq_nonneg (h.1 0), sq_nonneg (h.1 1), sq_nonneg (h.1 2), sq_nonneg (h.1 3)]

lemma integrable_su2 {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma rotPath_left_deriv (i : Fin 3) (u : SU2) (k : Fin 4) :
    HasDerivAt (fun t : ℝ => (rotPath i t * u).1 k) (SU2.qmul (fun l => if l = i.succ then 1 else 0) u.1 k) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have key : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => Real.cos t * a + Real.sin t * b) b 0 := fun a b => by
    exact ((hc.mul_const a).add (hs.mul_const b)).congr_deriv (by ring)
  have hfun : (fun t : ℝ => (rotPath i t * u).1 k) = fun t => Real.cos t * u.1 k +
      Real.sin t * SU2.qmul (fun l => if l = i.succ then 1 else 0) u.1 k := by
    funext t
    change SU2.qmul (rotPath i t).1 u.1 k = _
    fin_cases i <;> fin_cases k <;> simp [rotPath, SU2.qmul] <;> ring
  rw [hfun]
  exact key _ _

lemma axis_moment_step (n : ℕ) :
    ((n : ℝ) + 2) * ∫ h, axisPart h ^ (n + 1) ∂su2Haar = ((n : ℝ) + 1) * ∫ h, axisPart h ^ n ∂su2Haar := by
  let w1 : SU2 → ℝ := fun h => h.1 0 * h.1 2 - h.1 1 * h.1 3
  let w2 : SU2 → ℝ := fun h => h.1 0 * h.1 3 + h.1 1 * h.1 2
  have c := continuous_su2_coord
  have hw1 : Continuous w1 := ((c 0).mul (c 2)).sub ((c 1).mul (c 3))
  have hw2 : Continuous w2 := ((c 0).mul (c 3)).add ((c 1).mul (c 2))
  have hp := continuous_axisPart
  have hww : ∀ h, w1 h ^ 2 + w2 h ^ 2 = axisPart h * (1 - axisPart h) := fun h => by
    have := h.2
    simp only [w1, w2, axisPart]
    have h2 : h.1 2 ^ 2 + h.1 3 ^ 2 = 1 - (h.1 0 ^ 2 + h.1 1 ^ 2) := by linarith
    calc _ = (h.1 0 ^ 2 + h.1 1 ^ 2) * (h.1 2 ^ 2 + h.1 3 ^ 2) := by ring
      _ = _ := by rw [h2]
  have ibp : ∀ (i : Fin 3) (w : SU2 → ℝ), Continuous w →
      (∀ u, HasDerivAt (fun t : ℝ => w (rotPath i t * u)) (2 * axisPart u - 1) 0) →
      (∀ u, HasDerivAt (fun t : ℝ => axisPart (rotPath i t * u)) (-2 * w u) 0) →
      ∫ h, ((2 * axisPart h - 1) * axisPart h ^ n -
        2 * n * (w h ^ 2 * axisPart h ^ (n - 1))) ∂su2Haar = 0 := by
    intro i w hw dw dp
    refine QuantumRigidity.LoopEquations.su2Haar_left_ibp i (G := fun h => w h * axisPart h ^ n)
      (hw.mul (hp.pow n)) ((((continuous_const.mul hp).sub continuous_const).mul (hp.pow n)).sub
        (continuous_const.mul ((hw.pow 2).mul (hp.pow (n - 1))))) fun u => ?_
    have h0 : rotPath i 0 * u = u := by
      have : rotPath i 0 = 1 := by
        apply Subtype.ext; funext k
        change (rotPath i 0).1 k = SU2.qone k
        fin_cases i <;> fin_cases k <;> simp [rotPath, SU2.qone]
      rw [this, one_mul]
    have h := (dw u).mul ((dp u).pow n)
    simp only [h0] at h
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, h0]
    ring
  have hd1 := ibp 1 w1 hw1 (fun u => by
      have e := fun k => rotPath_left_deriv 1 u k
      have h0 : ∀ k, (rotPath 1 0 * u).1 k = u.1 k := fun k => by
        change SU2.qmul (rotPath 1 0).1 u.1 k = _
        fin_cases k <;> simp [rotPath, SU2.qmul]
      have h := ((e 0).mul (e 2)).sub ((e 1).mul (e 3))
      refine h.congr_deriv ?_
      have := u.2
      simp only [h0, SU2.qmul, axisPart]
      simp
      linarith)
    (fun u => by
      have e := fun k => rotPath_left_deriv 1 u k
      have h0 : ∀ k, (rotPath 1 0 * u).1 k = u.1 k := fun k => by
        change SU2.qmul (rotPath 1 0).1 u.1 k = _
        fin_cases k <;> simp [rotPath, SU2.qmul]
      have h := ((e 0).pow 2).add ((e 1).pow 2)
      refine h.congr_deriv ?_
      simp only [h0, SU2.qmul, w1]
      simp
      ring)
  have hd2 := ibp 2 w2 hw2 (fun u => by
      have e := fun k => rotPath_left_deriv 2 u k
      have h0 : ∀ k, (rotPath 2 0 * u).1 k = u.1 k := fun k => by
        change SU2.qmul (rotPath 2 0).1 u.1 k = _
        fin_cases k <;> simp [rotPath, SU2.qmul]
      have h := ((e 0).mul (e 3)).add ((e 1).mul (e 2))
      refine h.congr_deriv ?_
      have := u.2
      simp only [h0, SU2.qmul, axisPart]
      simp
      linarith)
    (fun u => by
      have e := fun k => rotPath_left_deriv 2 u k
      have h0 : ∀ k, (rotPath 2 0 * u).1 k = u.1 k := fun k => by
        change SU2.qmul (rotPath 2 0).1 u.1 k = _
        fin_cases k <;> simp [rotPath, SU2.qmul]
      have h := ((e 0).pow 2).add ((e 1).pow 2)
      refine h.congr_deriv ?_
      simp only [h0, SU2.qmul, w2]
      simp
      ring)
  have hI : ∀ (w : SU2 → ℝ), Continuous w → Integrable (fun h => (2 * axisPart h - 1) * axisPart h ^ n -
        2 * n * (w h ^ 2 * axisPart h ^ (n - 1))) su2Haar := fun w hw =>
    integrable_su2 ((((continuous_const.mul hp).sub continuous_const).mul (hp.pow n)).sub
      (continuous_const.mul ((hw.pow 2).mul (hp.pow (n - 1)))))
  have hsum := integral_add (hI w1 hw1) (hI w2 hw2)
  rw [hd1, hd2, add_zero] at hsum
  have hpt : ∀ h, ((2 * axisPart h - 1) * axisPart h ^ n - 2 * n * (w1 h ^ 2 * axisPart h ^ (n - 1))) +
      ((2 * axisPart h - 1) * axisPart h ^ n - 2 * n * (w2 h ^ 2 * axisPart h ^ (n - 1))) =
      (2 * n + 4) * axisPart h ^ (n + 1) - (2 * n + 2) * axisPart h ^ n := by
    intro h
    have h1 : 2 * (n : ℝ) * (w1 h ^ 2 * axisPart h ^ (n - 1)) + 2 * n * (w2 h ^ 2 * axisPart h ^ (n - 1)) =
        2 * n * (axisPart h ^ n * (1 - axisPart h)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h2 : axisPart h ^ n = axisPart h * axisPart h ^ (n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        rw [← mul_add, ← add_mul, hww, h2]; ring
    rw [pow_succ (axisPart h) n]
    linarith [h1]
  simp_rw [hpt] at hsum
  have hi : ∀ m : ℕ, Integrable (fun h => axisPart h ^ m) su2Haar := fun m => integrable_su2 (hp.pow m)
  rw [integral_sub ((hi (n + 1)).const_mul _) ((hi n).const_mul _),
    integral_const_mul, integral_const_mul] at hsum
  linarith

lemma axis_moment (n : ℕ) : ∫ h, axisPart h ^ n ∂su2Haar = 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := axis_moment_step n
    rw [ih] at h
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp at h ⊢
    linarith

lemma axis_exp (c : ℝ) : c * ∫ h, Real.exp (c * axisPart h) ∂su2Haar = Real.exp c - 1 := by
  let f : ℕ → SU2 → ℝ := fun n h => (c * axisPart h) ^ n / (n.factorial : ℝ)
  have hf : ∀ n, Continuous (f n) := fun n => ((continuous_const.mul continuous_axisPart).pow n).div_const _
  have hbd : ∀ n h, ‖f n h‖ ≤ |c| ^ n / (n.factorial : ℝ) := fun n h => by
    obtain ⟨h0, h1⟩ := axisPart_mem h
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_nonneg h0,
      abs_of_pos (by positivity : (0 : ℝ) < n.factorial)]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg c) h1
  have hsum : HasSum (fun n => ∫ h, f n h ∂su2Haar) (∫ h, Real.exp (c * axisPart h) ∂su2Haar) := by
    have h := hasSum_integral_of_summable_integral_norm (μ := su2Haar) (F := f)
      (fun n => integrable_su2 (hf n)) (by
        refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
          (Real.summable_pow_div_factorial |c|)
        refine (integral_mono (integrable_su2 (hf n)).norm (integrable_const _) (hbd n)).trans_eq ?_
        simp)
    have h2 : ∀ h, ∑' n, f n h = Real.exp (c * axisPart h) := fun h => by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
    simpa only [h2] using h
  have hterm : ∀ n, c * ∫ h, f n h ∂su2Haar = c ^ (n + 1) / ((n + 1).factorial : ℝ) := fun n => by
    simp only [f, mul_pow, mul_div_right_comm]
    rw [integral_const_mul, axis_moment, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have h1 := hsum.mul_left c
  simp only [hterm] at h1
  have h2 : HasSum (fun n : ℕ => c ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp c - 1) := by
    have h3 : HasSum (fun n : ℕ => c ^ n / (n.factorial : ℝ)) (Real.exp c) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp c
    have h4 := (hasSum_nat_add_iff' 1).mpr h3
    simpa using h4
  exact h1.unique h2

def shc (y : ℝ) : ℝ := if y = 0 then 1 else Real.sinh y / y

lemma axis_shc (y : ℝ) : ∫ h, Real.exp (y * (2 * axisPart h - 1)) ∂su2Haar = shc y := by
  unfold shc
  split_ifs with hy
  · simp [hy]
  · have h := axis_exp (2 * y)
    have h1 : ∀ h : SU2, Real.exp (y * (2 * axisPart h - 1)) = Real.exp (-y) * Real.exp (2 * y * axisPart h) :=
      fun h => by rw [← Real.exp_add]; congr 1; ring
    simp_rw [h1]
    rw [integral_const_mul, eq_div_iff hy, Real.sinh_eq]
    have h2 : Real.exp (-y) * Real.exp (2 * y) = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
    calc _ = Real.exp (-y) * (2 * y * ∫ h, Real.exp (2 * y * axisPart h) ∂su2Haar) / 2 := by ring
      _ = _ := by rw [h, mul_sub, h2]; ring

lemma shc_neg (y : ℝ) : shc (-y) = shc y := by
  unfold shc
  by_cases h : y = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), Real.sinh_neg, neg_div_neg_eq]

lemma continuous_axisExp (y : ℝ) : Continuous fun h : SU2 => Real.exp (y * (2 * axisPart h - 1)) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_const.mul continuous_axisPart).sub continuous_const))

lemma shc_eq_cosh (y : ℝ) : shc y = ∫ h, Real.cosh (y * (2 * axisPart h - 1)) ∂su2Haar := by
  have h1 := axis_shc y
  have h2 := axis_shc (-y)
  rw [shc_neg] at h2
  have h3 := integral_add (integrable_su2 (continuous_axisExp y)) (integrable_su2 (continuous_axisExp (-y)))
  rw [h1, h2] at h3
  have h4 : ∀ h : SU2, Real.cosh (y * (2 * axisPart h - 1)) =
      (Real.exp (y * (2 * axisPart h - 1)) + Real.exp (-y * (2 * axisPart h - 1))) / 2 := fun h => by
    rw [Real.cosh_eq, neg_mul]
  simp_rw [h4]
  rw [integral_div, h3]
  ring

lemma shc_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : shc a ≤ shc b := by
  rw [shc_eq_cosh, shc_eq_cosh]
  have hc : ∀ y : ℝ, Continuous fun h : SU2 => Real.cosh (y * (2 * axisPart h - 1)) := fun y =>
    Real.continuous_cosh.comp (continuous_const.mul ((continuous_const.mul continuous_axisPart).sub continuous_const))
  refine integral_mono (integrable_su2 (hc a)) (integrable_su2 (hc b)) fun h => ?_
  refine Real.cosh_le_cosh.mpr ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)

lemma shc_shift (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : Real.exp (-b) * shc a ≤ shc (a - b) := by
  rw [← axis_shc a, ← axis_shc (a - b), ← integral_const_mul]
  refine integral_mono ((integrable_su2 (continuous_axisExp a)).const_mul _)
    (integrable_su2 (continuous_axisExp (a - b))) fun h => ?_
  obtain ⟨h0, h1⟩ := axisPart_mem h
  dsimp only
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

lemma shc_pos (y : ℝ) : 0 < shc y := by
  rw [← axis_shc y]
  have h : Real.exp (-|y|) ≤ ∫ h, Real.exp (y * (2 * axisPart h - 1)) ∂su2Haar := by
    have hm := integral_mono (μ := su2Haar) (integrable_const (Real.exp (-|y|)))
      (integrable_su2 (continuous_axisExp y)) fun h => by
        obtain ⟨h0, h1⟩ := axisPart_mem h
        refine Real.exp_le_exp.mpr (neg_le_of_abs_le ?_)
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg y) (abs_le.mpr ⟨by linarith, by linarith⟩)
    simpa using hm
  exact lt_of_lt_of_le (Real.exp_pos _) h

lemma exp_le_shc {y : ℝ} (hy : 0 ≤ y) : Real.exp y ≤ (1 + 2 * y) * shc y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [shc]
  · unfold shc
    rw [ite_eq_right hy.ne', Real.sinh_eq, ← mul_div_assoc, le_div_iff₀ hy]
    have h1 := Real.add_one_le_exp (2 * y)
    have h2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos (-y)
    have h5 : (2 * y + 1) * Real.exp (-y) ≤ Real.exp y := by
      calc (2 * y + 1) * Real.exp (-y) ≤ Real.exp (2 * y) * Real.exp (-y) :=
            mul_le_mul_of_nonneg_right h1 h4.le
        _ = Real.exp y := by rw [h2, mul_assoc, h3, mul_one]
    nlinarith

end AxisMoments

section ClassFunction

def torus (s r : ℝ) (h : s ^ 2 + r ^ 2 = 1) : SU2 :=
  ⟨fun k => if k = 0 then s else if k = 1 then r else 0, by simp; linarith⟩

lemma exists_torus_conj (W : SU2) :
    ∃ g : SU2, W = g * torus (SU2.normTrace W) (√(1 - SU2.normTrace W ^ 2))
      (by rw [Real.sq_sqrt (by nlinarith [abs_le.mp (SU2.abs_normTrace_le_one W)])]; ring) * g⁻¹ := by
  have hs1 : 0 ≤ 1 - SU2.normTrace W ^ 2 := by nlinarith [abs_le.mp (SU2.abs_normTrace_le_one W)]
  set r : ℝ := √(1 - SU2.normTrace W ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - W.1 0 ^ 2 := Real.sq_sqrt hs1
  have hW := W.2
  have hsum : W.1 1 ^ 2 + W.1 2 ^ 2 + W.1 3 ^ 2 = r ^ 2 := by linarith
  suffices H : ∃ g : SU2, W * g = g * torus (SU2.normTrace W) r (by rw [hr2]; unfold SU2.normTrace; ring) by
    obtain ⟨g, hg⟩ := H
    exact ⟨g, by rw [← hg, mul_inv_cancel_right]⟩
  by_cases h1 : r + W.1 1 = 0
  · have h23 : W.1 2 ^ 2 + W.1 3 ^ 2 = 0 := by
      have : W.1 1 = -r := by linarith
      rw [this] at hsum; linarith
    have h2 : W.1 2 = 0 := by nlinarith [sq_nonneg (W.1 2), sq_nonneg (W.1 3)]
    have h3 : W.1 3 = 0 := by nlinarith [sq_nonneg (W.1 2), sq_nonneg (W.1 3)]
    refine ⟨⟨fun k => if k = 2 then 1 else 0, by simp⟩, ?_⟩
    apply Subtype.ext; funext k
    change SU2.qmul W.1 _ k = SU2.qmul _ _ k
    fin_cases k <;> simp [SU2.qmul, torus, SU2.normTrace, h2, h3] <;> linarith
  · have hpos : 0 < r + W.1 1 := by
      have h2 : W.1 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (W.1 2), sq_nonneg (W.1 3)]
      have h3 := abs_le.mp (abs_le_of_sq_le_sq h2 hr0)
      exact lt_of_le_of_ne (by linarith [h3.1]) (Ne.symm h1)
    have hN2 : 0 < (r + W.1 1) ^ 2 + W.1 2 ^ 2 + W.1 3 ^ 2 := by positivity
    set N : ℝ := √((r + W.1 1) ^ 2 + W.1 2 ^ 2 + W.1 3 ^ 2)
    have hN : 0 < N := Real.sqrt_pos.mpr hN2
    have hNsq : N ^ 2 = (r + W.1 1) ^ 2 + W.1 2 ^ 2 + W.1 3 ^ 2 := Real.sq_sqrt hN2.le
    refine ⟨⟨fun k => if k = 0 then (r + W.1 1) / N else if k = 1 then 0 else
      if k = 2 then -W.1 3 / N else W.1 2 / N, ?_⟩, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
      have : N ≠ 0 := hN.ne'
      field_simp
      linarith [hNsq]
    · apply Subtype.ext; funext k
      change SU2.qmul W.1 _ k = SU2.qmul _ _ k
      have : N ≠ 0 := hN.ne'
      fin_cases k <;> simp [SU2.qmul, torus, SU2.normTrace] <;> field_simp <;> nlinarith [hsum]

def classFn (β φ s : ℝ) : ℝ := Real.exp (β * Real.cos φ * s) * shc (β * Real.sin φ * √(1 - s ^ 2))

lemma classFn_pos (β φ s : ℝ) : 0 < classFn β φ s := mul_pos (Real.exp_pos _) (shc_pos _)

lemma classFn_zero (β s : ℝ) : classFn β 0 s = Real.exp (β * s) := by simp [classFn, shc]

lemma classFn_neg (β φ s : ℝ) : classFn β (-φ) s = classFn β φ s := by
  unfold classFn
  rw [Real.cos_neg, Real.sin_neg, show β * -Real.sin φ * √(1 - s ^ 2) = -(β * Real.sin φ * √(1 - s ^ 2)) by ring,
    shc_neg]

lemma classFn_pi (β s : ℝ) : classFn β Real.pi s = Real.exp (-(β * s)) := by
  simp [classFn, shc]

lemma continuous_shc : Continuous shc := by
  have h : Continuous fun y : ℝ => ∫ h in Set.univ, Real.cosh (y * (2 * axisPart h - 1)) ∂su2Haar := by
    refine continuous_parametric_integral_of_continuous
      (f := fun (y : ℝ) (h : SU2) => Real.cosh (y * (2 * axisPart h - 1))) ?_ isCompact_univ
    exact Real.continuous_cosh.comp (continuous_fst.mul
      ((continuous_const.mul (continuous_axisPart.comp continuous_snd)).sub continuous_const))
  rw [Measure.restrict_univ] at h
  exact (funext shc_eq_cosh : shc = _) ▸ h

lemma continuous_classFn (β φ : ℝ) : Continuous (classFn β φ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_shc.comp (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt))

theorem class_integral (β φ : ℝ) (W : SU2) :
    ∫ h : SU2, Real.exp (β * SU2.normTrace (h * rotPath 0 φ * h⁻¹ * W)) ∂su2Haar =
      classFn β φ (SU2.normTrace W) := by
  obtain ⟨g, hg⟩ := exists_torus_conj W
  set s := SU2.normTrace W
  set r := √(1 - s ^ 2)
  have hcomp : ∀ h : SU2, SU2.normTrace (h * rotPath 0 φ * h⁻¹ * W) =
      SU2.normTrace (g⁻¹ * h * rotPath 0 φ * (g⁻¹ * h)⁻¹ * (g⁻¹ * W * g)) := fun h => by
    rw [← SU2.normTrace_conj g⁻¹]
    congr 1; group
  have hcoord : ∀ h : SU2, SU2.normTrace (h * rotPath 0 φ * h⁻¹ * (g⁻¹ * W * g)) =
      Real.cos φ * s - Real.sin φ * r * (2 * axisPart h - 1) := by
    intro h
    have h1 : g⁻¹ * W * g = torus s r (by
        rw [Real.sq_sqrt (by nlinarith [abs_le.mp (SU2.abs_normTrace_le_one W)])]; ring) := by
      conv_lhs => rw [hg]
      group
      rfl
    rw [h1]
    have hh := h.2
    change SU2.qmul (SU2.qmul (SU2.qmul h.1 (rotPath 0 φ).1) (SU2.qconj h.1)) _ 0 = _
    simp only [SU2.qmul, SU2.qconj, rotPath, torus, axisPart]
    simp
    have e1 : h.1 2 ^ 2 = 1 - h.1 0 ^ 2 - h.1 1 ^ 2 - h.1 3 ^ 2 := by linarith
    ring_nf
    rw [e1]
    ring
  have hleft := integral_su2Haar_mul_left g⁻¹
    (fun h => Real.exp (β * SU2.normTrace (h * rotPath 0 φ * h⁻¹ * (g⁻¹ * W * g))))
  calc ∫ h : SU2, Real.exp (β * SU2.normTrace (h * rotPath 0 φ * h⁻¹ * W)) ∂su2Haar
      = ∫ h : SU2, Real.exp (β * SU2.normTrace (h * rotPath 0 φ * h⁻¹ * (g⁻¹ * W * g))) ∂su2Haar := by
        rw [← hleft]
        congr 1; funext h
        rw [hcomp]
    _ = ∫ h : SU2, Real.exp (β * Real.cos φ * s) * Real.exp (-(β * Real.sin φ * r) * (2 * axisPart h - 1))
          ∂su2Haar := by
        congr 1; funext h
        rw [hcoord, ← Real.exp_add]; congr 1; ring
    _ = _ := by
        rw [integral_const_mul, axis_shc, shc_neg]
        rfl

theorem class_min {β c σ s : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (hc : c ^ 2 + σ ^ 2 = 1) (hs0 : -1 ≤ s) (hs : s ≤ c) :
    Real.exp (-(β * (1 - c) * c)) * shc (β * σ ^ 2) ≤
      Real.exp (-(β * (1 - c) * s)) * shc (β * σ * √(1 - s ^ 2)) := by
  have hc1 : c ≤ 1 := by nlinarith
  have hc2 : -1 ≤ c := by nlinarith
  have hs2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  set r := √(1 - s ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hs2
  have hfirst : Real.exp (-(β * (1 - c) * c)) ≤ Real.exp (-(β * (1 - c) * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs (mul_nonneg hβ (by linarith))))
  rcases le_or_gt σ r with h | h
  · refine mul_le_mul hfirst (shc_mono (by positivity) ?_) (shc_pos _).le (Real.exp_pos _).le
    nlinarith [mul_nonneg hβ hσ]
  · have hb : 0 ≤ β * σ * (σ - r) := mul_nonneg (mul_nonneg hβ hσ) (by linarith)
    have hshift := shc_shift (β * σ ^ 2) hb
    rw [show β * σ ^ 2 - β * σ * (σ - r) = β * σ * r by ring] at hshift
    have hkey : σ * (σ - r) ≤ (1 - c) * (c - s) := by
      have h1 : (σ - r) * (σ + r) = (c - s) * (-(s + c)) := by nlinarith
      have h2 : (σ - r) ^ 2 ≤ (σ - r) * (σ + r) := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 1 + s)]
    calc Real.exp (-(β * (1 - c) * c)) * shc (β * σ ^ 2)
        ≤ Real.exp (-(β * (1 - c) * s)) * (Real.exp (-(β * σ * (σ - r))) * shc (β * σ ^ 2)) := by
          rw [← mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (shc_pos _).le
          nlinarith [mul_le_mul_of_nonneg_left hkey hβ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift (Real.exp_pos _).le

def classRate (β η : ℝ) : ℝ := Real.exp (β * η * (1 - η)) / shc (β * η * (2 - η))

lemma classRate_pos (β η : ℝ) : 0 < classRate β η := div_pos (Real.exp_pos _) (shc_pos _)

lemma one_le_classRate_mul {β η s : ℝ} (hβ : 0 ≤ β) (h0 : 0 ≤ η) (h2 : η ≤ 2) (hs0 : -1 ≤ s) (hs : η ≤ 1 - s) :
    1 ≤ classRate β η * (Real.exp (-(β * s)) * classFn β (Real.arccos (1 - η)) s) := by
  have hcos : Real.cos (Real.arccos (1 - η)) = 1 - η := Real.cos_arccos (by linarith) (by linarith)
  have hsin0 : 0 ≤ Real.sin (Real.arccos (1 - η)) := Real.sin_arccos (1 - η) ▸ Real.sqrt_nonneg _
  have hsq : (1 - η) ^ 2 + Real.sin (Real.arccos (1 - η)) ^ 2 = 1 := by
    rw [← hcos]; simpa [hcos] using Real.cos_sq_add_sin_sq (Real.arccos (1 - η))
  have hmin := class_min hβ hsin0 hsq hs0 (by linarith : s ≤ 1 - η)
  have hσ2 : Real.sin (Real.arccos (1 - η)) ^ 2 = η * (2 - η) := by linarith [hsq]
  rw [hσ2] at hmin
  have hform : Real.exp (-(β * s)) * classFn β (Real.arccos (1 - η)) s =
      Real.exp (-(β * (1 - (1 - η)) * s)) * shc (β * Real.sin (Real.arccos (1 - η)) * √(1 - s ^ 2)) := by
    unfold classFn
    rw [hcos, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hform]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (classRate_pos β η).le)
  unfold classRate
  have hp := (shc_pos (β * η * (2 - η))).ne'
  rw [show β * (η * (2 - η)) = β * η * (2 - η) by ring, div_mul_eq_mul_div, ← mul_assoc, ← Real.exp_add,
    show β * η * (1 - η) + -(β * (1 - (1 - η)) * (1 - η)) = 0 by ring, Real.exp_zero, one_mul, div_self hp]

theorem classRate_le {β η : ℝ} (hβ : 0 ≤ β) (h0 : 0 ≤ η) (h2 : η ≤ 2) :
    classRate β η ≤ (1 + 4 * (β * η)) * Real.exp (-(β * η)) := by
  have hy : 0 ≤ β * η * (2 - η) := mul_nonneg (mul_nonneg hβ h0) (by linarith)
  have h := exp_le_shc hy
  unfold classRate
  rw [div_le_iff₀ (shc_pos _)]
  have hx : 0 ≤ β * η := mul_nonneg hβ h0
  calc Real.exp (β * η * (1 - η)) = Real.exp (-(β * η)) * Real.exp (β * η * (2 - η)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(β * η)) * ((1 + 2 * (β * η * (2 - η))) * shc (β * η * (2 - η))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ Real.exp (-(β * η)) * ((1 + 4 * (β * η)) * shc (β * η * (2 - η))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (shc_pos _).le) (Real.exp_pos _).le
        nlinarith [mul_nonneg hx h0]
    _ = _ := by ring

end ClassFunction

end YMMassGap.ScaleAnomaly
