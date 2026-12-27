module

public import MassGap.QuantumRigidity.WilsonGramFrame
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MeasureTheory Real Set Finset Filter Matrix
open scoped BigOperators Classical RealInnerProductSpace
open YMMassGap.VolumeGap
open Gromov.Quantum.ThermalScale

namespace YMMassGap.WilsonLocalTaylor

def expTaylor (d : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (d+1), x^k / k.factorial

private theorem exp_iterated (k : ℕ) :
    iteratedDeriv k Real.exp = Real.exp := by
  simpa using iteratedDeriv_exp_const_mul k (1:ℝ)

theorem expTaylor_nonneg {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    0 ≤ expTaylor d x := by
  unfold expTaylor
  exact Finset.sum_nonneg fun k _ => by positivity

theorem expTaylor_tail {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) (d : ℕ) :
    0 ≤ Real.exp x - expTaylor d x ∧
      Real.exp x - expTaylor d x ≤ (B^(d+1)/(d+1).factorial) * Real.exp x := by
  by_cases hx0 : (0:ℝ)=x
  · subst x
    have hz : expTaylor d 0 = 1 := by
      unfold expTaylor
      rw [Finset.sum_range_succ']
      simp
    rw [hz, Real.exp_zero, sub_self]
    have hB0 : 0 ≤ B := hB
    exact ⟨le_rfl, by positivity⟩
  have hf : ContDiffOn ℝ (d+1 : ℕ) Real.exp (uIcc 0 x) :=
    Real.contDiff_exp.contDiffOn
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx0 hf
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.exp (uIcc 0 x) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx0)
      Real.contDiff_exp.contDiffAt left_mem_uIcc, exp_iterated, Real.exp_zero]
  have htay : taylorWithinEval Real.exp d (uIcc 0 x) 0 x = expTaylor d x := by
    rw [taylor_within_apply]
    simp [expTaylor, hwithin, div_eq_mul_inv, mul_comm]
  rw [htay, exp_iterated, sub_zero] at he
  rw [he]
  have hyx : y ≤ x := by
    change min 0 x < y ∧ y < max 0 x at hy
    simpa [max_eq_right hx] using hy.2.le
  constructor
  · positivity
  · calc
      _ ≤ Real.exp x * B^(d+1)/(d+1).factorial :=
        div_le_div_of_nonneg_right
          (mul_le_mul (Real.exp_le_exp.mpr hyx) (pow_le_pow_left₀ hx hB _)
            (pow_nonneg hx _) (Real.exp_pos x).le) (Nat.cast_nonneg _)
      _ = _ := by ring

theorem relative_kernel_opNorm {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K D : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hD : Continuous (fun p : X × X => D p.1 p.2))
    {ε : ℝ} (hε : 0 ≤ ε) (hKn : ∀ x y, 0 ≤ K x y)
    (hbound : ∀ x y, |D x y| ≤ ε * K x y) :
    ‖kernelCLM (μ := μ) D hD‖ ≤ ε * ‖kernelCLM (μ := μ) K hK‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε (norm_nonneg _)) fun f => ?_
  let g : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hgAE : (g : X → ℝ) =ᵐ[μ] fun x => ‖f x‖ := MemLp.coeFn_toLp _
  have hgn : ‖g‖ = ‖f‖ := by
    rw [show g = (Lp.memLp f).norm.toLp (fun x => ‖f x‖) from rfl, Lp.norm_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hf1 : Integrable (fun y => f y) μ := (Lp.memLp f).integrable one_le_two
  have hint (A : X → X → ℝ) (hA : Continuous (fun p : X × X => A p.1 p.2))
      (x : X) : Integrable (fun y => A x y * f y) μ := by
    have hpair : Continuous (fun y : X => (x,y)) := continuous_const.prodMk continuous_id
    have hc : Continuous (fun y : X => A x y) := hA.comp hpair
    obtain ⟨M, hM, hMbd⟩ := exists_abs_bound hc
    exact (hf1.norm.const_mul M).mono'
      (hc.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMbd y) (abs_nonneg _))
  have hintKabs (x : X) : Integrable (fun y => K x y * ‖f y‖) μ := by
    refine ((hint K hK x).abs).congr ?_
    exact Eventually.of_forall fun y => by
      change |K x y * f y| = K x y * ‖f y‖
      rw [abs_mul, abs_of_nonneg (hKn x y), Real.norm_eq_abs]
  have hpt (x : X) : |kernelApply D hD f x| ≤ ε * kernelApply K hK g x := by
    rw [kernelApply_eq_integral, kernelApply_eq_integral]
    refine abs_integral_le_integral_abs.trans ?_
    have heq : (∫ y, K x y * g y ∂μ) = ∫ y, K x y * ‖f y‖ ∂μ := by
      exact integral_congr_ae (hgAE.mono fun y hy => by
        change K x y * g y = K x y * ‖f y‖
        rw [hy])
    rw [heq, ← integral_const_mul]
    refine integral_mono (hint D hD x).abs ((hintKabs x).const_mul ε) fun y => ?_
    rw [abs_mul, ← Real.norm_eq_abs]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hbound x y) (norm_nonneg (f y))
  have hs : ‖kernelCLM (μ := μ) D hD f‖ ^ 2 ≤
      (ε * ‖kernelCLM (μ := μ) K hK g‖)^2 := by
    rw [kernelCLM_apply, kernelCLM_apply, mul_pow, norm_sq_toLpCont, norm_sq_toLpCont,
      ← integral_const_mul]
    refine integral_mono (ci ((continuous_kernelApply D hD f).pow 2))
      (ci (continuous_const.mul ((continuous_kernelApply K hK g).pow 2))) fun x => ?_
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    simpa [sq_abs, mul_pow] using hh
  have hn := le_of_sq_le_sq hs (mul_nonneg hε (norm_nonneg _))
  calc
    _ ≤ ε * ‖kernelCLM (μ := μ) K hK g‖ := hn
    _ ≤ ε * (‖kernelCLM (μ := μ) K hK‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hε
    _ = _ := by rw [hgn]; ring


theorem factorial_half_bound {B : ℝ} (hB : 0 ≤ B) {m : ℕ}
    (hm : 0 < m) (hcut : 2*Real.exp 1*B ≤ (m : ℝ)) :
    B^m / (m.factorial : ℝ) ≤ (1/2:ℝ)^m := by
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hroot : 1 ≤ Real.sqrt (2*Real.pi*(m:ℝ)) := by
    have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [Real.pi_gt_three, hm1,
      mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three])
        (show 0 ≤ (m:ℝ)-1 by linarith)]
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hpow : 0 < ((m:ℝ)/Real.exp 1)^m := by positivity
  have hfac : ((m:ℝ)/Real.exp 1)^m ≤ (m.factorial:ℝ) :=
    (le_mul_of_one_le_left hpow.le hroot).trans (Stirling.le_factorial_stirling m)
  have hc : B ≤ ((m:ℝ)/Real.exp 1)/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ he).mpr
    nlinarith only [hcut]
  calc
    _ ≤ (((m:ℝ)/Real.exp 1)/2)^m / (m.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hB hc m) (Nat.cast_nonneg _)
    _ ≤ (((m:ℝ)/Real.exp 1)/2)^m / (((m:ℝ)/Real.exp 1)^m) :=
      div_le_div_of_nonneg_left (by positivity) hpow hfac
    _ = _ := by
      rw [← div_pow]
      congr 1
      field_simp

theorem power_loss_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℕ) :
    1-(1-ρ)^n ≤ (n:ℝ)*ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hn : (1-ρ)^n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ1) (by linarith)
    have h := mul_le_mul_of_nonneg_right hn hρ0
    nlinarith only [ih,h]

variable (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]

def localError (β : ℝ) (d : ℕ) : ℝ :=
  (2*β)^(d+1)/(d+1).factorial

theorem localError_half {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hcut : 4*Real.exp 1*β ≤ ((d+1:ℕ):ℝ)) :
    localError β d ≤ (1/2:ℝ)^(d+1) := by
  unfold localError
  exact factorial_half_bound (show 0 ≤ 2*β by positivity) (Nat.succ_pos d)
    (by linarith only [hcut])

omit [NeZero a] [NeZero b] [NeZero c] in
theorem globalError_half {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hcut : 4*Real.exp 1*β ≤ ((d+1:ℕ):ℝ)) :
    1-(1-localError β d)^(Fintype.card (EdgeRect a b c)) ≤
      (Fintype.card (EdgeRect a b c):ℝ)*(1/2:ℝ)^(d+1) := by
  have hh := localError_half hβ d hcut
  have hρ0 : 0 ≤ localError β d := by unfold localError; positivity
  have hρ : localError β d ≤ 1 := hh.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact (power_loss_le hρ0 hρ _).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

def localFactor (β : ℝ) (d : ℕ) (u v : SU2) : ℝ :=
  Real.exp (-β) * expTaylor d (β*(1+SU2.inner u v))

theorem localFactor_sandwich {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (u v : SU2) :
    0 ≤ localFactor β d u v ∧
      (1-localError β d)*Real.exp (β*SU2.inner u v) ≤ localFactor β d u v ∧
      localFactor β d u v ≤ Real.exp (β*SU2.inner u v) := by
  have hi : |SU2.inner u v| ≤ 1 := by
    rw [← normTrace_mul_inv_eq_inner]
    exact SU2.abs_normTrace_le_one _
  let z := β*(1+SU2.inner u v)
  have hz : 0 ≤ z := mul_nonneg hβ (by linarith [neg_le_of_abs_le hi])
  have hzB : z ≤ 2*β := by
    have he : 1+SU2.inner u v ≤ 2 := by linarith [le_of_abs_le hi]
    calc
      z ≤ β * 2 := mul_le_mul_of_nonneg_left he hβ
      _ = 2*β := by ring
  have htail := expTaylor_tail hz hzB d
  have hExp : Real.exp (-β) * Real.exp z = Real.exp (β*SU2.inner u v) := by
    rw [← Real.exp_add]
    congr 1; dsimp [z]; ring
  have hrem := mul_le_mul_of_nonneg_left htail.2 (Real.exp_pos (-β)).le
  have hrem0 := mul_le_mul_of_nonneg_left htail.1 (Real.exp_pos (-β)).le
  change _ ∧ _ ∧ _
  unfold localFactor localError
  change 0 ≤ Real.exp (-β)*expTaylor d z ∧ _ ∧ _
  refine ⟨mul_nonneg (Real.exp_pos _).le (expTaylor_nonneg hz d), ?_, ?_⟩
  · rw [← hExp]
    nlinarith only [hrem]
  · rw [← hExp]
    nlinarith only [hrem0]

def localUnproj (β : ℝ) (d : ℕ) (x y : SpaceRect a b c) : ℝ :=
  Real.exp ((β/2)*spAction x)*Real.exp ((β/2)*spAction y)*
    ∏ e : EdgeRect a b c, localFactor β d (x e) (y e)

def localKernel (β : ℝ) (d : ℕ) (x y : SpaceRect a b c) : ℝ :=
  ∫ g, localUnproj a b c β d x (gaugeAct g y) ∂gaugeHaar a b c

theorem unproj_sandwich {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hρ : localError β d ≤ 1) (x y : SpaceRect a b c) :
    (1-localError β d)^(Fintype.card (EdgeRect a b c)) * unprojKernel a b c β x y ≤
      localUnproj a b c β d x y ∧
      localUnproj a b c β d x y ≤ unprojKernel a b c β x y := by
  let z : EdgeRect a b c → ℝ := fun e => β * SU2.inner (x e) (y e)
  let W := Real.exp ((β/2)*spAction x)*Real.exp ((β/2)*spAction y)
  let C := 1-localError β d
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hC : 0 ≤ C := sub_nonneg.mpr hρ
  have he : unprojKernel a b c β x y = W * ∏ e, Real.exp (z e) := by
    unfold unprojKernel W
    rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [z]
    rw [← Finset.mul_sum]
    ring
  have hlow : ∏ e : EdgeRect a b c, C * Real.exp (z e) ≤
      ∏ e : EdgeRect a b c, localFactor β d (x e) (y e) :=
    Finset.prod_le_prod₀ (fun e _ => mul_nonneg hC (Real.exp_pos _).le)
      (fun e _ => (localFactor_sandwich hβ d (x e) (y e)).2.1)
  have hhi : ∏ e : EdgeRect a b c, localFactor β d (x e) (y e) ≤
      ∏ e : EdgeRect a b c, Real.exp (z e) :=
    Finset.prod_le_prod₀ (fun e _ => (localFactor_sandwich hβ d (x e) (y e)).1)
      (fun e _ => (localFactor_sandwich hβ d (x e) (y e)).2.2)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hlow
  rw [he]
  change C^(Fintype.card (EdgeRect a b c)) * (W * _) ≤ W * _ ∧ W * _ ≤ W * _
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hlow hW
  · exact mul_le_mul_of_nonneg_left hhi hW

theorem continuous_localUnproj (β : ℝ) (d : ℕ) :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      localUnproj a b c β d p.1 p.2) := by
  unfold localUnproj
  refine (((continuous_const.mul (continuous_spAction.comp continuous_fst)).rexp.mul
    (continuous_const.mul (continuous_spAction.comp continuous_snd)).rexp)).mul ?_
  refine continuous_finsetProd _ fun e _ => ?_
  unfold localFactor expTaylor
  have he : Continuous (fun p : SpaceRect a b c × SpaceRect a b c => (p.1 e, p.2 e)) :=
    ((continuous_apply e).comp continuous_fst).prodMk ((continuous_apply e).comp continuous_snd)
  have hi : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      SU2.inner (p.1 e) (p.2 e)) := SU2.continuous_inner.comp he
  have hc : Continuous (fun p : SpaceRect a b c × SpaceRect a b c =>
      β * (1+SU2.inner (p.1 e) (p.2 e))) :=
    continuous_const.mul (continuous_const.add hi)
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hc.pow k).div_const _)

theorem kernel_sandwich {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hρ : localError β d ≤ 1) (x y : SpaceRect a b c) :
    (1-localError β d)^(Fintype.card (EdgeRect a b c)) * wilsonKernel a b c β x y ≤
      localKernel a b c β d x y ∧
      localKernel a b c β d x y ≤ wilsonKernel a b c β x y := by
  unfold localKernel
  rw [wilsonKernel_eq_gaugeAvg]
  have hy := continuous_gaugeAct_right a b c y
  have hc : Continuous (fun g : GaugeRect a b c => localUnproj a b c β d x (gaugeAct g y)) := by
    unfold localUnproj
    refine (continuous_const.mul ((continuous_const.mul (continuous_spAction.comp hy)).rexp)).mul ?_
    refine continuous_finsetProd _ fun e _ => ?_
    unfold localFactor expTaylor
    have he : Continuous (fun g : GaugeRect a b c => (x e, gaugeAct g y e)) :=
      continuous_const.prodMk ((continuous_apply e).comp hy)
    have hi : Continuous (fun g : GaugeRect a b c => SU2.inner (x e) (gaugeAct g y e)) :=
      SU2.continuous_inner.comp he
    have hz : Continuous (fun g : GaugeRect a b c => β * (1+SU2.inner (x e) (gaugeAct g y e))) :=
      continuous_const.mul (continuous_const.add hi)
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hz.pow k).div_const _)
  have hg : Continuous (fun g : GaugeRect a b c => unprojKernel a b c β x (gaugeAct g y)) := by
    unfold unprojKernel
    have hy := continuous_gaugeAct_right a b c y
    have ht : Continuous (fun g : GaugeRect a b c =>
        ∑ e : EdgeRect a b c, SU2.inner (x e) (gaugeAct g y e)) :=
      continuous_finsetSum _ fun e _ => by
        have he : Continuous (fun g : GaugeRect a b c => (x e, gaugeAct g y e)) :=
          continuous_const.prodMk ((continuous_apply e).comp hy)
        exact SU2.continuous_inner.comp he
    exact (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_spAction.comp hy))).add ht)).rexp
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (ci (continuous_const.mul hg)) (ci hc)
      (fun g => (unproj_sandwich a b c hβ d hρ x (gaugeAct g y)).1)
  · exact integral_mono (ci hc) (ci hg)
      (fun g => (unproj_sandwich a b c hβ d hρ x (gaugeAct g y)).2)

def augmentedCoord (u : SU2) (i : Fin 5) : ℝ :=
  Fin.cases 1 (fun j => u.1 j) i

theorem augmentedCoord_inner (u v : SU2) :
    (∑ i : Fin 5, augmentedCoord u i * augmentedCoord v i) = 1+SU2.inner u v := by
  rw [Fin.sum_univ_succ]
  simp [augmentedCoord, SU2.inner, Fin.sum_univ_four]

abbrev LocalWord (d : ℕ) := Σ k : Fin (d+1), Fin k.val → Fin 5

def wordValue (d : ℕ) (u : SU2) (w : LocalWord d) : ℝ :=
  ∏ j : Fin w.1.val, augmentedCoord u (w.2 j)

def wordWeight (β : ℝ) (d : ℕ) (w : LocalWord d) : ℝ :=
  Real.exp (-β) * β^w.1.val / (w.1.val.factorial : ℝ)

theorem localFactor_expansion (β : ℝ) (d : ℕ) (u v : SU2) :
    localFactor β d u v = ∑ w : LocalWord d,
      wordWeight β d w * wordValue d u w * wordValue d v w := by
  unfold localFactor expTaylor
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← augmentedCoord_inner, Fintype.sum_pow, Finset.mul_sum,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wordWeight, wordValue]
  rw [Finset.prod_mul_distrib]
  ring

abbrev LocalIndex (d : ℕ) := EdgeRect a b c → LocalWord d

def localMonom (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) (x : SpaceRect a b c) : ℝ :=
  Real.exp ((β/2)*spAction x) *
    ∏ e : EdgeRect a b c, wordValue d (x e) (w e)

def localWeight (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) : ℝ :=
  ∏ e : EdgeRect a b c, wordWeight β d (w e)

omit [NeZero a] [NeZero b] [NeZero c] in
theorem localWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (w : LocalIndex a b c d) :
    0 ≤ localWeight a b c β d w := by
  unfold localWeight
  exact Finset.prod_nonneg fun e _ => by unfold wordWeight; positivity

theorem unproj_expansion (β : ℝ) (d : ℕ) (x y : SpaceRect a b c) :
    localUnproj a b c β d x y = ∑ w : LocalIndex a b c d,
      localWeight a b c β d w * localMonom a b c β d w x * localMonom a b c β d w y := by
  unfold localUnproj
  simp_rw [localFactor_expansion]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [localWeight, localMonom, Finset.prod_mul_distrib]
  ring

theorem localUnproj_gauge (β : ℝ) (d : ℕ) (h : GaugeRect a b c) (x y : SpaceRect a b c) :
    localUnproj a b c β d (gaugeAct h x) (gaugeAct h y) = localUnproj a b c β d x y := by
  unfold localUnproj
  rw [spAction_gaugeAct, spAction_gaugeAct]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold localFactor
  rw [show SU2.inner (gaugeAct h x e) (gaugeAct h y e) = SU2.inner (x e) (y e)
    from inner_mul_left_right _ _ _ _]

theorem continuous_augmentedCoord (i : Fin 5) :
    Continuous (fun u : SU2 => augmentedCoord u i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · exact continuous_su2_coord j

theorem continuous_localMonom (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) :
    Continuous (localMonom a b c β d w) := by
  unfold localMonom wordValue
  refine (continuous_const.mul continuous_spAction).rexp.mul ?_
  exact continuous_finsetProd _ fun e _ => continuous_finsetProd _
    fun j _ => (continuous_augmentedCoord ((w e).2 j)).comp (continuous_apply e)

def localAvg (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) (x : SpaceRect a b c) : ℝ :=
  ∫ h, localMonom a b c β d w (gaugeAct h x) ∂gaugeHaar a b c

theorem continuous_localAvg (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) :
    Continuous (localAvg a b c β d w) := by
  unfold localAvg
  exact cp ((continuous_localMonom a b c β d w).comp (continuous_gaugeAct_swap a b c))

theorem localAvg_gauge (β : ℝ) (d : ℕ) (w : LocalIndex a b c d)
    (h : GaugeRect a b c) (x : SpaceRect a b c) :
    localAvg a b c β d w (gaugeAct h x) = localAvg a b c β d w x := by
  unfold localAvg
  have hmp : MeasurePreserving (piMulEquiv (fun _ => (1 : SU2)) h)
      (gaugeHaar a b c) (gaugeHaar a b c) := measurePreserving_piHaar_mul _ _
  rw [← hmp.integral_comp' (fun g => localMonom a b c β d w (gaugeAct g x))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  have heq : gaugeAct (piMulEquiv (fun _ => (1 : SU2)) h g) x =
      gaugeAct g (gaugeAct h x) := by
    rw [← gaugeAct_mul]
    congr 1; funext v; simp [piMulEquiv]
  rw [heq]

theorem localKernel_gauge_left (β : ℝ) (d : ℕ) (h : GaugeRect a b c)
    (x y : SpaceRect a b c) :
    localKernel a b c β d (gaugeAct h x) y = localKernel a b c β d x y := by
  unfold localKernel
  have hmp : MeasurePreserving (piMulEquiv h (fun _ => (1 : SU2)))
      (gaugeHaar a b c) (gaugeHaar a b c) := measurePreserving_piHaar_mul _ _
  rw [← hmp.integral_comp' (fun g => localUnproj a b c β d (gaugeAct h x) (gaugeAct g y))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  have heq : gaugeAct (piMulEquiv h (fun _ => (1 : SU2)) g) y =
      gaugeAct h (gaugeAct g y) := by
    rw [← gaugeAct_mul]
    congr 1; funext v; simp [piMulEquiv]
  rw [heq, localUnproj_gauge]

theorem localKernel_expansion (β : ℝ) (d : ℕ) (x y : SpaceRect a b c) :
    localKernel a b c β d x y = ∑ w : LocalIndex a b c d,
      localWeight a b c β d w * localAvg a b c β d w x * localAvg a b c β d w y := by
  have hint (w : LocalIndex a b c d) (z : SpaceRect a b c) :
      Integrable (fun g : GaugeRect a b c => localMonom a b c β d w (gaugeAct g z))
        (gaugeHaar a b c) :=
    ci ((continuous_localMonom a b c β d w).comp (continuous_gaugeAct_right a b c z))
  have hone (z : SpaceRect a b c) :
      localKernel a b c β d z y = ∑ w : LocalIndex a b c d,
        localWeight a b c β d w * localMonom a b c β d w z * localAvg a b c β d w y := by
    unfold localKernel
    simp_rw [unproj_expansion]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_const_mul]
      rfl
    · intro w _
      exact (hint w y).const_mul _
  have hdouble : localKernel a b c β d x y =
      ∫ h, localKernel a b c β d (gaugeAct h x) y ∂gaugeHaar a b c := by
    simp_rw [localKernel_gauge_left]
    simp
  rw [hdouble]
  simp_rw [hone]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_mul_const, integral_const_mul]
    rfl
  · intro w _
    exact ((hint w x).const_mul _).mul_const _

theorem continuous_localKernel (β : ℝ) (d : ℕ) :
    Continuous (fun p : SpaceRect a b c × SpaceRect a b c => localKernel a b c β d p.1 p.2) := by
  simp_rw [localKernel_expansion]
  exact continuous_finsetSum _ fun w _ =>
    (continuous_const.mul ((continuous_localAvg a b c β d w).comp continuous_fst)).mul
      ((continuous_localAvg a b c β d w).comp continuous_snd)

def localTransfer (β : ℝ) (d : ℕ) : LatticeL2 a b c →L[ℝ] LatticeL2 a b c :=
  kernelCLM (μ := spaceHaar a b c) (localKernel a b c β d) (continuous_localKernel a b c β d)

theorem localTransfer_error {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (hρ : localError β d ≤ 1) :
    ‖wilsonTransferCLM a b c β - localTransfer a b c β d‖ ≤
      (1-(1-localError β d)^(Fintype.card (EdgeRect a b c))) * wilsonTopEig a b c β := by
  let ε := 1-(1-localError β d)^(Fintype.card (EdgeRect a b c))
  have hρ0 : 0 ≤ localError β d := by unfold localError; positivity
  have hε : 0 ≤ ε := by
    unfold ε
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr hρ) (by linarith)
  have hbound (x y : SpaceRect a b c) :
      |wilsonKernel a b c β x y - localKernel a b c β d x y| ≤
        ε * wilsonKernel a b c β x y := by
    have h := kernel_sandwich a b c hβ d hρ x y
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    dsimp [ε]
    nlinarith only [h.1]
  have ht := relative_kernel_opNorm (μ := spaceHaar a b c)
      (continuous_wilsonKernel a b c β)
      ((continuous_wilsonKernel a b c β).sub (continuous_localKernel a b c β d))
      hε (fun x y => (wilsonKernel_pos a b c β x y).le) hbound
  rw [← wilsonTransferCLM, wilsonTransferCLM_norm_eq_top a b c hβ] at ht
  change _ ≤ ε * _
  rw [wilsonTransferCLM, localTransfer, kernelCLM_sub]
  exact ht


def localFrame (β : ℝ) (d : ℕ) : Submodule ℝ (LatticeL2 a b c) :=
  Submodule.span ℝ (Set.range (fun w : LocalIndex a b c d =>
    toLpCont (μ := spaceHaar a b c) (localAvg a b c β d w) (continuous_localAvg a b c β d w)))

instance (β : ℝ) (d : ℕ) : FiniteDimensional ℝ (localFrame a b c β d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem localFrame_le_physSpace (β : ℝ) (d : ℕ) :
    localFrame a b c β d ≤ physSpace a b c := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,rfl⟩ h
  rw [gaugeUnitary, compMeasurePreserving_toLpCont
    (continuous_gaugeAct_fixed a b c h) (measurePreserving_gaugeAct a b c h)]
  exact toLpCont_congr _ _ (localAvg_gauge a b c β d w h)


def localVector (β : ℝ) (d : ℕ) (w : LocalIndex a b c d) : LatticeL2 a b c :=
  toLpCont (localAvg a b c β d w) (continuous_localAvg a b c β d w)

theorem localTransfer_eq_sum (β : ℝ) (d : ℕ) (f : LatticeL2 a b c) :
    localTransfer a b c β d f =
      ∑ w : LocalIndex a b c d, (localWeight a b c β d w *
        inner ℝ (localVector a b c β d w) f) • localVector a b c β d w := by
  let G (w : LocalIndex a b c d) (x : SpaceRect a b c) :=
    (localWeight a b c β d w * inner ℝ (localVector a b c β d w) f) *
      localAvg a b c β d w x
  have hcG (w : LocalIndex a b c d) : Continuous (G w) :=
    continuous_const.mul (continuous_localAvg a b c β d w)
  have hf1 : Integrable (fun y => f y) (spaceHaar a b c) := (Lp.memLp f).integrable one_le_two
  have hint (w : LocalIndex a b c d) :
      Integrable (fun y => localAvg a b c β d w y * f y) (spaceHaar a b c) := by
    obtain ⟨M, _, hM⟩ := exists_abs_bound (continuous_localAvg a b c β d w)
    exact (hf1.norm.const_mul M).mono'
      ((continuous_localAvg a b c β d w).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _))
  have he (x : SpaceRect a b c) :
      kernelApply (μ := spaceHaar a b c) (localKernel a b c β d)
        (continuous_localKernel a b c β d) f x = ∑ w, G w x := by
    rw [kernelApply_eq_integral]
    have hre : (fun y => localKernel a b c β d x y * f y) =
        fun y => ∑ w : LocalIndex a b c d,
          (localWeight a b c β d w * localAvg a b c β d w x) *
            (localAvg a b c β d w y * f y) := by
      funext y
      rw [localKernel_expansion, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hre, integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [G, localVector]
      rw [integral_const_mul, inner_toLpCont_left]
      ring
    · intro w _
      exact (hint w).const_mul _
  have hsum (S : Finset (LocalIndex a b c d)) :
      toLpCont (μ := spaceHaar a b c) (fun x => ∑ w ∈ S, G w x)
        (continuous_finsetSum S fun w _ => hcG w) =
        ∑ w ∈ S, toLpCont (G w) (hcG w) := by
    induction S using Finset.induction_on with
    | empty => simpa using (toLpCont_zero (μ := spaceHaar a b c))
    | @insert w S hw ih =>
      have hcS := continuous_finsetSum S fun w _ => hcG w
      have hh := toLpCont_congr (μ := spaceHaar a b c)
        (continuous_finsetSum (insert w S) fun w _ => hcG w) ((hcG w).add hcS)
        (fun x => Finset.sum_insert hw)
      rw [hh]
      change toLpCont (fun x => G w x + ∑ i ∈ S, G i x) ((hcG w).add hcS) = _
      rw [toLpCont_add (G w) (fun x => ∑ i ∈ S, G i x) (hcG w) hcS, ih, Finset.sum_insert hw]
  rw [localTransfer, kernelCLM_apply]
  refine (toLpCont_congr _ (continuous_finsetSum Finset.univ fun w _ => hcG w) he).trans ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [G, localVector]
  rw [toLpCont_smul]

theorem localTransfer_nonneg {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (f : LatticeL2 a b c) :
    0 ≤ inner ℝ f (localTransfer a b c β d f) := by
  rw [localTransfer_eq_sum, inner_sum]
  refine Finset.sum_nonneg fun w _ => ?_
  rw [real_inner_smul_right, real_inner_comm (localVector a b c β d w) f]
  have h := localWeight_nonneg a b c hβ d w
  have he : localWeight a b c β d w * inner ℝ (localVector a b c β d w) f *
      inner ℝ (localVector a b c β d w) f = localWeight a b c β d w *
        (inner ℝ (localVector a b c β d w) f)^2 := by ring
  rw [he]
  exact mul_nonneg h (sq_nonneg _)

theorem localTransfer_mem_frame (β : ℝ) (d : ℕ) (f : LatticeL2 a b c) :
    localTransfer a b c β d f ∈ localFrame a b c β d := by
  rw [localTransfer_eq_sum]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _
    _ (Submodule.subset_span (Set.mem_range_self w))

theorem local_transfer_projection_error {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hρ : localError β d ≤ 1) (f : LatticeL2 a b c) :
    ‖wilsonTransferCLM a b c β f -
      (localFrame a b c β d).starProjection (wilsonTransferCLM a b c β f)‖ ≤
      ((1-(1-localError β d)^(Fintype.card (EdgeRect a b c))) * wilsonTopEig a b c β) * ‖f‖ := by
  let V := localFrame a b c β d
  let T := wilsonTransferCLM a b c β
  let A := localTransfer a b c β d
  have ha : A f ∈ V := localTransfer_mem_frame a b c β d f
  have hz : Vᗮ.starProjection (A f) = 0 := by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr ha, sub_self]
  have he : T f - V.starProjection (T f) = Vᗮ.starProjection ((T - A) f) := by
    rw [← Submodule.starProjection_orthogonal_val]
    change Vᗮ.starProjection (T f) = Vᗮ.starProjection (T f - A f)
    rw [map_sub, hz, sub_zero]
  change ‖T f - V.starProjection (T f)‖ ≤ _
  rw [he]
  exact (Vᗮ.norm_starProjection_apply_le _).trans
    ((ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (localTransfer_error a b c hβ d hρ) (norm_nonneg _)))


theorem local_physical_gram_retention {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hρ : localError β d ≤ 1) (band : ℝ)
    (s : Finset (EigIdx a b c β))
    (hband : ∀ i ∈ s, wilsonTopEig a b c β * Real.exp (-band) ≤ eigVal a b c β i)
    (z : EigIdx a b c β → ℝ) :
    let f := ∑ i ∈ s, z i • eigVec a b c β i
    (1-((1-(1-localError β d)^(Fintype.card (EdgeRect a b c))) * Real.exp band)^2)*‖f‖^2 ≤
      ‖(localFrame a b c β d).starProjection f‖^2 := by
  let ε := 1-(1-localError β d)^(Fintype.card (EdgeRect a b c))
  let κ := wilsonTopEig a b c β
  have hρ0 : 0 ≤ localError β d := by unfold localError; positivity
  have hε : 0 ≤ ε := by
    unfold ε
    apply sub_nonneg.mpr
    exact pow_le_one₀ (sub_nonneg.mpr hρ) (by linarith)
  have hκ : 0 < κ := wilsonTopEig_pos a b c β
  have h := WilsonGramFrame.spectral_gram_retention a b c β (localFrame a b c β d)
    (ε*κ) (mul_nonneg hε hκ.le) (local_transfer_projection_error a b c hβ d hρ)
    (κ * Real.exp (-band)) (mul_pos hκ (Real.exp_pos _)) s hband z
  have he : ε*κ/(κ*Real.exp (-band)) = ε*Real.exp band := by
    rw [Real.exp_neg]
    field_simp [hκ.ne', (Real.exp_pos band).ne']
  dsimp only at h ⊢
  rw [he] at h
  exact h


theorem physical_gram_degree_bound {β : ℝ} (hβ : 0 ≤ β) (d : ℕ)
    (hcut : 4*Real.exp 1*β ≤ ((d+1:ℕ):ℝ)) (band : ℝ)
    (s : Finset (EigIdx a b c β))
    (hband : ∀ i ∈ s, wilsonTopEig a b c β * Real.exp (-band) ≤ eigVal a b c β i)
    (z : EigIdx a b c β → ℝ) :
    let f := ∑ i ∈ s, z i • eigVec a b c β i
    (1-((Fintype.card (EdgeRect a b c):ℝ)*(1/2:ℝ)^(d+1)*Real.exp band)^2)*‖f‖^2 ≤
      ‖(localFrame a b c β d).starProjection f‖^2 := by
  let ε := 1-(1-localError β d)^(Fintype.card (EdgeRect a b c))
  let C := (Fintype.card (EdgeRect a b c):ℝ)*(1/2:ℝ)^(d+1)
  have hρ0 : 0 ≤ localError β d := by unfold localError; positivity
  have hρ : localError β d ≤ 1 :=
    (localError_half hβ d hcut).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have he : 0 ≤ ε := by
    unfold ε
    exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hρ) (by linarith))
  have hsq : (ε*Real.exp band)^2 ≤ (C*Real.exp band)^2 :=
    pow_le_pow_left₀ (mul_nonneg he (Real.exp_pos band).le)
      (mul_le_mul_of_nonneg_right (globalError_half a b c hβ d hcut) (Real.exp_pos band).le) 2
  have h := local_physical_gram_retention a b c hβ d hρ band s hband z
  dsimp only at h ⊢
  change (1-(ε*Real.exp band)^2)*_ ≤ _ at h
  change (1-(C*Real.exp band)^2)*_ ≤ _
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hsq 1) (sq_nonneg _)).trans h


theorem localGram_inverse_exists (β : ℝ) (d : ℕ) :
    ∃ B : Matrix (LocalIndex a b c d) (LocalIndex a b c d) ℝ,
      RealGram.G (localVector a b c β d) * B * RealGram.G (localVector a b c β d) =
        RealGram.G (localVector a b c β d) :=
  RealGram.inverse_exists _

theorem localGram_projection (β : ℝ) (d : ℕ) (f : LatticeL2 a b c)
    (B : Matrix (LocalIndex a b c d) (LocalIndex a b c d) ℝ)
    (hB : RealGram.G (localVector a b c β d) * B * RealGram.G (localVector a b c β d) =
        RealGram.G (localVector a b c β d)) :
    (localFrame a b c β d).starProjection f =
      RealGram.synth (localVector a b c β d) (B *ᵥ RealGram.response (localVector a b c β d) f) :=
  RealGram.projection _ _ _ hB

theorem localGram_value (β : ℝ) (d : ℕ) (f : LatticeL2 a b c)
    (B : Matrix (LocalIndex a b c d) (LocalIndex a b c d) ℝ)
    (hB : RealGram.G (localVector a b c β d) * B * RealGram.G (localVector a b c β d) =
        RealGram.G (localVector a b c β d)) :
    ∑ i, RealGram.response (localVector a b c β d) f i *
      (B *ᵥ RealGram.response (localVector a b c β d) f) i =
        ‖(localFrame a b c β d).starProjection f‖^2 :=
  RealGram.projection_value _ _ _ hB


end YMMassGap.WilsonLocalTaylor
