module

public import Digitization.BufferedEvolution
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace
open Real Set Finset Topology Filter MeasureTheory
open Digitization.AgmonWeight
open Digitization.HardWall
open Digitization.LocalPrediction
open Digitization.BufferedEvolution

namespace Digitization.OperatorLiebRobinson

section DysonPropagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem clm_smul_apply (c : ℂ) (A : H →L[ℂ] H) (v : H) : (c • A) v = c • (A v) := rfl

private theorem norm_id_le_one : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.norm_id_le

private theorem cont_finset_sum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (F : ι → α → E)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α => (0 : E))
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : ι → ℝ → E) (a b : ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume a b) :
    IntervalIntegrable (fun r => ∑ i ∈ s, F i r) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun r => ∑ i ∈ insert x s, F i r) = fun r => F x r + ∑ i ∈ s, F i r := by
      funext r; exact Finset.sum_insert hx
    rw [hfun]
    exact (hF x (Finset.mem_insert_self x s)).add
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

private theorem intervalIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (F : ι → ℝ → E) (a b : ℝ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume a b) :
    (∫ r in a..b, ∑ i ∈ s, F i r) = ∑ i ∈ s, ∫ r in a..b, F i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfun : (fun r => ∑ i ∈ insert x s, F i r) = fun r => F x r + ∑ i ∈ s, F i r := by
      funext r; exact Finset.sum_insert hx
    have hs_int : IntervalIntegrable (fun r => ∑ i ∈ s, F i r) volume a b :=
      intervalIntegrable_finset_sum s F a b (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    rw [hfun, Finset.sum_insert hx,
      intervalIntegral.integral_add (hF x (Finset.mem_insert_self x s)) hs_int,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

def dysonTerm (G : ℝ → H →L[ℂ] H) : ℕ → ℝ → ℝ → H →L[ℂ] H
  | 0, _, _ => 1
  | n + 1, t, s => ∫ r in s..t, (-Complex.I) • (G r * dysonTerm G n r s)

theorem dysonTerm_zero (G : ℝ → H →L[ℂ] H) (t s : ℝ) : dysonTerm G 0 t s = 1 := rfl

theorem dysonTerm_succ (G : ℝ → H →L[ℂ] H) (n : ℕ) (t s : ℝ) :
    dysonTerm G (n + 1) t s = ∫ r in s..t, (-Complex.I) • (G r * dysonTerm G n r s) := rfl

theorem dysonTerm_self (G : ℝ → H →L[ℂ] H) (n : ℕ) (s : ℝ) :
    dysonTerm G n s s = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [dysonTerm]
  | succ n => simp [dysonTerm]

theorem dysonTerm_continuous (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (s : ℝ) :
    ∀ n : ℕ, Continuous (fun t => dysonTerm G n t s)
  | 0 => continuous_const
  | n + 1 => by
    have hcont : Continuous (fun r => (-Complex.I) • (G r * dysonTerm G n r s)) :=
      (hG.mul (dysonTerm_continuous G hG s n)).const_smul (-Complex.I)
    rw [continuous_iff_continuousAt]
    intro t
    have hd : HasDerivAt (fun u => ∫ r in s..u, (-Complex.I) • (G r * dysonTerm G n r s))
        ((-Complex.I) • (G t * dysonTerm G n t s)) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable s t)
        hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    exact hd.continuousAt

theorem dysonTerm_hasDerivAt (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (n : ℕ) (t s : ℝ) :
    HasDerivAt (fun u => dysonTerm G (n + 1) u s)
      ((-Complex.I) • (G t * dysonTerm G n t s)) t := by
  have hcont : Continuous (fun r => (-Complex.I) • (G r * dysonTerm G n r s)) :=
    (hG.mul (dysonTerm_continuous G hG s n)).const_smul (-Complex.I)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable s t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem integral_pow_sub_left (s t : ℝ) (n : ℕ) :
    ∫ r in s..t, (r - s) ^ n = (t - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ => (x - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      ((r - s) ^ n) r := fun r => by
    have h1 := ((hasDerivAt_id r).sub_const s).pow (n + 1)
    have h2 := h1.div_const ((n + 1 : ℕ) : ℝ)
    apply h2.congr_deriv
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    field_simp [hne]; rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hd r) (((continuous_id.sub continuous_const).pow n).intervalIntegrable s t)
  simpa using hftc

private theorem integral_pow_sub_right (t s : ℝ) (n : ℕ) :
    ∫ r in t..s, (s - r) ^ n = (s - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ => -((s - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)))
      ((s - r) ^ n) r := fun r => by
    have h1 := ((hasDerivAt_id r).const_sub s).pow (n + 1)
    have h2 := (h1.div_const ((n + 1 : ℕ) : ℝ)).neg
    apply h2.congr_deriv
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    field_simp [hne]; rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := s)
    (fun r _ => hd r) (((continuous_const.sub continuous_id).pow n).intervalIntegrable t s)
  simpa using hftc

theorem dysonTerm_norm_le (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) :
    ∀ (n : ℕ) (t s : ℝ), ‖dysonTerm G n t s‖ ≤ (M * |t - s|) ^ n / (n.factorial : ℝ)
  | 0, t, s => by simpa [dysonTerm] using norm_id_le_one (H := H)
  | n + 1, t, s => by
    have ih := dysonTerm_norm_le G hG hM hG_bdd n
    have hpt : ∀ r : ℝ, ‖(-Complex.I) • (G r * dysonTerm G n r s)‖ ≤
        (M ^ (n + 1) / (n.factorial : ℝ)) * |r - s| ^ n := by
      intro r
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc
        ‖G r * dysonTerm G n r s‖ ≤ ‖G r‖ * ‖dysonTerm G n r s‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ((M * |r - s|) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul (hG_bdd r) (ih r s) (norm_nonneg _) hM
        _ = (M ^ (n + 1) / (n.factorial : ℝ)) * |r - s| ^ n := by
          rw [mul_pow, pow_succ']; ring
    rcases le_total s t with hst | hts
    · have hle : ‖∫ r in s..t, (-Complex.I) • (G r * dysonTerm G n r s)‖ ≤
          ∫ r in s..t, (M ^ (n + 1) / (n.factorial : ℝ)) * (r - s) ^ n := by
        refine intervalIntegral.norm_integral_le_of_norm_le hst
          (ae_of_all _ fun r hr => ?_)
          (((continuous_const.mul ((continuous_id.sub continuous_const).pow n))).intervalIntegrable s t)
        have hrs : 0 ≤ r - s := by linarith [hr.1]
        simpa [abs_of_nonneg hrs] using hpt r
      rw [dysonTerm_succ]
      calc
        ‖∫ r in s..t, (-Complex.I) • (G r * dysonTerm G n r s)‖
            ≤ ∫ r in s..t, (M ^ (n + 1) / (n.factorial : ℝ)) * (r - s) ^ n := hle
        _ = (M ^ (n + 1) / (n.factorial : ℝ)) * ((t - s) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow_sub_left]
        _ = (M * |t - s|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hst), mul_pow, Nat.factorial_succ]
          push_cast; field_simp
    · rw [dysonTerm_succ, intervalIntegral.integral_symm, norm_neg]
      have hle : ‖∫ r in t..s, (-Complex.I) • (G r * dysonTerm G n r s)‖ ≤
          ∫ r in t..s, (M ^ (n + 1) / (n.factorial : ℝ)) * (s - r) ^ n := by
        refine intervalIntegral.norm_integral_le_of_norm_le hts
          (ae_of_all _ fun r hr => ?_)
          (((continuous_const.mul ((continuous_const.sub continuous_id).pow n))).intervalIntegrable t s)
        have hrs : 0 ≤ s - r := by linarith [hr.2]
        have habs : |r - s| = s - r := by rw [abs_sub_comm, abs_of_nonneg hrs]
        simpa [habs] using hpt r
      calc
        ‖∫ r in t..s, (-Complex.I) • (G r * dysonTerm G n r s)‖
            ≤ ∫ r in t..s, (M ^ (n + 1) / (n.factorial : ℝ)) * (s - r) ^ n := hle
        _ = (M ^ (n + 1) / (n.factorial : ℝ)) * ((s - t) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_pow_sub_right]
        _ = (M * |t - s|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts), mul_pow, Nat.factorial_succ]
          push_cast; field_simp

def dysonProp (G : ℝ → H →L[ℂ] H) (t s : ℝ) : H →L[ℂ] H :=
  ∑' n : ℕ, dysonTerm G n t s

private theorem summable_pow_div_fact (a : ℝ) :
    Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) := by
  simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable

theorem dysonProp_summable (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    Summable (fun n : ℕ => dysonTerm G n t s) :=
  Summable.of_norm_bounded (summable_pow_div_fact (M * |t - s|))
    (fun n => dysonTerm_norm_le G hG hM hG_bdd n t s)

theorem dysonProp_self (G : ℝ → H →L[ℂ] H) (s : ℝ) : dysonProp G s s = 1 := by
  unfold dysonProp
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    rw [dysonTerm_self, ite_eq_right hn]

theorem dysonProp_continuous (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (s : ℝ) :
    Continuous (fun t => dysonProp G t s) := by
  rw [continuous_iff_continuousAt]
  intro t0
  let R : ℝ := |t0 - s| + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hcont_on : ContinuousOn (fun t => dysonProp G t s) (Icc (t0 - 1) (t0 + 1)) := by
    refine continuousOn_tsum (fun n => (dysonTerm_continuous G hG s n).continuousOn)
      (summable_pow_div_fact (M * R)) fun n t ht => ?_
    have hts : |t - s| ≤ R := by
      have h1 : |t - t0| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h2 : |t - s| = |(t - t0) + (t0 - s)| := by ring_nf
      rw [h2]
      exact (abs_add_le _ _).trans (by dsimp [R]; linarith)
    refine (dysonTerm_norm_le G hG hM hG_bdd n t s).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hts hM) n) (by positivity)
  have hnhds : Icc (t0 - 1) (t0 + 1) ∈ 𝓝 t0 := Icc_mem_nhds (by linarith) (by linarith)
  exact hcont_on.continuousAt hnhds

theorem dysonProp_integral_eq (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    dysonProp G t s = 1 + ∫ r in s..t, (-Complex.I) • (G r * dysonProp G r s) := by
  let S : ℕ → ℝ → H →L[ℂ] H := fun N r => ∑ n ∈ Finset.range (N + 1), dysonTerm G n r s
  have hS_step (N : ℕ) : S (N + 1) t = 1 + ∫ r in s..t, (-Complex.I) • (G r * S N r) := by
    dsimp [S]
    rw [Finset.sum_range_succ', dysonTerm_zero, add_comm]
    congr 1
    have hfun : (fun r => (-Complex.I) • (G r * ∑ n ∈ Finset.range (N + 1), dysonTerm G n r s)) =
        fun r => ∑ n ∈ Finset.range (N + 1), (-Complex.I) • (G r * dysonTerm G n r s) := by
      funext r
      rw [Finset.mul_sum, Finset.smul_sum]
    rw [hfun, intervalIntegral_finset_sum]
    · rfl
    · intro n _
      exact ((hG.mul (dysonTerm_continuous G hG s n)).const_smul (-Complex.I)).intervalIntegrable s t
  have hS_lim : Tendsto (fun N : ℕ => S (N + 1) t) atTop (𝓝 (dysonProp G t s)) := by
    have h1 := (dysonProp_summable G hG hM hG_bdd t s).hasSum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 2)
  have hrem_tend : Tendsto (fun N : ℕ => ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ))
      atTop (𝓝 0) := by
    have hsum := summable_pow_div_fact (M * |t - s|)
    have h1 : Tendsto (fun N : ℕ => (∑' n : ℕ, (M * |t - s|) ^ n / (n.factorial : ℝ)) -
        ∑ n ∈ Finset.range (N + 1), (M * |t - s|) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      have htend := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, (M * |t - s|) ^ n / (n.factorial : ℝ))).sub htend
    refine h1.congr fun N => ?_
    have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
    linarith
  have hdiff_lim : Tendsto (fun N : ℕ => 1 + ∫ r in s..t, (-Complex.I) • (G r * S N r))
      atTop (𝓝 (1 + ∫ r in s..t, (-Complex.I) • (G r * dysonProp G r s))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hscale : Tendsto (fun N : ℕ =>
        |t - s| * M * ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ))
        atTop (𝓝 0) := by
      simpa using hrem_tend.const_mul (|t - s| * M)
    rw [Metric.tendsto_atTop] at hscale
    obtain ⟨N0, hN0⟩ := hscale ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hsub_eq : (1 + ∫ r in s..t, (-Complex.I) • (G r * S N r)) -
        (1 + ∫ r in s..t, (-Complex.I) • (G r * dysonProp G r s)) =
        ∫ r in s..t, (-Complex.I) • (G r * (S N r - dysonProp G r s)) := by
      have hi1 : IntervalIntegrable (fun r => (-Complex.I) • (G r * S N r)) volume s t := by
        have hcont : Continuous (fun r => S N r) :=
          cont_finset_sum _ _ fun n _ => dysonTerm_continuous G hG s n
        exact ((hG.mul hcont).const_smul (-Complex.I)).intervalIntegrable s t
      have hi2 : IntervalIntegrable (fun r => (-Complex.I) • (G r * dysonProp G r s)) volume s t :=
        ((hG.mul (dysonProp_continuous G hG hM hG_bdd s)).const_smul (-Complex.I)).intervalIntegrable s t
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1; funext r
      rw [← smul_sub, ← mul_sub]
    rw [hsub_eq]
    have hpt_bd : ∀ r ∈ uIoc s t,
        ‖(-Complex.I) • (G r * (S N r - dysonProp G r s))‖ ≤
          M * ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) := by
      intro r hr
      have hrs : |r - s| ≤ |t - s| := by
        rcases le_total s t with hst | hts
        · rw [uIoc_of_le hst] at hr
          rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]
          linarith [hr.2]
        · rw [uIoc_of_ge hts] at hr
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2]),
            abs_sub_comm t s, abs_of_nonneg (by linarith)]
          linarith [hr.1]
      have htail : ‖S N r - dysonProp G r s‖ ≤
          ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) := by
        rw [norm_sub_rev]
        have hs_r := dysonProp_summable G hG hM hG_bdd r s
        have hsplit := hs_r.sum_add_tsum_nat_add (N + 1)
        have hdiff_eq : dysonProp G r s - S N r = ∑' k : ℕ, dysonTerm G (k + (N + 1)) r s := by
          unfold dysonProp S; exact (eq_sub_of_add_eq' hsplit).symm
        rw [hdiff_eq]
        have hsum_maj : Summable (fun k : ℕ => (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) :=
          (summable_nat_add_iff (N + 1)).mpr (summable_pow_div_fact (M * |t - s|))
        have hsum_term : Summable (fun k : ℕ => dysonTerm G (k + (N + 1)) r s) :=
          (summable_nat_add_iff (N + 1)).mpr hs_r
        exact hsum_term.hasSum.norm_le_of_bounded hsum_maj.hasSum fun k =>
          (dysonTerm_norm_le G hG hM hG_bdd (k + (N + 1)) r s).trans
            (div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrs hM) _) (by positivity))
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc
        ‖G r * (S N r - dysonProp G r s)‖ ≤ ‖G r‖ * ‖S N r - dysonProp G r s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ M * ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) :=
          mul_le_mul (hG_bdd r) htail (norm_nonneg _) hM
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
    have hsmall := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      exact mul_nonneg (mul_nonneg (abs_nonneg _) hM)
        (tsum_nonneg fun k => by positivity))] at hsmall
    linarith [show M * (∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ)) * |t - s| =
      |t - s| * M * ∑' k : ℕ, (M * |t - s|) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) by ring]
  have hS_lim' : Tendsto (fun N : ℕ => 1 + ∫ r in s..t, (-Complex.I) • (G r * S N r))
      atTop (𝓝 (dysonProp G t s)) := hS_lim.congr fun N => hS_step N
  exact tendsto_nhds_unique hS_lim' hdiff_lim

theorem dysonProp_hasDerivAt (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    HasDerivAt (fun u => dysonProp G u s) ((-Complex.I) • (G t * dysonProp G t s)) t := by
  have heq : (fun u => dysonProp G u s) =
      fun u => 1 + ∫ r in s..u, (-Complex.I) • (G r * dysonProp G r s) := by
    funext u; exact dysonProp_integral_eq G hG hM hG_bdd u s
  rw [heq]
  have hcont : Continuous (fun r => (-Complex.I) • (G r * dysonProp G r s)) :=
    (hG.mul (dysonProp_continuous G hG hM hG_bdd s)).const_smul (-Complex.I)
  have hd := (hasDerivAt_const t (1 : H →L[ℂ] H)).add
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable s t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt)
  rw [zero_add] at hd
  exact hd

theorem schrodinger_inner_const (G : ℝ → H →L[ℂ] H) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    (X Y : ℝ → H)
    (hX : ∀ r, HasDerivAt X ((-Complex.I) • G r (X r)) r)
    (hY : ∀ r, HasDerivAt Y ((-Complex.I) • G r (Y r)) r)
    (t s : ℝ) :
    ⟪X t, Y t⟫_ℂ = ⟪X s, Y s⟫_ℂ := by
  have hinner_bilin : IsBoundedBilinearMap ℝ (fun p : H × H => ⟪p.1, p.2⟫_ℂ) :=
    { add_left := fun x1 x2 y => inner_add_left x1 x2 y
      smul_left := fun r x y => by
        rw [clm_real_smul_eq_complex, inner_smul_left, Complex.conj_ofReal, ← Complex.real_smul]
      add_right := fun x y1 y2 => inner_add_right x y1 y2
      smul_right := fun r x y => by
        rw [clm_real_smul_eq_complex, inner_smul_right, ← Complex.real_smul]
      bound := ⟨1, zero_lt_one, fun x y => by simpa using norm_inner_le_norm x y⟩ }
  have hd : ∀ r : ℝ, HasDerivAt (fun u => ⟪X u, Y u⟫_ℂ) 0 r := fun r => by
    have hp := (hinner_bilin.hasFDerivAt (X r, Y r)).comp_hasDerivAt r
      (HasDerivAt.prodMk (hX r) (hY r))
    apply hp.congr_deriv
    rw [IsBoundedBilinearMap.deriv_apply]
    simp only [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
      isSelfAdjoint_inner (hG_sa r) (X r) (Y r)]
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t s

theorem dysonProp_hasDerivAt_apply (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (v : H) (t s : ℝ) :
    HasDerivAt (fun u => dysonProp G u s v) ((-Complex.I) • G t (dysonProp G t s v)) t := by
  have h1 := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (dysonProp_hasDerivAt G hG hM hG_bdd t s)
  simpa [Function.comp_def, clm_smul_apply, clm_mul_apply] using h1

theorem dysonProp_inner_apply (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) (u v : H) :
    ⟪dysonProp G t s u, dysonProp G t s v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have h := schrodinger_inner_const G hG_sa (fun r => dysonProp G r s u) (fun r => dysonProp G r s v)
    (fun r => dysonProp_hasDerivAt_apply G hG hM hG_bdd u r s)
    (fun r => dysonProp_hasDerivAt_apply G hG hM hG_bdd v r s) t s
  simpa [dysonProp_self] using h

theorem dysonProp_norm_apply (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) (v : H) :
    ‖dysonProp G t s v‖ = ‖v‖ := by
  have h := congrArg Complex.re (dysonProp_inner_apply G hG hG_sa hM hG_bdd t s v v)
  have hself : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hself, hself] at h
  nlinarith [norm_nonneg (dysonProp G t s v), norm_nonneg v]

theorem dysonProp_norm_le (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    ‖dysonProp G t s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [dysonProp_norm_apply G hG hG_sa hM hG_bdd t s v, one_mul]

theorem dysonProp_unique (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (W : ℝ → H →L[ℂ] H) (s : ℝ)
    (hW : ∀ r, HasDerivAt W ((-Complex.I) • (G r * W r)) r) (t : ℝ) :
    W t = dysonProp G t s * W s := by
  ext v
  let Z : ℝ → H := fun r => W r v - dysonProp G r s (W s v)
  have hZ : ∀ r, HasDerivAt Z ((-Complex.I) • G r (Z r)) r := fun r => by
    have h1 := ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (hW r)
    have h2 := dysonProp_hasDerivAt_apply G hG hM hG_bdd (W s v) r s
    have h3 := h1.sub h2
    apply h3.congr_deriv
    change (-Complex.I) • G r (W r v) - (-Complex.I) • G r (dysonProp G r s (W s v)) = (-Complex.I) • G r (Z r)
    dsimp [Z]; rw [map_sub, smul_sub]
  have hconst := congrArg Complex.re (schrodinger_inner_const G hG_sa Z Z hZ hZ t s)
  have hZs : Z s = 0 := by simp [Z, dysonProp_self]
  have hself : ∀ x : H, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hself, hZs, inner_zero_left, Complex.zero_re] at hconst
  have hZ0 : Z t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (Z t)])
  exact sub_eq_zero.mp hZ0

theorem dysonProp_comp (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t r s : ℝ) :
    dysonProp G t r * dysonProp G r s = dysonProp G t s := by
  exact (dysonProp_unique G hG hG_sa hM hG_bdd (fun u => dysonProp G u s) r
    (fun u => dysonProp_hasDerivAt G hG hM hG_bdd u s) t).symm

theorem dysonProp_mul_symm (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    dysonProp G t s * dysonProp G s t = 1 := by
  rw [dysonProp_comp G hG hG_sa hM hG_bdd t s t, dysonProp_self]

theorem dysonProp_adjoint (G : ℝ → H →L[ℂ] H) (hG : Continuous G) (hG_sa : ∀ r, IsSelfAdjoint (G r))
    {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) :
    ContinuousLinearMap.adjoint (dysonProp G t s) = dysonProp G s t := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (dysonProp G s t) (dysonProp G t s)).mpr ?_).symm
  intro u v
  have h := schrodinger_inner_const G hG_sa
    (fun r => dysonProp G r t u) (fun r => dysonProp G r s v)
    (fun r => dysonProp_hasDerivAt_apply G hG hM hG_bdd u r t)
    (fun r => dysonProp_hasDerivAt_apply G hG hM hG_bdd v r s) s t
  simpa [dysonProp_self] using h

theorem dysonProp_hasDerivAt_right (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (t s : ℝ) :
    HasDerivAt (fun u => dysonProp G t u) (Complex.I • (dysonProp G t s * G s)) s := by
  have heq : (fun u => dysonProp G t u) =
      fun u => ContinuousLinearMap.adjoint (dysonProp G u t) := by
    funext u; exact (dysonProp_adjoint G hG hG_sa hM hG_bdd u t).symm
  rw [heq]
  let adjR : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous
      { toFun := fun A => ContinuousLinearMap.adjoint A
        map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A => by
          rw [clm_real_smul_eq_complex, map_smulₛₗ, starRingEnd_apply, Complex.star_def,
            Complex.conj_ofReal, ← clm_real_smul_eq_complex]; rfl }
      1 (fun A => by simp)
  have h1 := adjR.hasFDerivAt.comp_hasDerivAt s (dysonProp_hasDerivAt G hG hM hG_bdd s t)
  apply h1.congr_deriv
  change ContinuousLinearMap.adjoint ((-Complex.I) • (G s * dysonProp G s t)) = _
  rw [map_smulₛₗ, starRingEnd_apply, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  change Complex.I • star (G s * dysonProp G s t) = _
  rw [star_mul, (hG_sa s).star_eq]
  change Complex.I • (ContinuousLinearMap.adjoint (dysonProp G s t) * G s) = _
  rw [dysonProp_adjoint G hG hG_sa hM hG_bdd s t]

theorem dysonProp_const (H0 : H →L[ℂ] H) (hH0 : IsSelfAdjoint H0) (t s : ℝ) :
    dysonProp (fun _ => H0) t s = NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H0) := by
  let U := boundedUnitaryGroup H0 hH0
  let W : ℝ → H →L[ℂ] H := fun u => U.U (u - s)
  have hW : ∀ r, HasDerivAt W ((-Complex.I) • (H0 * W r)) r := fun r => by
    have h1 := (U.hasDeriv_op (r - s)).scomp r ((hasDerivAt_id r).sub_const s)
    change HasDerivAt (fun x => U.U (x - s)) _ r at h1
    exact h1.congr_deriv (by simp [W])
  have hu := dysonProp_unique (fun _ => H0) continuous_const (fun _ => hH0)
    (norm_nonneg H0) (fun _ => le_rfl) W s hW t
  have hWs : W s = 1 := by simp [W, U.zero_eq]
  rw [hWs, mul_one] at hu
  exact hu.symm

theorem dysonProp_interaction_eq (B C : H →L[ℂ] H) (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C)
    (t s : ℝ) :
    let H_I : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • B) * C *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • B)
    dysonProp H_I t s =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • B) *
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • (B + C)) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B) := by
  intro H_I
  let UB := boundedUnitaryGroup B hB
  have hHI_cont : Continuous H_I := by
    have hUB : Continuous UB.U :=
      continuous_iff_continuousAt.mpr fun r => (UB.hasDeriv_op r).continuousAt
    have hpos : Continuous (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • B)) := by
      have heq : (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • B)) = fun r => UB.U (-r) := by
        funext r; dsimp [UB, boundedUnitaryGroup]; congr 1; simp
      rw [heq]; exact hUB.comp continuous_neg
    exact (hpos.mul continuous_const).mul hUB
  have hHI_sa : ∀ r, IsSelfAdjoint (H_I r) := fun r => by
    have hadj : ContinuousLinearMap.adjoint (UB.U r) = UB.U (-r) := by
      have h1 : UB.U r = dysonProp (fun _ => B) r 0 := by
        rw [dysonProp_const B hB r 0]; simp [UB, boundedUnitaryGroup]
      have h2 : UB.U (-r) = dysonProp (fun _ => B) 0 r := by
        rw [dysonProp_const B hB 0 r]; simp [UB, boundedUnitaryGroup]
      rw [h1, h2, dysonProp_adjoint (fun _ => B) continuous_const (fun _ => hB)
        (norm_nonneg B) (fun _ => le_rfl) r 0]
    have hrew : H_I r = star (UB.U r) * C * UB.U r := by
      change _ = ContinuousLinearMap.adjoint (UB.U r) * C * UB.U r
      rw [hadj]
      dsimp [H_I, UB, boundedUnitaryGroup]
      congr 2; congr 1; simp
    rw [IsSelfAdjoint, hrew, star_mul, star_mul, star_star, hC.star_eq, mul_assoc]
  have hHI_bdd : ∀ r, ‖H_I r‖ ≤ ‖C‖ := fun r => by
    have hrew : H_I r = UB.U (-r) * C * UB.U r := by
      dsimp [H_I, UB, boundedUnitaryGroup]; congr 2; congr 1; simp
    rw [hrew]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
    intro v
    rw [clm_mul_apply, clm_mul_apply, UB.unitary_norm]
    calc
      ‖C (UB.U r v)‖ ≤ ‖C‖ * ‖UB.U r v‖ := ContinuousLinearMap.le_opNorm C _
      _ = ‖C‖ * ‖v‖ := by rw [UB.unitary_norm]
  let W : ℝ → H →L[ℂ] H := fun u =>
    NormedSpace.exp ((Complex.I * (u : ℂ)) • B) *
      NormedSpace.exp ((-Complex.I * ((u - s : ℝ) : ℂ)) • (B + C)) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • B)
  have hW_deriv : ∀ r, HasDerivAt W ((-Complex.I) • (H_I r * W r)) r := fun r => by
    have hfac := block_propagator_factorization B C s (r - s)
    have h1 := hfac.2.scomp r ((hasDerivAt_id r).sub_const s)
    have hfun : ((fun u : ℝ => NormedSpace.exp ((Complex.I * ((s + u : ℝ) : ℂ)) • B) *
        NormedSpace.exp ((-Complex.I * (u : ℂ)) • (B + C)) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • B)) ∘ fun u : ℝ => u - s) = W := by
      funext u; simp [W, add_sub_cancel]
    change HasDerivAt (_ ∘ fun u : ℝ => u - s) _ r at h1
    rw [hfun] at h1
    simpa [H_I, W, add_sub_cancel] using h1
  have hWs : W s = 1 := by
    have hfac := (block_propagator_factorization B C s 0).1
    simpa [W] using hfac
  have hu := dysonProp_unique H_I hHI_cont hHI_sa (norm_nonneg C) hHI_bdd W s hW_deriv t
  rw [hWs, mul_one] at hu
  exact hu.symm

theorem dysonProp_trunc_error (G : ℝ → H →L[ℂ] H) (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bdd : ∀ r, ‖G r‖ ≤ M) (t s : ℝ) (m : ℕ)
    (hm : 2 * Real.exp 1 * (M * |t - s|) ≤ (m : ℝ)) :
    ‖dysonProp G t s - ∑ n ∈ Finset.range m, dysonTerm G n t s‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
  have hs := dysonProp_summable G hG hM hG_bdd t s
  have hsplit := hs.sum_add_tsum_nat_add m
  have hdiff : dysonProp G t s - ∑ n ∈ Finset.range m, dysonTerm G n t s =
      ∑' k : ℕ, dysonTerm G (k + m) t s := by
    unfold dysonProp; exact (eq_sub_of_add_eq' hsplit).symm
  rw [hdiff]
  have hmaj : Summable (fun k : ℕ => (M * |t - s|) ^ (k + m) / ((k + m).factorial : ℝ)) :=
    (summable_nat_add_iff m).mpr (summable_pow_div_fact (M * |t - s|))
  have hterm : Summable (fun k : ℕ => dysonTerm G (k + m) t s) :=
    (summable_nat_add_iff m).mpr hs
  have hle := hterm.hasSum.norm_le_of_bounded hmaj.hasSum
    (fun k => dysonTerm_norm_le G hG hM hG_bdd (k + m) t s)
  exact hle.trans (taylor_tail_le_two_pow (by positivity) hm)

theorem dysonProp_diff_duhamel (G1 G2 : ℝ → H →L[ℂ] H)
    (hG1 : Continuous G1) (hG1_sa : ∀ r, IsSelfAdjoint (G1 r)) {M1 : ℝ} (hM1 : 0 ≤ M1)
    (hG1_bdd : ∀ r, ‖G1 r‖ ≤ M1)
    (hG2 : Continuous G2) (hG2_sa : ∀ r, IsSelfAdjoint (G2 r)) {M2 : ℝ} (hM2 : 0 ≤ M2)
    (hG2_bdd : ∀ r, ‖G2 r‖ ≤ M2)
    (t s : ℝ) (hst : s ≤ t) :
    ‖dysonProp G1 t s - dysonProp G2 t s‖ ≤ ∫ r in s..t, ‖G1 r - G2 r‖ := by
  let F : ℝ → H →L[ℂ] H := fun r => dysonProp G2 t r * dysonProp G1 r s
  let D : ℝ → H →L[ℂ] H := fun r => (-Complex.I) • (dysonProp G2 t r * (G1 r - G2 r) * dysonProp G1 r s)
  have hderiv : ∀ r, HasDerivAt F (D r) r := fun r => by
    have h1 := dysonProp_hasDerivAt_right G2 hG2 hG2_sa hM2 hG2_bdd t r
    have h2 := dysonProp_hasDerivAt G1 hG1 hM1 hG1_bdd r s
    apply (h1.mul h2).congr_deriv
    dsimp [D]
    simp only [neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_assoc]
    abel
  have hD_cont : Continuous D := by
    have h2c : Continuous (fun r => dysonProp G2 t r) :=
      continuous_iff_continuousAt.mpr fun r => (dysonProp_hasDerivAt_right G2 hG2 hG2_sa hM2 hG2_bdd t r).continuousAt
    have h1c : Continuous (fun r => dysonProp G1 r s) := dysonProp_continuous G1 hG1 hM1 hG1_bdd s
    exact ((h2c.mul (hG1.sub hG2)).mul h1c).const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hderiv r) (hD_cont.intervalIntegrable s t)
  have hFt : F t = dysonProp G1 t s := by simp [F, dysonProp_self]
  have hFs : F s = dysonProp G2 t s := by simp [F, dysonProp_self]
  rw [← hFt, ← hFs, ← hftc]
  refine intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ fun r _ => ?_)
    ((hG1.sub hG2).norm.intervalIntegrable s t)
  dsimp [D]
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    ‖dysonProp G2 t r * (G1 r - G2 r) * dysonProp G1 r s‖
        ≤ ‖dysonProp G2 t r‖ * ‖G1 r - G2 r‖ * ‖dysonProp G1 r s‖ := by
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖G1 r - G2 r‖ * 1 := by
      have h2n := dysonProp_norm_le G2 hG2 hG2_sa hM2 hG2_bdd t r
      have h1n := dysonProp_norm_le G1 hG1 hG1_sa hM1 hG1_bdd r s
      exact mul_le_mul (mul_le_mul_of_nonneg_right h2n (norm_nonneg _)) h1n (norm_nonneg _) (by positivity)
    _ = ‖G1 r - G2 r‖ := by ring

end DysonPropagator

section OperatorLiebRobinsonAndHHKL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def heisenbergProp (G : ℝ → H →L[ℂ] H) (t s : ℝ) (O : H →L[ℂ] H) : H →L[ℂ] H :=
  dysonProp G s t * O * dysonProp G t s

theorem dysonProp_unitary_conj_norm (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (t s : ℝ) (X : H →L[ℂ] H) :
    ‖dysonProp G s t * X * dysonProp G t s‖ = ‖X‖ := by
  have hle1 : ‖dysonProp G s t * X * dysonProp G t s‖ ≤ ‖X‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
    intro v
    rw [clm_mul_apply, clm_mul_apply, dysonProp_norm_apply G hG hG_sa hM hG_bdd s t]
    calc
      ‖X (dysonProp G t s v)‖ ≤ ‖X‖ * ‖dysonProp G t s v‖ := ContinuousLinearMap.le_opNorm X _
      _ = ‖X‖ * ‖v‖ := by rw [dysonProp_norm_apply G hG hG_sa hM hG_bdd t s]
  have hle2 : ‖X‖ ≤ ‖dysonProp G s t * X * dysonProp G t s‖ := by
    have hrec : X = dysonProp G t s * (dysonProp G s t * X * dysonProp G t s) * dysonProp G s t := by
      rw [← mul_assoc, ← mul_assoc, dysonProp_mul_symm G hG hG_sa hM hG_bdd t s, one_mul,
        mul_assoc, dysonProp_mul_symm G hG hG_sa hM hG_bdd t s, mul_one]
    conv_lhs => rw [hrec]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [clm_mul_apply, clm_mul_apply, dysonProp_norm_apply G hG hG_sa hM hG_bdd t s]
    calc
      ‖(dysonProp G s t * X * dysonProp G t s) (dysonProp G s t v)‖
          ≤ ‖dysonProp G s t * X * dysonProp G t s‖ * ‖dysonProp G s t v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖dysonProp G s t * X * dysonProp G t s‖ * ‖v‖ := by
        rw [dysonProp_norm_apply G hG hG_sa hM hG_bdd s t]
  exact le_antisymm hle1 hle2

theorem heisenbergProp_norm_eq (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (t s : ℝ) (O : H →L[ℂ] H) :
    ‖heisenbergProp G t s O‖ = ‖O‖ :=
  dysonProp_unitary_conj_norm G hG hG_sa hM hG_bdd t s O

theorem heisenbergProp_hasDerivAt_right (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (t s : ℝ) (O : H →L[ℂ] H) :
    HasDerivAt (fun u => heisenbergProp G t u O)
      ((-Complex.I) • (G s * heisenbergProp G t s O - heisenbergProp G t s O * G s)) s := by
  have h1 := (dysonProp_hasDerivAt G hG hM hG_bdd s t).mul_const O
  have h2 := dysonProp_hasDerivAt_right G hG hG_sa hM hG_bdd t s
  apply (h1.mul h2).congr_deriv
  dsimp [heisenbergProp]
  simp only [neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
  abel

theorem heisenberg_commutator_integral_le {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (O B : H →L[ℂ] H) (Y : Finset V)
    (hB_comm : ∀ z ∉ Y, ∀ r, Commute (H_term z r) B)
    (t s : ℝ) (hst : s ≤ t) :
    let H_tot : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    let A : ℝ → H →L[ℂ] H := fun r => heisenbergProp H_tot t r O
    ‖A s * B - B * A s‖ ≤
      ‖O * B - B * O‖ +
        2 * ‖B‖ * ∑ z ∈ Y, ∫ r in s..t, ‖A r * H_term z r - H_term z r * A r‖ := by
  intro H_tot A
  let H_Y : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ Y, H_term z r
  let H_c : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ Yᶜ, H_term z r
  have htot_split : ∀ r, H_tot r = H_Y r + H_c r := fun r => (Finset.sum_add_sum_compl Y (fun z => H_term z r)).symm
  have htot_cont : Continuous H_tot := cont_finset_sum _ _ fun z _ => hcont z
  have htot_sa : ∀ r, IsSelfAdjoint (H_tot r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have htot_bdd : ∀ r, ‖H_tot r‖ ≤ (Fintype.card V : ℝ) * J0 := fun r => by
    calc
      ‖∑ z : V, H_term z r‖ ≤ ∑ z : V, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z : V, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (Fintype.card V : ℝ) * J0 := by simp
  have hc_cont : Continuous H_c := cont_finset_sum _ _ fun z _ => hcont z
  have hc_sa : ∀ r, IsSelfAdjoint (H_c r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have hc_bdd : ∀ r, ‖H_c r‖ ≤ (Yᶜ.card : ℝ) * J0 := fun r => by
    calc
      ‖∑ z ∈ Yᶜ, H_term z r‖ ≤ ∑ z ∈ Yᶜ, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ Yᶜ, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (Yᶜ.card : ℝ) * J0 := by simp
  have hHc_comm : ∀ r, H_c r * B = B * H_c r := fun r =>
    (Commute.sum_left _ _ _ fun z hz => hB_comm z (Finset.mem_compl.mp hz) r).eq
  let L : ℝ → H →L[ℂ] H := fun r => dysonProp H_c t r * (A r * B - B * A r) * dysonProp H_c r t
  let D : ℝ → H →L[ℂ] H := fun r =>
    (-Complex.I) • (dysonProp H_c t r *
      ((H_Y r * A r - A r * H_Y r) * B - B * (H_Y r * A r - A r * H_Y r)) * dysonProp H_c r t)
  have hL_deriv : ∀ r, HasDerivAt L (D r) r := fun r => by
    have hA := heisenbergProp_hasDerivAt_right H_tot htot_cont htot_sa (by positivity) htot_bdd t r O
    have hcomm_deriv : HasDerivAt (fun u => A u * B - B * A u)
        ((-Complex.I) • ((H_tot r * A r - A r * H_tot r) * B - B * (H_tot r * A r - A r * H_tot r))) r := by
      have h1 := (hA.mul_const B).sub (hA.const_mul B)
      apply h1.congr_deriv
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    have hU1 := dysonProp_hasDerivAt_right H_c hc_cont hc_sa (by positivity) hc_bdd t r
    have hU2 := dysonProp_hasDerivAt H_c hc_cont (by positivity) hc_bdd r t
    have hprod := (hU1.mul hcomm_deriv).mul hU2
    apply hprod.congr_deriv
    have hsplit_comm : (H_tot r * A r - A r * H_tot r) * B - B * (H_tot r * A r - A r * H_tot r) =
        ((H_Y r * A r - A r * H_Y r) * B - B * (H_Y r * A r - A r * H_Y r)) +
        (H_c r * (A r * B - B * A r) - (A r * B - B * A r) * H_c r) := by
      rw [htot_split r]
      have hcb := hHc_comm r
      simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
      have h1 : A r * (H_c r * B) = A r * (B * H_c r) := by rw [hcb]
      have h2 : B * (H_c r * A r) = H_c r * (B * A r) := by rw [← mul_assoc, ← hcb, mul_assoc]
      rw [h1, h2]
      abel
    rw [hsplit_comm]
    dsimp [D]
    change (Complex.I • (dysonProp H_c t r * H_c r) * (A r * B - B * A r) +
        dysonProp H_c t r * (-Complex.I) • (((H_Y r * A r - A r * H_Y r) * B - B * (H_Y r * A r - A r * H_Y r)) +
          (H_c r * (A r * B - B * A r) - (A r * B - B * A r) * H_c r))) * dysonProp H_c r t +
        (dysonProp H_c t r * (A r * B - B * A r)) * ((-Complex.I) • (H_c r * dysonProp H_c r t)) = _
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, smul_add, smul_sub, mul_add, add_mul,
      mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
    abel
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun r =>
      (heisenbergProp_hasDerivAt_right H_tot htot_cont htot_sa (by positivity) htot_bdd t r O).continuousAt
  have hD_cont : Continuous D := by
    have hU1c : Continuous (fun r => dysonProp H_c t r) :=
      continuous_iff_continuousAt.mpr fun r =>
        (dysonProp_hasDerivAt_right H_c hc_cont hc_sa (by positivity) hc_bdd t r).continuousAt
    have hU2c : Continuous (fun r => dysonProp H_c r t) :=
      dysonProp_continuous H_c hc_cont (by positivity) hc_bdd t
    have hHYc : Continuous H_Y := cont_finset_sum _ _ fun z _ => hcont z
    have hmid : Continuous (fun r => (H_Y r * A r - A r * H_Y r) * B - B * (H_Y r * A r - A r * H_Y r)) :=
      (((hHYc.mul hA_cont).sub (hA_cont.mul hHYc)).mul continuous_const).sub
        (continuous_const.mul ((hHYc.mul hA_cont).sub (hA_cont.mul hHYc)))
    exact ((hU1c.mul hmid).mul hU2c).const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hL_deriv r) (hD_cont.intervalIntegrable s t)
  have hLt : L t = O * B - B * O := by simp [L, A, heisenbergProp, dysonProp_self]
  have hLs_norm : ‖L s‖ = ‖A s * B - B * A s‖ := by
    dsimp [L]
    exact dysonProp_unitary_conj_norm H_c hc_cont hc_sa (by positivity) hc_bdd s t (A s * B - B * A s)
  have hsub_eq : L s = L t - ∫ r in s..t, D r := by rw [hftc]; abel
  have hD_norm : ∀ r, ‖D r‖ ≤ 2 * ‖B‖ * ∑ z ∈ Y, ‖A r * H_term z r - H_term z r * A r‖ := by
    intro r
    dsimp [D]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
      dysonProp_unitary_conj_norm H_c hc_cont hc_sa (by positivity) hc_bdd r t]
    have hsum_eq : (H_Y r * A r - A r * H_Y r) * B - B * (H_Y r * A r - A r * H_Y r) =
        ∑ z ∈ Y, ((H_term z r * A r - A r * H_term z r) * B - B * (H_term z r * A r - A r * H_term z r)) := by
      dsimp [H_Y]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum_eq, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    have h1 : ‖(H_term z r * A r - A r * H_term z r) * B‖ ≤
        ‖B‖ * ‖A r * H_term z r - H_term z r * A r‖ := by
      rw [norm_sub_rev (A r * H_term z r)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)
    have h2 : ‖B * (H_term z r * A r - A r * H_term z r)‖ ≤
        ‖B‖ * ‖A r * H_term z r - H_term z r * A r‖ := by
      rw [norm_sub_rev (A r * H_term z r)]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    exact (norm_sub_le _ _).trans (by linarith)
  have hcont_rhs : Continuous (fun r => 2 * ‖B‖ * ∑ z ∈ Y, ‖A r * H_term z r - H_term z r * A r‖) :=
    continuous_const.mul (cont_finset_sum _ _ fun z _ =>
      ((hA_cont.mul (hcont z)).sub ((hcont z).mul hA_cont)).norm)
  have hint_le : ‖∫ r in s..t, D r‖ ≤
      2 * ‖B‖ * ∑ z ∈ Y, ∫ r in s..t, ‖A r * H_term z r - H_term z r * A r‖ := by
    calc
      ‖∫ r in s..t, D r‖
          ≤ ∫ r in s..t, 2 * ‖B‖ * ∑ z ∈ Y, ‖A r * H_term z r - H_term z r * A r‖ :=
        intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ fun r _ => hD_norm r)
          (hcont_rhs.intervalIntegrable s t)
      _ = 2 * ‖B‖ * ∑ z ∈ Y, ∫ r in s..t, ‖A r * H_term z r - H_term z r * A r‖ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
        intro z _
        exact (((hA_cont.mul (hcont z)).sub ((hcont z).mul hA_cont)).norm).intervalIntegrable s t
  calc
    ‖A s * B - B * A s‖ = ‖L s‖ := hLs_norm.symm
    _ = ‖L t - ∫ r in s..t, D r‖ := by rw [hsub_eq]
    _ ≤ ‖L t‖ + ‖∫ r in s..t, D r‖ := norm_sub_le _ _
    _ ≤ ‖O * B - B * O‖ + 2 * ‖B‖ * ∑ z ∈ Y, ∫ r in s..t, ‖A r * H_term z r - H_term z r * A r‖ := by
      rw [hLt]; linarith

theorem operator_lieb_robinson_local_term {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O : H →L[ℂ] H) (X : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_tot : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    ∀ y : V,
      ‖heisenbergProp H_tot t s O * H_term y s - H_term y s * heisenbergProp H_tot t s O‖ ≤
        2 * ‖O‖ * J0 * Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d y : ℝ)) := by
  intro H_tot
  have htot_cont : Continuous H_tot := cont_finset_sum _ _ fun z _ => hcont z
  have htot_sa : ∀ r, IsSelfAdjoint (H_tot r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have htot_bdd : ∀ r, ‖H_tot r‖ ≤ (Fintype.card V : ℝ) * J0 := fun r => by
    calc
      ‖∑ z : V, H_term z r‖ ≤ ∑ z : V, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z : V, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (Fintype.card V : ℝ) * J0 := by simp
  let A : ℝ → H →L[ℂ] H := fun r => heisenbergProp H_tot t r O
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun r =>
      (heisenbergProp_hasDerivAt_right H_tot htot_cont htot_sa (by positivity) htot_bdd t r O).continuousAt
  let f : V → ℝ → ℝ := fun y τ => ‖A (t - τ) * H_term y (t - τ) - H_term y (t - τ) * A (t - τ)‖
  have hf_cont : ∀ y, Continuous (f y) := fun y => by
    have hshift : Continuous (fun τ : ℝ => t - τ) := continuous_const.sub continuous_id
    exact (((hA_cont.comp hshift).mul ((hcont y).comp hshift)).sub
      (((hcont y).comp hshift).mul (hA_cont.comp hshift))).norm
  have hf_bdd : ∀ y τ, 0 ≤ τ → f y τ ≤ 2 * ‖O‖ * J0 := fun y τ _ => by
    dsimp [f]
    have hAn : ‖A (t - τ)‖ = ‖O‖ := heisenbergProp_norm_eq H_tot htot_cont htot_sa (by positivity) htot_bdd t (t - τ) O
    have h1 : ‖A (t - τ) * H_term y (t - τ)‖ ≤ ‖O‖ * J0 := by
      calc
        _ ≤ ‖A (t - τ)‖ * ‖H_term y (t - τ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖O‖ * J0 := by rw [hAn]; exact mul_le_mul_of_nonneg_left (hbdd y _) (norm_nonneg _)
    have h2 : ‖H_term y (t - τ) * A (t - τ)‖ ≤ ‖O‖ * J0 := by
      calc
        _ ≤ ‖H_term y (t - τ)‖ * ‖A (t - τ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ J0 * ‖O‖ := by rw [hAn]; exact mul_le_mul_of_nonneg_right (hbdd y _) (norm_nonneg _)
        _ = ‖O‖ * J0 := mul_comm _ _
    exact (norm_sub_le _ _).trans (by linarith)
  have hf_int : ∀ y τ, 0 ≤ τ →
      f y τ ≤ (if y ∈ X then 2 * ‖O‖ * J0 else 0) + (2 * J0) * ∑ z ∈ adj y, ∫ σ in (0 : ℝ)..τ, f z σ := by
    intro y τ hτ
    have hint := heisenberg_commutator_integral_le H_term J0 hJ0 hcont hsa hbdd O (H_term y (t - τ))
      (adj y) (fun z hz r => hoverlap y z hz r (t - τ)) t (t - τ) (by linarith)
    have hOB : ‖O * H_term y (t - τ) - H_term y (t - τ) * O‖ ≤ if y ∈ X then 2 * ‖O‖ * J0 else 0 := by
      by_cases hy : y ∈ X
      · rw [ite_eq_left hy]
        have h1 : ‖O * H_term y (t - τ)‖ ≤ ‖O‖ * J0 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hbdd y _) (norm_nonneg _))
        have h2 : ‖H_term y (t - τ) * O‖ ≤ ‖O‖ * J0 :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul_of_nonneg_right (hbdd y _) (norm_nonneg _)).trans_eq (mul_comm _ _))
        exact (norm_sub_le _ _).trans (by linarith)
      · rw [ite_eq_right hy, (hO_comm y hy (t - τ)).eq, sub_self, norm_zero]
    have hsub_int : ∀ z : V, ∫ r in (t - τ)..t, ‖A r * H_term z r - H_term z r * A r‖ =
        ∫ σ in (0 : ℝ)..τ, f z σ := fun z => by
      have h := intervalIntegral.integral_comp_sub_left
        (fun r => ‖A r * H_term z r - H_term z r * A r‖) t (a := 0) (b := τ)
      simpa [f, sub_zero] using h.symm
    have hsum_nn : 0 ≤ ∑ z ∈ adj y, ∫ σ in (0 : ℝ)..τ, f z σ :=
      Finset.sum_nonneg fun z _ => intervalIntegral.integral_nonneg hτ fun σ _ => norm_nonneg _
    change ‖A (t - τ) * H_term y (t - τ) - H_term y (t - τ) * A (t - τ)‖ ≤
      ‖O * H_term y (t - τ) - H_term y (t - τ) * O‖ +
        2 * ‖H_term y (t - τ)‖ * ∑ z ∈ adj y, ∫ r in (t - τ)..t, ‖A r * H_term z r - H_term z r * A r‖ at hint
    simp_rw [hsub_int] at hint
    have hmul : 2 * ‖H_term y (t - τ)‖ * ∑ z ∈ adj y, ∫ σ in (0 : ℝ)..τ, f z σ ≤
        (2 * J0) * ∑ z ∈ adj y, ∫ σ in (0 : ℝ)..τ, f z σ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbdd y _) (by norm_num)) hsum_nn
    dsimp [f]
    linarith
  have hgron := lieb_robinson_gronwall adj Δ hdeg X d hX hstep f (2 * ‖O‖ * J0) (2 * J0)
    (by positivity) (by positivity) hf_cont hf_bdd hf_int
  intro y
  have hres := hgron y (t - s) (sub_nonneg.mpr hst)
  have hts : t - (t - s) = s := by ring
  dsimp only [f, A] at hres
  rw [hts] at hres
  have hexp_eq : Real.exp 1 * (2 * J0 * (Δ : ℝ) * (t - s)) - (d y : ℝ) =
      2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d y : ℝ) := by ring
  rwa [hexp_eq] at hres

theorem operator_lieb_robinson_commutator {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O B : H →L[ℂ] H) (X Y : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hB_comm : ∀ z ∉ Y, ∀ r, Commute (H_term z r) B)
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_tot : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    ‖heisenbergProp H_tot t s O * B - B * heisenbergProp H_tot t s O‖ ≤
      ‖O * B - B * O‖ +
        4 * ‖O‖ * ‖B‖ * J0 * (t - s) *
          ∑ z ∈ Y, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
  intro H_tot
  have hint := heisenberg_commutator_integral_le H_term J0 hJ0 hcont hsa hbdd O B Y hB_comm t s hst
  have htot_cont : Continuous H_tot := cont_finset_sum _ _ fun z _ => hcont z
  have htot_sa : ∀ r, IsSelfAdjoint (H_tot r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have htot_bdd : ∀ r, ‖H_tot r‖ ≤ (Fintype.card V : ℝ) * J0 := fun r => by
    calc
      ‖∑ z : V, H_term z r‖ ≤ ∑ z : V, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z : V, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (Fintype.card V : ℝ) * J0 := by simp
  have hA_cont : Continuous (fun r => heisenbergProp H_tot t r O) :=
    continuous_iff_continuousAt.mpr fun r =>
      (heisenbergProp_hasDerivAt_right H_tot htot_cont htot_sa (by positivity) htot_bdd t r O).continuousAt
  have hterm_int (z : V) :
      ∫ r in s..t, ‖heisenbergProp H_tot t r O * H_term z r - H_term z r * heisenbergProp H_tot t r O‖ ≤
        2 * ‖O‖ * J0 * (t - s) * Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
    have hpt : ∀ r ∈ Icc s t,
        ‖heisenbergProp H_tot t r O * H_term z r - H_term z r * heisenbergProp H_tot t r O‖ ≤
          2 * ‖O‖ * J0 * Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
      intro r hr
      have hlr := operator_lieb_robinson_local_term H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap
        O X d hO_comm hX hstep t r hr.2 z
      refine hlr.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have htr : t - r ≤ t - s := by linarith [hr.1]
      have hcoeff : 0 ≤ 2 * Real.exp 1 * J0 * (Δ : ℝ) := by positivity
      nlinarith
    have hmono := intervalIntegral.integral_mono_on hst
      ((((hA_cont.mul (hcont z)).sub ((hcont z).mul hA_cont)).norm).intervalIntegrable s t)
      (continuous_const.intervalIntegrable (μ := volume) s t) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hmono
    exact hmono.trans_eq (by ring)
  have hsum_le : ∑ z ∈ Y, ∫ r in s..t,
      ‖heisenbergProp H_tot t r O * H_term z r - H_term z r * heisenbergProp H_tot t r O‖ ≤
      2 * ‖O‖ * J0 * (t - s) * ∑ z ∈ Y, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hterm_int z
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * ‖B‖)
  linarith

theorem operator_lieb_robinson_restriction {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (O : H →L[ℂ] H) (X S : Finset V) (d : V → ℕ)
    (hO_comm : ∀ y ∉ X, ∀ u, Commute O (H_term y u))
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_full : ℝ → H →L[ℂ] H := fun r => ∑ z : V, H_term z r
    let H_sub : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ S, H_term z r
    ‖heisenbergProp H_full t s O - heisenbergProp H_sub t s O‖ ≤
      2 * ‖O‖ * J0 * (t - s) *
        ∑ z ∈ Sᶜ, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
  intro H_full H_sub
  have hfull_cont : Continuous H_full := cont_finset_sum _ _ fun z _ => hcont z
  have hfull_sa : ∀ r, IsSelfAdjoint (H_full r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have hfull_bdd : ∀ r, ‖H_full r‖ ≤ (Fintype.card V : ℝ) * J0 := fun r => by
    calc
      ‖∑ z : V, H_term z r‖ ≤ ∑ z : V, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z : V, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (Fintype.card V : ℝ) * J0 := by simp
  have hsub_cont : Continuous H_sub := cont_finset_sum _ _ fun z _ => hcont z
  have hsub_sa : ∀ r, IsSelfAdjoint (H_sub r) := fun r => by
    rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq
  have hsub_bdd : ∀ r, ‖H_sub r‖ ≤ (S.card : ℝ) * J0 := fun r => by
    calc
      ‖∑ z ∈ S, H_term z r‖ ≤ ∑ z ∈ S, ‖H_term z r‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ S, J0 := Finset.sum_le_sum fun z _ => hbdd z r
      _ = (S.card : ℝ) * J0 := by simp
  let A : ℝ → H →L[ℂ] H := fun r => heisenbergProp H_full t r O
  let F : ℝ → H →L[ℂ] H := fun r => dysonProp H_sub s r * A r * dysonProp H_sub r s
  let H_out : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ Sᶜ, H_term z r
  have hsplit : ∀ r, H_full r = H_sub r + H_out r := fun r =>
    (Finset.sum_add_sum_compl S (fun z => H_term z r)).symm
  let D : ℝ → H →L[ℂ] H := fun r =>
    (-Complex.I) • (dysonProp H_sub s r * (H_out r * A r - A r * H_out r) * dysonProp H_sub r s)
  have hF_deriv : ∀ r, HasDerivAt F (D r) r := fun r => by
    have h1 := dysonProp_hasDerivAt_right H_sub hsub_cont hsub_sa (by positivity) hsub_bdd s r
    have h2 := heisenbergProp_hasDerivAt_right H_full hfull_cont hfull_sa (by positivity) hfull_bdd t r O
    have h3 := dysonProp_hasDerivAt H_sub hsub_cont (by positivity) hsub_bdd r s
    apply ((h1.mul h2).mul h3).congr_deriv
    rw [hsplit r]
    dsimp [D, A]
    change (Complex.I • (dysonProp H_sub s r * H_sub r) * heisenbergProp H_full t r O +
        dysonProp H_sub s r * (-Complex.I) • ((H_sub r + H_out r) * heisenbergProp H_full t r O -
          heisenbergProp H_full t r O * (H_sub r + H_out r))) * dysonProp H_sub r s +
        (dysonProp H_sub s r * heisenbergProp H_full t r O) * ((-Complex.I) • (H_sub r * dysonProp H_sub r s)) = _
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, smul_add, smul_sub, add_mul, mul_add,
      sub_mul, mul_sub, mul_neg, neg_mul, mul_assoc]
    abel
  have hA_cont : Continuous A :=
    continuous_iff_continuousAt.mpr fun r =>
      (heisenbergProp_hasDerivAt_right H_full hfull_cont hfull_sa (by positivity) hfull_bdd t r O).continuousAt
  have hD_cont : Continuous D := by
    have h1c : Continuous (fun r => dysonProp H_sub s r) :=
      continuous_iff_continuousAt.mpr fun r =>
        (dysonProp_hasDerivAt_right H_sub hsub_cont hsub_sa (by positivity) hsub_bdd s r).continuousAt
    have h3c : Continuous (fun r => dysonProp H_sub r s) :=
      dysonProp_continuous H_sub hsub_cont (by positivity) hsub_bdd s
    have hOutc : Continuous H_out := cont_finset_sum _ _ fun z _ => hcont z
    exact ((h1c.mul ((hOutc.mul hA_cont).sub (hA_cont.mul hOutc))).mul h3c).const_smul (-Complex.I)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hF_deriv r) (hD_cont.intervalIntegrable s t)
  have hFt : F t = heisenbergProp H_sub t s O := by simp [F, A, heisenbergProp, dysonProp_self]
  have hFs : F s = heisenbergProp H_full t s O := by simp [F, A, heisenbergProp, dysonProp_self]
  rw [norm_sub_rev, ← hFt, ← hFs, ← hftc]
  have hD_bd : ∀ r ∈ uIoc s t,
      ‖D r‖ ≤ 2 * ‖O‖ * J0 *
        ∑ z ∈ Sᶜ, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (d z : ℝ)) := by
    intro r hr
    rw [uIoc_of_le hst] at hr
    dsimp [D]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul,
      dysonProp_unitary_conj_norm H_sub hsub_cont hsub_sa (by positivity) hsub_bdd r s]
    have hsum_eq : H_out r * A r - A r * H_out r =
        ∑ z ∈ Sᶜ, (H_term z r * A r - A r * H_term z r) := by
      dsimp [H_out]; simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum_eq, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    rw [norm_sub_rev]
    have hlr := operator_lieb_robinson_local_term H_term J0 hJ0 hcont hsa hbdd adj Δ hdeg hoverlap
      O X d hO_comm hX hstep t r hr.2 z
    refine hlr.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have htr : t - r ≤ t - s := by linarith [hr.1]
    have hcoeff : 0 ≤ 2 * Real.exp 1 * J0 * (Δ : ℝ) := by positivity
    nlinarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hD_bd
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hint
  linarith

theorem hhkl_overlap_decomposition_error {V : Type*} [Fintype V] [DecidableEq V]
    (H_term : V → ℝ → H →L[ℂ] H) (J0 : ℝ) (hJ0 : 0 ≤ J0)
    (hcont : ∀ z, Continuous (H_term z))
    (hsa : ∀ z r, IsSelfAdjoint (H_term z r))
    (hbdd : ∀ z r, ‖H_term z r‖ ≤ J0)
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (hoverlap : ∀ y z, z ∉ adj y → ∀ r u, Commute (H_term z r) (H_term y u))
    (A B : Finset V) (dist : V → V → ℕ)
    (hdist_adj : ∀ y z, z ∈ adj y → dist y z = 0)
    (hdist_step : ∀ y z w, w ∈ adj z → dist y z ≤ dist y w + 1)
    (t s : ℝ) (hst : s ≤ t) :
    let H_AB : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A ∪ B, H_term z r
    let H_A : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A, H_term z r
    let H_B : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ B, H_term z r
    let H_int : ℝ → H →L[ℂ] H := fun r => ∑ z ∈ A ∩ B, H_term z r
    ‖dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s‖ ≤
      2 * J0 ^ 2 * (t - s) ^ 2 *
        ∑ y ∈ B \ A, ∑ z ∈ A \ B,
          Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) := by
  intro H_AB H_A H_B H_int
  have hsum_props : ∀ (S : Finset V),
      Continuous (fun r => ∑ z ∈ S, H_term z r) ∧
      (∀ r, IsSelfAdjoint (∑ z ∈ S, H_term z r)) ∧
      (∀ r, ‖∑ z ∈ S, H_term z r‖ ≤ (S.card : ℝ) * J0) := fun S =>
    ⟨cont_finset_sum _ _ fun z _ => hcont z,
     fun r => by rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun z _ => (hsa z r).star_eq,
     fun r => (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hbdd z r).trans_eq (by simp))⟩
  obtain ⟨hAB_c, hAB_sa, hAB_b⟩ := hsum_props (A ∪ B)
  obtain ⟨hA_c, hA_sa, hA_b⟩ := hsum_props A
  obtain ⟨hB_c, hB_sa, hB_b⟩ := hsum_props B
  obtain ⟨hint_c, hint_sa, hint_b⟩ := hsum_props (A ∩ B)
  let H_BdiffA : ℝ → H →L[ℂ] H := fun r => ∑ y ∈ B \ A, H_term y r
  have hAB_sub : ∀ r, H_AB r - H_A r = H_BdiffA r := fun r => by
    have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
    have hunion : A ∪ (B \ A) = A ∪ B := Finset.union_sdiff_self_eq_union
    dsimp [H_AB, H_A, H_BdiffA]
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  have hB_sub : ∀ r, H_B r - H_int r = H_BdiffA r := fun r => by
    have hdisj : Disjoint (A ∩ B) (B \ A) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).1
    have hunion : (A ∩ B) ∪ (B \ A) = B := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    dsimp [H_B, H_int, H_BdiffA]
    have hsumB : ∑ z ∈ (A ∩ B) ∪ (B \ A), H_term z r =
        ∑ z ∈ A ∩ B, H_term z r + ∑ z ∈ B \ A, H_term z r := Finset.sum_union hdisj
    rw [hunion] at hsumB
    rw [hsumB, add_sub_cancel_left]
  let W : ℝ → H →L[ℂ] H := fun r =>
    dysonProp H_AB s r * dysonProp H_A r s * dysonProp H_int s r * dysonProp H_B r s
  let Diff : ℝ → H →L[ℂ] H := fun r =>
    heisenbergProp H_A r s (H_BdiffA r) - heisenbergProp H_int r s (H_BdiffA r)
  let D : ℝ → H →L[ℂ] H := fun r =>
    Complex.I • (dysonProp H_AB s r * dysonProp H_A r s * Diff r * dysonProp H_int s r * dysonProp H_B r s)
  have hW_deriv : ∀ r, HasDerivAt W (D r) r := fun r => by
    have h1 := dysonProp_hasDerivAt_right H_AB hAB_c hAB_sa (by positivity) hAB_b s r
    have h2 := dysonProp_hasDerivAt H_A hA_c (by positivity) hA_b r s
    have h3 := dysonProp_hasDerivAt_right H_int hint_c hint_sa (by positivity) hint_b s r
    have h4 := dysonProp_hasDerivAt H_B hB_c (by positivity) hB_b r s
    apply (((h1.mul h2).mul h3).mul h4).congr_deriv
    have hcancelA : dysonProp H_A r s * dysonProp H_A s r = 1 :=
      dysonProp_mul_symm H_A hA_c hA_sa (by positivity) hA_b r s
    have hcancelI : dysonProp H_int r s * dysonProp H_int s r = 1 :=
      dysonProp_mul_symm H_int hint_c hint_sa (by positivity) hint_b r s
    have hmid : dysonProp H_A r s * Diff r * dysonProp H_int s r =
        (H_AB r - H_A r) * dysonProp H_A r s * dysonProp H_int s r -
          dysonProp H_A r s * dysonProp H_int s r * (H_B r - H_int r) := by
      dsimp [Diff, heisenbergProp]
      rw [mul_sub, sub_mul, hAB_sub r, hB_sub r]
      congr 1
      · calc
          dysonProp H_A r s * (dysonProp H_A s r * H_BdiffA r * dysonProp H_A r s) * dysonProp H_int s r
              = (dysonProp H_A r s * dysonProp H_A s r) * H_BdiffA r * dysonProp H_A r s * dysonProp H_int s r := by
            simp [mul_assoc]
          _ = H_BdiffA r * dysonProp H_A r s * dysonProp H_int s r := by rw [hcancelA, one_mul]
      · calc
          dysonProp H_A r s * (dysonProp H_int s r * H_BdiffA r * dysonProp H_int r s) * dysonProp H_int s r
              = dysonProp H_A r s * dysonProp H_int s r * H_BdiffA r * (dysonProp H_int r s * dysonProp H_int s r) := by
            simp [mul_assoc]
          _ = dysonProp H_A r s * dysonProp H_int s r * H_BdiffA r := by rw [hcancelI, mul_one]
    have hD_rew : D r = Complex.I • (dysonProp H_AB s r *
        ((H_AB r - H_A r) * dysonProp H_A r s * dysonProp H_int s r -
          dysonProp H_A r s * dysonProp H_int s r * (H_B r - H_int r)) * dysonProp H_B r s) := by
      dsimp [D]
      congr 1
      calc
        dysonProp H_AB s r * dysonProp H_A r s * Diff r * dysonProp H_int s r * dysonProp H_B r s
            = dysonProp H_AB s r * (dysonProp H_A r s * Diff r * dysonProp H_int s r) * dysonProp H_B r s := by
          simp [mul_assoc]
        _ = _ := by rw [hmid]
    rw [hD_rew]
    change (((Complex.I • (dysonProp H_AB s r * H_AB r) * dysonProp H_A r s +
        dysonProp H_AB s r * ((-Complex.I) • (H_A r * dysonProp H_A r s))) * dysonProp H_int s r +
        (dysonProp H_AB s r * dysonProp H_A r s) * (Complex.I • (dysonProp H_int s r * H_int r))) * dysonProp H_B r s +
        (dysonProp H_AB s r * dysonProp H_A r s * dysonProp H_int s r) * ((-Complex.I) • (H_B r * dysonProp H_B r s))) = _
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, smul_sub, add_mul,
      mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
    abel
  have hD_cont : Continuous D := by
    have h1c : Continuous (fun r => dysonProp H_AB s r) :=
      continuous_iff_continuousAt.mpr fun r =>
        (dysonProp_hasDerivAt_right H_AB hAB_c hAB_sa (by positivity) hAB_b s r).continuousAt
    have h2c : Continuous (fun r => dysonProp H_A r s) := dysonProp_continuous H_A hA_c (by positivity) hA_b s
    have h2rc : Continuous (fun r => dysonProp H_A s r) :=
      continuous_iff_continuousAt.mpr fun r =>
        (dysonProp_hasDerivAt_right H_A hA_c hA_sa (by positivity) hA_b s r).continuousAt
    have h3c : Continuous (fun r => dysonProp H_int s r) :=
      continuous_iff_continuousAt.mpr fun r =>
        (dysonProp_hasDerivAt_right H_int hint_c hint_sa (by positivity) hint_b s r).continuousAt
    have h3lc : Continuous (fun r => dysonProp H_int r s) := dysonProp_continuous H_int hint_c (by positivity) hint_b s
    have h4c : Continuous (fun r => dysonProp H_B r s) := dysonProp_continuous H_B hB_c (by positivity) hB_b s
    have hBdc : Continuous H_BdiffA := cont_finset_sum _ _ fun y _ => hcont y
    have hDiffc : Continuous Diff :=
      ((h2rc.mul hBdc).mul h2c).sub ((h3c.mul hBdc).mul h3lc)
    exact ((((h1c.mul h2c).mul hDiffc).mul h3c).mul h4c).const_smul Complex.I
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun r _ => hW_deriv r) (hD_cont.intervalIntegrable s t)
  have hWs : W s = 1 := by simp [W, dysonProp_self]
  have hnorm_eq : ‖dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s‖ =
      ‖W t - W s‖ := by
    rw [hWs, norm_sub_rev (W t) 1]
    have hmul : dysonProp H_AB s t *
        (dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s) = 1 - W t := by
      rw [mul_sub, dysonProp_mul_symm H_AB hAB_c hAB_sa (by positivity) hAB_b s t]
      simp [W, mul_assoc]
    have h1 : ‖1 - W t‖ ≤ ‖dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s‖ := by
      rw [← hmul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (dysonProp_norm_le H_AB hAB_c hAB_sa (by positivity) hAB_b s t)
          (norm_nonneg _)).trans_eq (one_mul _))
    have h2 : ‖dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s‖ ≤ ‖1 - W t‖ := by
      have hrec : dysonProp H_AB t s - dysonProp H_A t s * dysonProp H_int s t * dysonProp H_B t s =
          dysonProp H_AB t s * (1 - W t) := by
        rw [← hmul, ← mul_assoc, dysonProp_mul_symm H_AB hAB_c hAB_sa (by positivity) hAB_b t s, one_mul]
      rw [hrec]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (dysonProp_norm_le H_AB hAB_c hAB_sa (by positivity) hAB_b t s)
          (norm_nonneg _)).trans_eq (one_mul _))
    exact le_antisymm h2 h1
  rw [hnorm_eq, ← hftc]
  have hDiff_bd : ∀ r ∈ Icc s t,
      ‖Diff r‖ ≤ 2 * J0 ^ 2 * (t - s) *
        ∑ y ∈ B \ A, ∑ z ∈ A \ B,
          Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) := by
    intro r hr
    have hDiff_sum : Diff r = ∑ y ∈ B \ A,
        (heisenbergProp H_A r s (H_term y r) - heisenbergProp H_int r s (H_term y r)) := by
      dsimp [Diff, heisenbergProp, H_BdiffA]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hDiff_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    let H_termA : A → ℝ → H →L[ℂ] H := fun a u => H_term a.1 u
    let adjA : A → Finset A := fun a => Finset.univ.filter fun b : A => b.1 ∈ adj a.1
    let XA : Finset A := Finset.univ.filter fun a : A => a.1 ∈ adj y
    let SA : Finset A := Finset.univ.filter fun a : A => a.1 ∈ B
    let dA : A → ℕ := fun a => dist y a.1
    have hHA_eq : (fun u => ∑ a : A, H_termA a u) = H_A := by
      funext u; dsimp [H_A, H_termA]; exact Finset.sum_attach A (fun z => H_term z u)
    have hHint_eq : (fun u => ∑ a ∈ SA, H_termA a u) = H_int := by
      funext u; dsimp [H_int, H_termA, SA]
      rw [← Finset.sum_coe_sort (A ∩ B)]
      refine Finset.sum_bij (fun a ha => (⟨a.1, Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩⟩ : ↥(A ∩ B)))
        (fun _ _ => Finset.mem_univ _)
        (fun a1 _ a2 _ h => Subtype.ext (congrArg (fun x : ↥(A ∩ B) => x.1) h))
        (fun b _ => ⟨⟨b.1, (Finset.mem_inter.mp b.2).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp b.2).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hdegA : ∀ a : A, (adjA a).card ≤ Δ := fun a => by
      have hinj : Set.InjOn Subtype.val ((adjA a : Finset A) : Set A) := fun _ _ _ _ h => Subtype.ext h
      have hsub : (adjA a).image Subtype.val ⊆ adj a.1 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        exact (Finset.mem_filter.mp hb).2
      calc
        (adjA a).card = ((adjA a).image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (adj a.1).card := Finset.card_le_card hsub
        _ ≤ Δ := hdeg a.1
    have hrest := operator_lieb_robinson_restriction H_termA J0 hJ0
      (fun a => hcont a.1) (fun a u => hsa a.1 u) (fun a u => hbdd a.1 u)
      adjA Δ hdegA
      (fun a b hb u1 u2 => hoverlap a.1 b.1 (fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) u1 u2)
      (H_term y r) XA SA dA
      (fun a ha u => (hoverlap y a.1 (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) u r).symm)
      (fun a ha => hdist_adj y a.1 (Finset.mem_filter.mp ha).2)
      (fun a b hb => hdist_step y a.1 b.1 (Finset.mem_filter.mp hb).2)
      r s hr.1
    rw [hHA_eq, hHint_eq] at hrest
    have hsum_compl : ∑ a ∈ SAᶜ, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (r - s) - (dA a : ℝ)) =
        ∑ z ∈ A \ B, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (r - s) - (dist y z : ℝ)) := by
      refine Finset.sum_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_sdiff.mpr ⟨a.2, fun hb =>
          (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩)
        (fun a1 _ a2 _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_sdiff.mp hz).1⟩,
          Finset.mem_compl.mpr fun hm => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mp hm).2, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum_compl] at hrest
    refine hrest.trans ?_
    have h1 : 2 * ‖H_term y r‖ * J0 * (r - s) ≤ 2 * J0 ^ 2 * (t - s) := by
      have hJ := hbdd y r
      have hrs : r - s ≤ t - s := by linarith [hr.2]
      have hrs0 : 0 ≤ r - s := by linarith [hr.1]
      have ha : 2 * ‖H_term y r‖ * J0 ≤ 2 * J0 ^ 2 := by nlinarith
      exact mul_le_mul ha hrs hrs0 (by positivity)
    have h2 : ∑ z ∈ A \ B, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (r - s) - (dist y z : ℝ)) ≤
        ∑ z ∈ A \ B, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) := by
      apply Finset.sum_le_sum; intro z _
      apply Real.exp_le_exp.mpr
      have hrs : r - s ≤ t - s := by linarith [hr.2]
      have hcoeff : 0 ≤ 2 * Real.exp 1 * J0 * (Δ : ℝ) := by positivity
      nlinarith
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
  have hD_bd : ∀ r ∈ uIoc s t,
      ‖D r‖ ≤ 2 * J0 ^ 2 * (t - s) *
        ∑ y ∈ B \ A, ∑ z ∈ A \ B,
          Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) := by
    intro r hr
    rw [uIoc_of_le hst] at hr
    dsimp [D]
    rw [norm_smul, Complex.norm_I, one_mul]
    have h1 := dysonProp_norm_le H_AB hAB_c hAB_sa (by positivity) hAB_b s r
    have h2 := dysonProp_norm_le H_A hA_c hA_sa (by positivity) hA_b r s
    have h3 := dysonProp_norm_le H_int hint_c hint_sa (by positivity) hint_b s r
    have h4 := dysonProp_norm_le H_B hB_c hB_sa (by positivity) hB_b r s
    have hmul : ‖dysonProp H_AB s r * dysonProp H_A r s * Diff r * dysonProp H_int s r * dysonProp H_B r s‖ ≤
        ‖Diff r‖ := by
      calc
        _ ≤ ‖dysonProp H_AB s r * dysonProp H_A r s * Diff r * dysonProp H_int s r‖ * ‖dysonProp H_B r s‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖dysonProp H_AB s r * dysonProp H_A r s * Diff r‖ * ‖dysonProp H_int s r‖ * 1 :=
          mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) h4 (norm_nonneg _) (by positivity)
        _ ≤ ‖dysonProp H_AB s r * dysonProp H_A r s‖ * ‖Diff r‖ * 1 * 1 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) h3 (norm_nonneg _) (by positivity))
            (by norm_num)
        _ ≤ (‖dysonProp H_AB s r‖ * ‖dysonProp H_A r s‖) * ‖Diff r‖ * 1 * 1 := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (1 * 1) * ‖Diff r‖ * 1 * 1 := by
          gcongr
        _ = ‖Diff r‖ := by ring
    exact hmul.trans (hDiff_bd r ⟨hr.1.le, hr.2⟩)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hD_bd
  rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hint
  linarith [show 2 * J0 ^ 2 * (t - s) *
      (∑ y ∈ B \ A, ∑ z ∈ A \ B, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ))) *
      (t - s) =
    2 * J0 ^ 2 * (t - s) ^ 2 *
      ∑ y ∈ B \ A, ∑ z ∈ A \ B, Real.exp (2 * Real.exp 1 * J0 * (Δ : ℝ) * (t - s) - (dist y z : ℝ)) by ring]

end OperatorLiebRobinsonAndHHKL

section InteractionPictureLocalPrediction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem interaction_picture_restriction_bound {M P : ℕ}
    (B : Fin P → H →L[ℂ] H) (hB_comm : ∀ p q, Commute (B p) (B q)) (hB_sa : ∀ p, IsSelfAdjoint (B p))
    (C : Fin M → H →L[ℂ] H) (hC_sa : ∀ e, IsSelfAdjoint (C e))
    (R : ℝ) (hC_norm : ∀ e, ‖C e‖ ≤ R ^ 2)
    (inc : Fin M → Finset (Fin P))
    (hBC_far : ∀ e, ∀ p ∉ inc e, Commute (B p) (C e))
    (adj : Fin M → Finset (Fin M)) (Δ : ℕ) (hdeg : ∀ e, (adj e).card ≤ Δ)
    (hdisj : ∀ e e', e' ∉ adj e → Disjoint (inc e) (inc e') ∧ Commute (C e') (C e))
    (O : H →L[ℂ] H) (incO : Finset (Fin P)) (X : Finset (Fin M)) (d : Fin M → ℕ)
    (hBO_far : ∀ p ∉ incO, Commute (B p) O)
    (hOX : ∀ e ∉ X, Disjoint incO (inc e) ∧ Commute O (C e))
    (hX : ∀ e ∈ X, d e = 0)
    (hstep : ∀ e, ∀ e' ∈ adj e, d e ≤ d e' + 1)
    (Λ_r Λ_half : Finset (Fin M)) (hsub : Λ_half ⊆ Λ_r)
    (t : ℝ) (ht : 0 ≤ t) :
    let Btot := ∑ p : Fin P, B p
    let H_r := Btot + ∑ e ∈ Λ_r, C e
    let H_half := Btot + ∑ e ∈ Λ_half, C e
    ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • H_r) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_r) -
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H_half) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_half)‖ ≤
      2 * ‖O‖ * R ^ 2 * t *
        ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ)) := by
  intro Btot H_r H_half
  have hBsa : IsSelfAdjoint Btot := by
    dsimp [Btot]; rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun p _ => (hB_sa p).star_eq
  let UB := boundedUnitaryGroup Btot hBsa
  let C_I : Fin M → ℝ → H →L[ℂ] H := fun e s =>
    NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C e *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot)
  have hCI_cont (e : Fin M) : Continuous (C_I e) := by
    have hUB : Continuous UB.U :=
      continuous_iff_continuousAt.mpr fun r => (UB.hasDeriv_op r).continuousAt
    have hpos : Continuous (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • Btot)) := by
      have heq : (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • Btot)) = fun r => UB.U (-r) := by
        funext r; dsimp [UB, boundedUnitaryGroup]; congr 1; simp
      rw [heq]; exact hUB.comp continuous_neg
    exact (hpos.mul continuous_const).mul hUB
  have hCI_sa (e : Fin M) (s : ℝ) : IsSelfAdjoint (C_I e s) := by
    have hadj : ContinuousLinearMap.adjoint (UB.U s) = UB.U (-s) := by
      have h1 : UB.U s = dysonProp (fun _ => Btot) s 0 := by
        rw [dysonProp_const Btot hBsa s 0]; simp [UB, boundedUnitaryGroup]
      have h2 : UB.U (-s) = dysonProp (fun _ => Btot) 0 s := by
        rw [dysonProp_const Btot hBsa 0 s]; simp [UB, boundedUnitaryGroup]
      rw [h1, h2, dysonProp_adjoint (fun _ => Btot) continuous_const (fun _ => hBsa)
        (norm_nonneg Btot) (fun _ => le_rfl) s 0]
    have hrew : C_I e s = star (UB.U s) * C e * UB.U s := by
      change _ = ContinuousLinearMap.adjoint (UB.U s) * C e * UB.U s
      rw [hadj]; dsimp [C_I, UB, boundedUnitaryGroup]; congr 2; congr 1; simp
    rw [IsSelfAdjoint, hrew, star_mul, star_mul, star_star, (hC_sa e).star_eq, mul_assoc]
  have hCI_bdd (e : Fin M) (s : ℝ) : ‖C_I e s‖ ≤ R ^ 2 :=
    (dressed_operator_locality B hB_comm hB_sa (inc e) (C e) (hBC_far e) s).2.trans (hC_norm e)
  have hCI_comm : ∀ e e', e' ∉ adj e → ∀ s u, Commute (C_I e' s) (C_I e u) := by
    intro e e' hne s u
    obtain ⟨hd, hc⟩ := hdisj e e' hne
    have hl1 := (dressed_operator_locality B hB_comm hB_sa (inc e') (C e') (hBC_far e') s).1
    have hl2 := (dressed_operator_locality B hB_comm hB_sa (inc e) (C e) (hBC_far e) u).1
    change C_I e' s = _ at hl1
    change C_I e u = _ at hl2
    rw [hl1, hl2]
    let B1 := ∑ p ∈ inc e', B p
    let B2 := ∑ p ∈ inc e, B p
    have hB1B2 : Commute B1 B2 :=
      Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ => hB_comm p q
    have hB1Ce : Commute B1 (C e) :=
      Commute.sum_left _ _ _ fun p hp => hBC_far e p (Finset.disjoint_right.mp hd hp)
    have hB2Ce' : Commute B2 (C e') :=
      Commute.sum_left _ _ _ fun p hp => hBC_far e' p (Finset.disjoint_left.mp hd hp)
    have hE1_Ce := comm_exp_of_comm hB1Ce (Complex.I * (s : ℂ))
    have hE1n_Ce := comm_exp_of_comm hB1Ce (-Complex.I * (s : ℂ))
    have hE2_Ce' := (comm_exp_of_comm hB2Ce' (Complex.I * (u : ℂ))).symm
    have hE2n_Ce' := (comm_exp_of_comm hB2Ce' (-Complex.I * (u : ℂ))).symm
    have hE1p_E2p : Commute (NormedSpace.exp ((Complex.I * (s : ℂ)) • B1))
        (NormedSpace.exp ((Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1p_E2n : Commute (NormedSpace.exp ((Complex.I * (s : ℂ)) • B1))
        (NormedSpace.exp ((-Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1n_E2p : Commute (NormedSpace.exp ((-Complex.I * (s : ℂ)) • B1))
        (NormedSpace.exp ((Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1n_E2n : Commute (NormedSpace.exp ((-Complex.I * (s : ℂ)) • B1))
        (NormedSpace.exp ((-Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    exact ((hE1p_E2p.mul_left hE2_Ce').mul_left hE1n_E2p).mul_right
      (((hE1_Ce.mul_left hc).mul_left hE1n_Ce).mul_right
        ((hE1p_E2n.mul_left hE2n_Ce').mul_left hE1n_E2n))
  let O_I : H →L[ℂ] H :=
    NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot) * O *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot)
  have hOI_norm : ‖O_I‖ ≤ ‖O‖ := (dressed_operator_locality B hB_comm hB_sa incO O hBO_far t).2
  have hOI_comm : ∀ e ∉ X, ∀ u, Commute O_I (C_I e u) := by
    intro e he u
    obtain ⟨hd, hc⟩ := hOX e he
    have hl1 := (dressed_operator_locality B hB_comm hB_sa incO O hBO_far t).1
    have hl2 := (dressed_operator_locality B hB_comm hB_sa (inc e) (C e) (hBC_far e) u).1
    change O_I = _ at hl1
    change C_I e u = _ at hl2
    rw [hl1, hl2]
    let B1 := ∑ p ∈ incO, B p
    let B2 := ∑ p ∈ inc e, B p
    have hB1B2 : Commute B1 B2 :=
      Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ => hB_comm p q
    have hB1Ce : Commute B1 (C e) :=
      Commute.sum_left _ _ _ fun p hp => hBC_far e p (Finset.disjoint_left.mp hd hp)
    have hB2O : Commute B2 O :=
      Commute.sum_left _ _ _ fun p hp => hBO_far p (Finset.disjoint_right.mp hd hp)
    have hE1_Ce := comm_exp_of_comm hB1Ce (Complex.I * (t : ℂ))
    have hE1n_Ce := comm_exp_of_comm hB1Ce (-Complex.I * (t : ℂ))
    have hE2_O := (comm_exp_of_comm hB2O (Complex.I * (u : ℂ))).symm
    have hE2n_O := (comm_exp_of_comm hB2O (-Complex.I * (u : ℂ))).symm
    have hE1p_E2p : Commute (NormedSpace.exp ((Complex.I * (t : ℂ)) • B1))
        (NormedSpace.exp ((Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1p_E2n : Commute (NormedSpace.exp ((Complex.I * (t : ℂ)) • B1))
        (NormedSpace.exp ((-Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1n_E2p : Commute (NormedSpace.exp ((-Complex.I * (t : ℂ)) • B1))
        (NormedSpace.exp ((Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    have hE1n_E2n : Commute (NormedSpace.exp ((-Complex.I * (t : ℂ)) • B1))
        (NormedSpace.exp ((-Complex.I * (u : ℂ)) • B2)) :=
      ((hB1B2.smul_left _).smul_right _).exp_left.exp_right
    exact ((hE1p_E2p.mul_left hE2_O).mul_left hE1n_E2p).mul_right
      (((hE1_Ce.mul_left hc).mul_left hE1n_Ce).mul_right
        ((hE1p_E2n.mul_left hE2n_O).mul_left hE1n_E2n))
  have hheis_eq : ∀ (Λ : Finset (Fin M)),
      heisenbergProp (fun s => ∑ e ∈ Λ, C_I e s) t 0 O_I =
        NormedSpace.exp ((Complex.I * (t : ℂ)) • (Btot + ∑ e ∈ Λ, C e)) * O *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • (Btot + ∑ e ∈ Λ, C e)) := by
    intro Λ
    let CΛ := ∑ e ∈ Λ, C e
    have hCΛ_sa : IsSelfAdjoint CΛ := by
      dsimp [CΛ]; rw [IsSelfAdjoint, star_sum]; exact Finset.sum_congr rfl fun e _ => (hC_sa e).star_eq
    have hsum_eq : (fun s : ℝ => ∑ e ∈ Λ, C_I e s) =
        fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * CΛ *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) := by
      funext s; dsimp [C_I, CΛ]; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [heisenbergProp, hsum_eq]
    have h1 := dysonProp_interaction_eq Btot CΛ hBsa hCΛ_sa t 0
    have h2 := dysonProp_interaction_eq Btot CΛ hBsa hCΛ_sa 0 t
    simp only [sub_zero, zero_sub, Complex.ofReal_zero, mul_zero, zero_smul, NormedSpace.exp_zero,
      mul_one, one_mul, Complex.ofReal_neg, neg_mul_neg] at h1 h2
    rw [h1, h2]
    dsimp [O_I]
    have hcancel1 : NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot) = 1 := by
      have h := UB.add_eq t (-t)
      simp only [add_neg_cancel, UB.zero_eq] at h
      have hpos : UB.U (-t) = NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot) := by
        dsimp [UB, boundedUnitaryGroup]; congr 1; simp
      rw [← hpos]; exact h.symm
    calc
      NormedSpace.exp ((Complex.I * (t : ℂ)) • (Btot + CΛ)) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot) *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot) * O *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot)) *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • (Btot + CΛ)))
          = NormedSpace.exp ((Complex.I * (t : ℂ)) • (Btot + CΛ)) *
              (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot) *
                NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot)) * O *
              (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Btot) *
                NormedSpace.exp ((Complex.I * (t : ℂ)) • Btot)) *
              NormedSpace.exp ((-Complex.I * (t : ℂ)) • (Btot + CΛ)) := by simp [mul_assoc]
      _ = _ := by rw [hcancel1, mul_one, mul_one]
  rw [← hheis_eq Λ_r, ← hheis_eq Λ_half]
  let C_Ir : Λ_r → ℝ → H →L[ℂ] H := fun e s => C_I e.1 s
  let adjR : Λ_r → Finset Λ_r := fun e => Finset.univ.filter fun e' : Λ_r => e'.1 ∈ adj e.1
  let XR : Finset Λ_r := Finset.univ.filter fun e : Λ_r => e.1 ∈ X
  let SR : Finset Λ_r := Finset.univ.filter fun e : Λ_r => e.1 ∈ Λ_half
  let dR : Λ_r → ℕ := fun e => d e.1
  have hfull_eq : (fun s => ∑ e : Λ_r, C_Ir e s) = fun s => ∑ e ∈ Λ_r, C_I e s := by
    funext s; exact Finset.sum_attach Λ_r (fun e => C_I e s)
  have hsub_eq : (fun s => ∑ e ∈ SR, C_Ir e s) = fun s => ∑ e ∈ Λ_half, C_I e s := by
    funext s; dsimp [C_Ir, SR]
    refine Finset.sum_bij (fun e _ => e.1)
      (fun e he => (Finset.mem_filter.mp he).2)
      (fun e1 _ e2 _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, hsub he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
      (fun _ _ => rfl)
  have hdegR : ∀ e : Λ_r, (adjR e).card ≤ Δ := fun e => by
    have hinj : Set.InjOn Subtype.val ((adjR e : Finset Λ_r) : Set Λ_r) := fun _ _ _ _ h => Subtype.ext h
    have hsub' : (adjR e).image Subtype.val ⊆ adj e.1 := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩; exact (Finset.mem_filter.mp hb).2
    calc
      (adjR e).card = ((adjR e).image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (adj e.1).card := Finset.card_le_card hsub'
      _ ≤ Δ := hdeg e.1
  have hrest := operator_lieb_robinson_restriction C_Ir (R ^ 2) (sq_nonneg R)
    (fun e => hCI_cont e.1) (fun e s => hCI_sa e.1 s) (fun e s => hCI_bdd e.1 s)
    adjR Δ hdegR
    (fun e e' hne s u => hCI_comm e.1 e'.1 (fun h => hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) s u)
    O_I XR SR dR
    (fun e he u => hOI_comm e.1 (fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) u)
    (fun e he => hX e.1 (Finset.mem_filter.mp he).2)
    (fun e e' he' => hstep e.1 e'.1 (Finset.mem_filter.mp he').2)
    t 0 ht
  rw [hfull_eq, hsub_eq, sub_zero] at hrest
  have hsum_compl : ∑ e ∈ SRᶜ, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (dR e : ℝ)) =
      ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ)) := by
    refine Finset.sum_bij (fun e _ => e.1)
      (fun e he => Finset.mem_sdiff.mpr ⟨e.2, fun hm =>
        (Finset.mem_compl.mp he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
      (fun e1 _ e2 _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, (Finset.mem_sdiff.mp he).1⟩,
        Finset.mem_compl.mpr fun hm => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mp hm).2, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_compl] at hrest
  refine hrest.trans ?_
  have h1 : 2 * ‖O_I‖ * R ^ 2 * t ≤ 2 * ‖O‖ * R ^ 2 * t := by
    have hcoeff : 0 ≤ R ^ 2 * t := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

def excessProj {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) : H →L[ℂ] H :=
  ∑ j ∈ sys.shells.filter (fun j => R < sys.g * ((j e : ℝ) + 1)), sys.Q j

def cappedKin {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) : H →L[ℂ] H :=
  sys.T e * (1 - excessProj sys e R) + ((R ^ 2 : ℝ) : ℂ) • excessProj sys e R

theorem excessProj_sa {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) :
    IsSelfAdjoint (excessProj sys e R) := by
  dsimp [excessProj]
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun j _ => (sys.Q_sa j).star_eq

theorem excessProj_comm_T {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) :
    Commute (sys.T e) (excessProj sys e R) := by
  dsimp [excessProj]
  exact Commute.sum_right _ _ _ fun j _ => (sys.T_diag e j).symm

theorem cappedKin_sa {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) :
    IsSelfAdjoint (cappedKin sys e R) := by
  dsimp [cappedKin]
  have h1 : IsSelfAdjoint (sys.T e * (1 - excessProj sys e R)) := by
    rw [IsSelfAdjoint, star_mul, (sys.T_sa e).star_eq, star_sub, star_one,
      (excessProj_sa sys e R).star_eq]
    have hcomm := (excessProj_comm_T sys e R).eq
    rw [sub_mul, mul_sub, one_mul, mul_one, hcomm]
  have h2 : IsSelfAdjoint (((R ^ 2 : ℝ) : ℂ) • excessProj sys e R) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, (excessProj_sa sys e R).star_eq]
  exact h1.add h2

theorem T_sub_cappedKin {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) (R : ℝ) :
    sys.T e - cappedKin sys e R = (sys.T e - ((R ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) * excessProj sys e R := by
  dsimp [cappedKin]
  simp only [mul_sub, sub_mul, mul_one, smul_mul_assoc, one_mul]
  abel

theorem cappedKin_norm_le {M P : ℕ} (sys : ShellSystem H M P) (e : Fin M) {R : ℝ} :
    ‖cappedKin sys e R‖ ≤ R ^ 2 := by
  have hT_shell_norm (j : Fin M → ℕ) (v : H) :
      ‖sys.T e (sys.Q j v)‖ ≤ sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 * ‖sys.Q j v‖ := by
    let Mj : ℝ := sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2
    have hMj_nn : 0 ≤ Mj := by dsimp [Mj]; positivity
    let S : H →L[ℂ] H := sys.Q j * sys.T e * sys.Q j
    let B : H →L[ℂ] H := S - (Mj / 2 : ℝ) • (1 : H →L[ℂ] H)
    have hS_sa : IsSelfAdjoint S := by
      dsimp [S]; rw [IsSelfAdjoint, star_mul, star_mul, (sys.Q_sa j).star_eq, (sys.T_sa e).star_eq, mul_assoc]
    have hB_sa : IsSelfAdjoint B := by
      dsimp [B]; refine hS_sa.sub ?_
      rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
    have hB_quad : ∀ x : H, |(⟪x, B x⟫_ℂ).re| ≤ (Mj / 2) * ‖x‖ ^ 2 := fun x => by
      have hself : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hS_eq : (⟪x, S x⟫_ℂ).re = (⟪sys.Q j x, sys.T e (sys.Q j x)⟫_ℂ).re := by
        dsimp [S]; rw [clm_mul_apply, clm_mul_apply, ← isSelfAdjoint_inner (sys.Q_sa j)]
      have hS_nn : 0 ≤ (⟪x, S x⟫_ℂ).re := by
        rw [hS_eq]; exact (by positivity : 0 ≤ sys.g ^ 2 * (j e : ℝ) ^ 2 * ‖sys.Q j x‖ ^ 2).trans (sys.T_lower e j x)
      have hQx_le : ‖sys.Q j x‖ ≤ ‖x‖ := by
        have hsq : ‖sys.Q j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have h1 : ⟪sys.Q j x, sys.Q j x⟫_ℂ = ⟪sys.Q j x, x⟫_ℂ := by
            rw [isSelfAdjoint_inner (sys.Q_sa j), sys.Q_apply_idem, ← isSelfAdjoint_inner (sys.Q_sa j)]
          have h2 : ‖sys.Q j x‖ ^ 2 = (⟪sys.Q j x, x⟫_ℂ).re := by
            rw [← h1, inner_self_eq_norm_sq_to_K]
            change ‖sys.Q j x‖ ^ 2 = ((‖sys.Q j x‖ : ℂ) ^ 2).re
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          have h3 : (⟪sys.Q j x, x⟫_ℂ).re ≤ ‖sys.Q j x‖ * ‖x‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          nlinarith [sq_nonneg (‖sys.Q j x‖ - ‖x‖)]
        nlinarith [norm_nonneg (sys.Q j x), norm_nonneg x]
      have hS_ub : (⟪x, S x⟫_ℂ).re ≤ Mj * ‖x‖ ^ 2 := by
        rw [hS_eq]
        exact (sys.T_upper e j x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQx_le 2) hMj_nn)
      have hB_re : (⟪x, B x⟫_ℂ).re = (⟪x, S x⟫_ℂ).re - (Mj / 2) * ‖x‖ ^ 2 := by
        change (⟪x, S x - (Mj / 2 : ℝ) • x⟫_ℂ).re = _
        rw [clm_real_smul_eq_complex, inner_sub_right, inner_smul_right,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hself]
      rw [hB_re, abs_le]; constructor <;> linarith
    have hB_norm : ‖B‖ ≤ Mj / 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      by_cases hBx : B x = 0
      · rw [hBx, norm_zero]; positivity
      · have hpos : 0 < ‖B x‖ := norm_pos_iff.mpr hBx
        let α : ℝ := Real.sqrt (‖B x‖ / ‖x‖)
        have hx0 : ‖x‖ ≠ 0 := by
          intro h0; apply hBx; rw [norm_eq_zero.mp h0, map_zero]
        have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hpos hx_pos)
        have hpol : 4 * ‖B x‖ ^ 2 = (⟪((α : ℂ) • x) + (((α⁻¹ : ℝ) : ℂ) • B x),
            B (((α : ℂ) • x) + (((α⁻¹ : ℝ) : ℂ) • B x))⟫_ℂ).re -
            (⟪((α : ℂ) • x) - (((α⁻¹ : ℝ) : ℂ) • B x),
            B (((α : ℂ) • x) - (((α⁻¹ : ℝ) : ℂ) • B x))⟫_ℂ).re := by
          have hself_Bx : (⟪B x, B x⟫_ℂ).re = ‖B x‖ ^ 2 := by
            rw [inner_self_eq_norm_sq_to_K]; change ((‖B x‖ : ℂ) ^ 2).re = ‖B x‖ ^ 2
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          have h1 : ⟪x, B (B x)⟫_ℂ = ⟪B x, B x⟫_ℂ := (isSelfAdjoint_inner hB_sa x (B x)).symm
          have hmul_re : ∀ (c : ℝ) (z : ℂ), ((c : ℂ) * z).re = c * z.re := fun c z => by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
            inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal, h1, mul_add, mul_sub, Complex.add_re, Complex.sub_re,
            hmul_re, hself_Bx]
          have hαne : α ≠ 0 := hα_pos.ne'
          field_simp [hαne]; ring
        have hpar : ‖((α : ℂ) • x) + (((α⁻¹ : ℝ) : ℂ) • B x)‖ ^ 2 +
            ‖((α : ℂ) • x) - (((α⁻¹ : ℝ) : ℂ) • B x)‖ ^ 2 =
            2 * (α ^ 2 * ‖x‖ ^ 2 + α⁻¹ ^ 2 * ‖B x‖ ^ 2) := by
          have h := parallelogram_law_with_norm ℂ ((α : ℂ) • x) (((α⁻¹ : ℝ) : ℂ) • B x)
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos hα_pos, abs_of_pos (inv_pos.mpr hα_pos),
            mul_pow, mul_pow] at h
          linarith
        have hbound1 := (le_abs_self _).trans (hB_quad (((α : ℂ) • x) + (((α⁻¹ : ℝ) : ℂ) • B x)))
        have hbound2 := (neg_le_abs _).trans (hB_quad (((α : ℂ) • x) - (((α⁻¹ : ℝ) : ℂ) • B x)))
        have hα2 : α ^ 2 = ‖B x‖ / ‖x‖ := Real.sq_sqrt (by positivity)
        have hsum_val : α ^ 2 * ‖x‖ ^ 2 + α⁻¹ ^ 2 * ‖B x‖ ^ 2 = 2 * ‖B x‖ * ‖x‖ := by
          rw [inv_pow, hα2]; field_simp [hx0, hpos.ne']; ring
        have h4 : 4 * ‖B x‖ ^ 2 ≤ (Mj / 2) * (2 * (2 * ‖B x‖ * ‖x‖)) := by
          calc
            4 * ‖B x‖ ^ 2 ≤ (Mj / 2) * (‖((α : ℂ) • x) + (((α⁻¹ : ℝ) : ℂ) • B x)‖ ^ 2 +
                ‖((α : ℂ) • x) - (((α⁻¹ : ℝ) : ℂ) • B x)‖ ^ 2) := by linarith
            _ = (Mj / 2) * (2 * (2 * ‖B x‖ * ‖x‖)) := by rw [hpar, hsum_val]
        nlinarith
    have hSQ : S (sys.Q j v) = sys.T e (sys.Q j v) := by
      dsimp [S]
      have hcomm := congrArg (fun L : H →L[ℂ] H => L (sys.Q j v)) (sys.T_diag e j)
      change sys.Q j (sys.T e (sys.Q j v)) = sys.T e (sys.Q j (sys.Q j v)) at hcomm
      rw [clm_mul_apply, clm_mul_apply, sys.Q_apply_idem, hcomm, sys.Q_apply_idem]
    have hS_norm : ‖S (sys.Q j v)‖ ≤ Mj * ‖sys.Q j v‖ := by
      have hsplit : S (sys.Q j v) = B (sys.Q j v) + (Mj / 2 : ℝ) • sys.Q j v := by
        dsimp [B]; simp
      rw [hsplit]
      have h1 : ‖B (sys.Q j v)‖ ≤ (Mj / 2) * ‖sys.Q j v‖ :=
        (ContinuousLinearMap.le_opNorm B _).trans (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _))
      have h2 : ‖(Mj / 2 : ℝ) • sys.Q j v‖ = (Mj / 2) * ‖sys.Q j v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (norm_add_le _ _).trans (by linarith)
    simpa [hSQ, Mj] using hS_norm
  have hQ_cap (j : Fin M → ℕ) (hj : j ∈ sys.shells) (v : H) :
      sys.Q j (cappedKin sys e R v) =
        if R < sys.g * ((j e : ℝ) + 1) then ((R ^ 2 : ℝ) : ℂ) • sys.Q j v else sys.T e (sys.Q j v) := by
    have hQ_exc : sys.Q j (excessProj sys e R v) =
        if R < sys.g * ((j e : ℝ) + 1) then sys.Q j v else 0 := by
      dsimp [excessProj]
      rw [clm_sum_apply, map_sum]
      by_cases hgt : R < sys.g * ((j e : ℝ) + 1)
      · rw [ite_eq_left hgt, Finset.sum_eq_single j]
        · exact sys.Q_apply_idem j v
        · intro k _ hne; exact sys.Q_apply_orth (Ne.symm hne) v
        · intro hm; exact absurd (Finset.mem_filter.mpr ⟨hj, hgt⟩) hm
      · rw [ite_eq_right hgt]
        apply Finset.sum_eq_zero; intro k hk
        have hne : j ≠ k := by
          intro heq; subst heq; exact hgt (Finset.mem_filter.mp hk).2
        exact sys.Q_apply_orth hne v
    have hQ_T : sys.Q j (sys.T e ((1 - excessProj sys e R) v)) =
        sys.T e (sys.Q j ((1 - excessProj sys e R) v)) := by
      exact congrArg (fun L : H →L[ℂ] H => L ((1 - excessProj sys e R) v)) (sys.T_diag e j)
    change sys.Q j (sys.T e ((1 - excessProj sys e R) v) + ((R ^ 2 : ℝ) : ℂ) • excessProj sys e R v) = _
    rw [map_add, map_smul, hQ_T, clm_sub_apply, clm_one_apply, map_sub, hQ_exc]
    by_cases hgt : R < sys.g * ((j e : ℝ) + 1)
    · simp [hgt]
    · simp [hgt]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg R)
  intro v
  have hsq : ‖cappedKin sys e R v‖ ^ 2 ≤ (R ^ 2 * ‖v‖) ^ 2 := by
    rw [← sys.parseval (cappedKin sys e R v), mul_pow, ← sys.parseval v, Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    rw [hQ_cap j hj v]
    by_cases hgt : R < sys.g * ((j e : ℝ) + 1)
    · rw [ite_eq_left hgt, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R), mul_pow]
    · rw [ite_eq_right hgt]
      have hle : sys.g * ((j e : ℝ) + 1) ≤ R := not_lt.mp hgt
      have hsq_le : sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 ≤ R ^ 2 := by
        have := pow_le_pow_left₀ (by have := sys.hg0; positivity) hle 2
        simpa [mul_pow] using this
      have hn := (hT_shell_norm j v).trans (mul_le_mul_of_nonneg_right hsq_le (norm_nonneg _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (mul_pow _ _ _)
  nlinarith [norm_nonneg (cappedKin sys e R v), mul_nonneg (sq_nonneg R) (norm_nonneg v)]

theorem end_to_end_local_prediction {M P : ℕ} (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E R : ℝ) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (hV_comm : ∀ p q, Commute (sys.V p) (sys.V q))
    (hTV_far : ∀ e p, e ∉ sys.supp p → Commute (sys.V p) (sys.T e))
    (hQV_far : ∀ e p, e ∉ sys.supp p → Commute (sys.V p) (excessProj sys e R))
    (hTT_comm : ∀ e e', Commute (sys.T e) (sys.T e'))
    (hTQ_comm : ∀ e e', Commute (sys.T e) (excessProj sys e' R))
    (hQQ_comm : ∀ e e', Commute (excessProj sys e R) (excessProj sys e' R))
    (adj : Fin M → Finset (Fin M)) (Δ : ℕ) (hdeg : ∀ e, (adj e).card ≤ Δ)
    (hadj_plaq : ∀ e e', e' ∉ adj e → ∀ p : Fin P, ¬ (e ∈ sys.supp p ∧ e' ∈ sys.supp p))
    (O : H →L[ℂ] H) (hO_sa : IsSelfAdjoint O) (hO_norm : ‖O‖ ≤ 1)
    (incO : Finset (Fin P)) (X : Finset (Fin M)) (d : Fin M → ℕ)
    (hBO_far : ∀ p ∉ incO, Commute (sys.V p) O)
    (hOX_plaq : ∀ e ∉ X, ∀ p ∈ incO, e ∉ sys.supp p)
    (hOX_T : ∀ e ∉ X, Commute O (sys.T e))
    (hOX_Q : ∀ e ∉ X, Commute O (excessProj sys e R))
    (hX : ∀ e ∈ X, d e = 0)
    (hstep : ∀ e, ∀ e' ∈ adj e, d e ≤ d e' + 1)
    (Λ_half Λ_r S_r : Finset (Fin M)) (hsub1 : Λ_half ⊆ Λ_r) (hsub2 : Λ_r ⊆ S_r)
    (hfar_comm : ∀ e ∉ S_r, Commute (sys.T e) O ∧
      (∀ p : Fin P, e ∈ sys.supp p → p ∉ incO ∧ ∀ e' ∈ Λ_r, e' ∉ sys.supp p))
    (hbdry_comm : ∀ e ∈ S_r \ Λ_r, Commute (sys.T e) O ∧
      (∀ p : Fin P, e ∈ sys.supp p → p ∉ incO ∧ ∀ e' ∈ Λ_half, e' ∉ sys.supp p))
    (ψ : H) (hψ : ψ ∈ Win) (hψ_norm : ‖ψ‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    let H_g : H →L[ℂ] H := ∑ e : Fin M, sys.T e + (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p
    let H_r : H →L[ℂ] H := (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e ∈ Λ_r, cappedKin sys e R
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let K_α := 2 + 12 / α + 576 / α ^ 2
    let err_int := Real.sqrt 2 * K_α *
      Real.exp (2 * α * (E + C1) - (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0))
    let err_mom := Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1))
    let err_lr := 2 * R ^ 2 * t *
      ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ))
    ∀ (hHg_sa : IsSelfAdjoint H_g) (hHr_sa : IsSelfAdjoint H_r),
      let U_g := boundedUnitaryGroup H_g hHg_sa
      let U_r := boundedUnitaryGroup H_r hHr_sa
      |(⟪U_g.U t ψ, O (U_g.U t ψ)⟫_ℂ - ⟪ψ, (U_r.U (-t) * O * U_r.U t) ψ⟫_ℂ).re| ≤
        2 * t * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr) := by
  intro H_g H_r α C1 K_α err_int err_mom err_lr hHg_sa hHr_sa U_g U_r
  let B : Fin P → H →L[ℂ] H := fun p => (((sys.g ^ 2)⁻¹ : ℝ) : ℂ) • sys.V p
  have hB_comm : ∀ p q, Commute (B p) (B q) := fun p q => ((hV_comm p q).smul_left _).smul_right _
  have hB_sa : ∀ p, IsSelfAdjoint (B p) := fun p => by
    dsimp [B]; rw [IsSelfAdjoint, star_smul, star_trivial, (sys.V_sa p).star_eq]
  have hBtot_eq : ∑ p : Fin P, B p = (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p := by
    dsimp [B]; rw [← Finset.smul_sum]
  let inc : Fin M → Finset (Fin P) := fun e => Finset.univ.filter fun p => e ∈ sys.supp p
  have hBC_far : ∀ e, ∀ p ∉ inc e, Commute (B p) (cappedKin sys e R) := fun e p hp => by
    have hnot : e ∉ sys.supp p := fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp [B, cappedKin]
    refine ((Commute.add_right ?_ ?_).smul_left _)
    · exact (hTV_far e p hnot).mul_right ((Commute.one_right _).sub_right (hQV_far e p hnot))
    · exact (hQV_far e p hnot).smul_right _
  have hCC_comm : ∀ e e', Commute (cappedKin sys e' R) (cappedKin sys e R) := fun e e' => by
    dsimp [cappedKin]
    have h1Q : Commute (1 - excessProj sys e' R) (1 - excessProj sys e R) := by
      dsimp [Commute, SemiconjBy]
      simp only [sub_mul, mul_sub, one_mul, mul_one, (hQQ_comm e' e).eq]
      abel
    have h1 : Commute (sys.T e' * (1 - excessProj sys e' R)) (sys.T e * (1 - excessProj sys e R)) :=
      ((hTT_comm e' e).mul_right ((Commute.one_right _).sub_right (hTQ_comm e' e))).mul_left
        (((Commute.one_left _).sub_left (hTQ_comm e e').symm).mul_right h1Q)
    have h2 : Commute (sys.T e' * (1 - excessProj sys e' R)) (((R ^ 2 : ℝ) : ℂ) • excessProj sys e R) :=
      ((hTQ_comm e' e).mul_left ((Commute.one_left _).sub_left (hQQ_comm e' e))).smul_right _
    have h3 : Commute (((R ^ 2 : ℝ) : ℂ) • excessProj sys e' R) (sys.T e * (1 - excessProj sys e R)) :=
      ((hTQ_comm e e').symm.mul_right ((Commute.one_right _).sub_right (hQQ_comm e' e))).smul_left _
    have h4 : Commute (((R ^ 2 : ℝ) : ℂ) • excessProj sys e' R) (((R ^ 2 : ℝ) : ℂ) • excessProj sys e R) :=
      ((hQQ_comm e' e).smul_left _).smul_right _
    exact (h1.add_right h2).add_left (h3.add_right h4)
  have hdisj : ∀ e e', e' ∉ adj e → Disjoint (inc e) (inc e') ∧ Commute (cappedKin sys e' R) (cappedKin sys e R) := by
    intro e e' hne
    refine ⟨?_, hCC_comm e e'⟩
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact hadj_plaq e e' hne p ⟨(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2⟩
  have hOX : ∀ e ∉ X, Disjoint incO (inc e) ∧ Commute O (cappedKin sys e R) := fun e he => by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hOX_plaq e he p hp1 (Finset.mem_filter.mp hp2).2
    · dsimp [cappedKin]
      exact ((hOX_T e he).mul_right ((Commute.one_right _).sub_right (hOX_Q e he))).add_right
        ((hOX_Q e he).smul_right _)
  let H_half : H →L[ℂ] H := (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e ∈ Λ_half, cappedKin sys e R
  let τ_half : ℝ → H →L[ℂ] H := fun u =>
    NormedSpace.exp ((Complex.I * (u : ℂ)) • H_half) * O *
      NormedSpace.exp ((-Complex.I * (u : ℂ)) • H_half)
  have hcomm_heis : ∀ (e : Fin M) (Λ : Finset (Fin M)),
      Commute (sys.T e) O →
      (∀ p : Fin P, e ∈ sys.supp p → p ∉ incO ∧ ∀ e' ∈ Λ, e' ∉ sys.supp p) →
      ∀ s : ℝ, Commute (sys.T e)
        (NormedSpace.exp ((Complex.I * (s : ℂ)) • ((sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e' ∈ Λ, cappedKin sys e' R)) *
          O * NormedSpace.exp ((-Complex.I * (s : ℂ)) • ((sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e' ∈ Λ, cappedKin sys e' R))) := by
    intro e Λ hTO hsupp s
    let Pfar : Finset (Fin P) := Finset.univ.filter fun p => e ∈ sys.supp p
    let Bext : H →L[ℂ] H := ∑ p ∈ Pfar, B p
    let Akeep : H →L[ℂ] H := ∑ p ∈ Pfarᶜ, B p + ∑ e' ∈ Λ, cappedKin sys e' R
    have hsplit_H : (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p + ∑ e' ∈ Λ, cappedKin sys e' R = Akeep + Bext := by
      rw [← hBtot_eq, ← Finset.sum_add_sum_compl Pfar B]
      dsimp [Akeep, Bext]; abel
    have hAB : Commute Akeep Bext := by
      dsimp [Akeep, Bext]
      refine Commute.add_left ?_ ?_
      · exact Commute.sum_left _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ => hB_comm p q
      · refine Commute.sum_left _ _ _ fun e' he' => Commute.sum_right _ _ _ fun p hp => ?_
        have hnot : e' ∉ sys.supp p := (hsupp p (Finset.mem_filter.mp hp).2).2 e' he'
        exact (hBC_far e' p (fun hm => hnot (Finset.mem_filter.mp hm).2)).symm
    have hBO : Commute Bext O :=
      Commute.sum_left _ _ _ fun p hp =>
        (hBO_far p (hsupp p (Finset.mem_filter.mp hp).2).1).smul_left _
    rw [hsplit_H, heisenberg_support_cancel hAB hBO s]
    have hTAkeep : Commute (sys.T e) Akeep := by
      dsimp [Akeep]
      refine Commute.add_right ?_ ?_
      · refine Commute.sum_right _ _ _ fun p hp => ?_
        have hnot : e ∉ sys.supp p := fun h => (Finset.mem_compl.mp hp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact ((hTV_far e p hnot).smul_left _).symm
      · refine Commute.sum_right _ _ _ fun e' _ => ?_
        dsimp [cappedKin]
        exact ((hTT_comm e e').mul_right ((Commute.one_right _).sub_right (hTQ_comm e e'))).add_right
          ((hTQ_comm e e').smul_right _)
    exact ((comm_exp_of_comm hTAkeep.symm _).symm.mul_right hTO).mul_right
      (comm_exp_of_comm hTAkeep.symm _).symm
  have hWin_Ug : ∀ s : ℝ, ∀ φ ∈ Win, U_g.U s φ ∈ Win := by
    intro s φ hφ
    have hA_eq : H_g = sys.A + (sys.E0 : ℂ) • (1 : H →L[ℂ] H) := by
      ext v
      have hv := sys.A_def v
      dsimp [H_g]
      change (∑ e : Fin M, sys.T e) v + (sys.g ^ 2)⁻¹ • (∑ p : Fin P, sys.V p) v =
        sys.A v + sys.E0 • v
      rw [clm_sum_apply, clm_sum_apply, hv]
      abel
    have hU_eq : U_g.U s =
        Complex.exp ((-Complex.I * (s : ℂ)) * (sys.E0 : ℂ)) •
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • sys.A) := by
      dsimp [U_g, boundedUnitaryGroup]
      rw [hA_eq, smul_add]
      have hcomm : Commute ((-Complex.I * (s : ℂ)) • sys.A)
          ((-Complex.I * (s : ℂ)) • ((sys.E0 : ℂ) • (1 : H →L[ℂ] H))) :=
        (((Commute.one_right sys.A).smul_right _).smul_left _).smul_right _
      rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)]
      have hexp1 : NormedSpace.exp ((-Complex.I * (s : ℂ)) • ((sys.E0 : ℂ) • (1 : H →L[ℂ] H))) =
          Complex.exp ((-Complex.I * (s : ℂ)) * (sys.E0 : ℂ)) • (1 : H →L[ℂ] H) := by
        rw [smul_smul]
        set c : ℂ := (-Complex.I * (s : ℂ)) * (sys.E0 : ℂ)
        have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • (1 : H →L[ℂ] H))
        have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • (1 : H →L[ℂ] H)) ^ n)
            (Complex.exp c • (1 : H →L[ℂ] H)) := by
          have hc := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const (1 : H →L[ℂ] H)
          rw [← Complex.exp_eq_exp_ℂ] at hc
          refine hc.congr_fun fun n => ?_
          rw [smul_pow, one_pow, smul_smul, smul_eq_mul]
        exact h1.unique h2
      rw [hexp1, mul_smul_comm, mul_one]
    rw [hU_eq, clm_smul_apply]
    apply Win.smul_mem
    have hpow : ∀ n : ℕ, (((-Complex.I * (s : ℂ)) • sys.A) ^ n) φ ∈ Win := fun n => by
      induction n with
      | zero => simpa using hφ
      | succ n ih =>
        rw [pow_succ', clm_mul_apply, clm_smul_apply]
        exact Win.smul_mem _ (hWin_inv _ ih)
    have hser : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (((-Complex.I * (s : ℂ)) • sys.A) ^ n) φ)
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • sys.A) φ) := by
      have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-Complex.I * (s : ℂ)) • sys.A)
      simpa [ContinuousLinearMap.apply_apply, clm_smul_apply] using
        (ContinuousLinearMap.apply ℂ H φ).hasSum h1
    have hclosed : IsClosed (Win : Set H) := Submodule.isClosed_of_finiteDimensional Win
    exact hclosed.mem_of_tendsto hser.tendsto_sum_nat
      (Eventually.of_forall fun n => Win.sum_mem fun k _ => Win.smul_mem _ (hpow k))
  have hdiff : H_g - H_r = ∑ e ∈ Λ_r, (sys.T e - cappedKin sys e R) + ∑ e ∈ Λ_rᶜ, sys.T e := by
    dsimp [H_g, H_r]
    rw [← Finset.sum_add_sum_compl Λ_r sys.T, Finset.sum_sub_distrib]
    abel
  have hfar : ∀ e ∉ S_r, ∀ s : ℝ, Commute (sys.T e) (U_r.U (-s) * O * U_r.U s) := fun e he s => by
    have hpos : U_r.U (-s) = NormedSpace.exp ((Complex.I * (s : ℂ)) • H_r) := by
      dsimp [U_r, boundedUnitaryGroup]; congr 1; simp
    rw [hpos]
    exact hcomm_heis e Λ_r (hfar_comm e he).1 (hfar_comm e he).2 s
  have hbdry : ∀ e ∈ S_r \ Λ_r, ∀ s : ℝ, Commute (sys.T e) (τ_half s) := fun e he s =>
    hcomm_heis e Λ_half (hbdry_comm e he).1 (hbdry_comm e he).2 s
  have herr_int : ∀ e ∈ Λ_r, ∀ s ∈ Icc 0 t, ‖(sys.T e - cappedKin sys e R) (U_g.U s ψ)‖ ≤ err_int := by
    intro e _ s _
    rw [T_sub_cappedKin sys e R, clm_mul_apply]
    have h := (sys.single_link_moment_and_excess_tail Win E hE hWin_inv hWin_norm e R hR
      (U_g.U s ψ) (hWin_Ug s ψ hψ)).2.1
    rw [U_g.unitary_norm s ψ, hψ_norm, mul_one] at h
    dsimp [excessProj, err_int, α, C1, K_α]
    rw [← Complex.ofReal_pow] at h
    rw [clm_real_smul_eq_complex]
    exact h
  have herr_mom : ∀ e ∈ S_r \ Λ_r, ∀ s ∈ Icc 0 t, ‖sys.T e (U_g.U s ψ)‖ ≤ err_mom := by
    intro e _ s _
    have h := (sys.single_link_moment_and_excess_tail Win E hE hWin_inv hWin_norm e R hR
      (U_g.U s ψ) (hWin_Ug s ψ hψ)).1
    rw [U_g.unitary_norm s ψ, hψ_norm, mul_one] at h
    exact h
  have herr_lr : ∀ s ∈ Icc 0 t, ‖U_r.U (-s) * O * U_r.U s - τ_half s‖ ≤ err_lr := by
    intro s hs
    have hpos : U_r.U (-s) = NormedSpace.exp ((Complex.I * (s : ℂ)) • H_r) := by
      dsimp [U_r, boundedUnitaryGroup]; congr 1; simp
    rw [hpos]
    have hlr := interaction_picture_restriction_bound B hB_comm hB_sa
      (fun e => cappedKin sys e R) (fun e => cappedKin_sa sys e R) R
      (fun e => cappedKin_norm_le sys e) inc hBC_far adj Δ hdeg hdisj
      O incO X d (fun p hp => (hBO_far p hp).smul_left _) hOX hX hstep Λ_r Λ_half hsub1 s hs.1
    rw [hBtot_eq] at hlr
    refine hlr.trans ?_
    have h1 : 2 * ‖O‖ * R ^ 2 * s ≤ 2 * R ^ 2 * t := by
      have ha : 2 * ‖O‖ * R ^ 2 ≤ 2 * R ^ 2 := by nlinarith [sq_nonneg R]
      exact mul_le_mul ha hs.2 hs.1 (by positivity)
    have h2 : ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * s - (d e : ℝ)) ≤
        ∑ e ∈ Λ_r \ Λ_half, Real.exp (2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) * t - (d e : ℝ)) := by
      apply Finset.sum_le_sum; intro e _
      apply Real.exp_le_exp.mpr
      have hcoeff : 0 ≤ 2 * Real.exp 1 * R ^ 2 * (Δ : ℝ) := by positivity
      nlinarith [hs.2]
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
  exact weak_duhamel_local_comparison H_g H_r O sys.T (fun e => cappedKin sys e R) U_g U_r
    hHg_sa hHr_sa hO_sa sys.T_sa (fun e => cappedKin_sa sys e R) Λ_r S_r hsub2 hdiff τ_half
    hO_norm hfar hbdry ψ hψ_norm t ht err_int err_mom err_lr herr_int herr_mom herr_lr

end InteractionPictureLocalPrediction

section BandwidthBufferAndPurification

variable {H H1 H2 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

theorem dyson_bandwidth_buffer_agreement
    (Band : ℕ → Submodule ℂ H)
    (hBand_mono : ∀ {a b}, a ≤ b → Band a ≤ Band b)
    (hBand_closed : ∀ k, IsClosed (Band k : Set H))
    (C B P_L1 : H →L[ℂ] H)
    (hC_sa : IsSelfAdjoint C)
    (hC_band : ∀ k, ∀ f ∈ Band k, C f ∈ Band k)
    (Jstep b0 L1 m : ℕ) (hbuf : b0 + m * Jstep ≤ L1)
    (hB_band : ∀ k, ∀ f ∈ Band k, B f ∈ Band (k + Jstep))
    (hP_band : ∀ f ∈ Band L1, P_L1 f = f)
    (hP_norm : ‖P_L1‖ ≤ 1)
    (t s : ℝ) (hm : 2 * Real.exp 1 * (‖B‖ * |t - s|) ≤ (m : ℝ))
    (f : H) (hf : f ∈ Band b0) :
    let H_I : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • C) * B *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • C)
    let H_I_hw : ℝ → H →L[ℂ] H := fun r =>
      NormedSpace.exp ((Complex.I * (r : ℂ)) • C) * (P_L1 * B * P_L1) *
        NormedSpace.exp ((-Complex.I * (r : ℂ)) • C)
    (∀ k < m, dysonTerm H_I k t s f = dysonTerm H_I_hw k t s f) ∧
    ‖dysonProp H_I t s f - dysonProp H_I_hw t s f‖ ≤ 4 * (1 / 2 : ℝ) ^ m * ‖f‖ := by
  intro H_I H_I_hw
  let UC := boundedUnitaryGroup C hC_sa
  have hexp_band : ∀ (c : ℂ) (k : ℕ) (v : H), v ∈ Band k → NormedSpace.exp (c • C) v ∈ Band k := by
    intro c k v hv
    have hpow : ∀ n : ℕ, ((c • C) ^ n) v ∈ Band k := fun n => by
      induction n with
      | zero => simpa using hv
      | succ n ih =>
        rw [pow_succ', clm_mul_apply, clm_smul_apply]
        exact (Band k).smul_mem c (hC_band k _ ih)
    have hser : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((c • C) ^ n) v)
        (NormedSpace.exp (c • C) v) := by
      simpa [ContinuousLinearMap.apply_apply, clm_smul_apply] using
        (ContinuousLinearMap.apply ℂ H v).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • C))
    exact (hBand_closed k).mem_of_tendsto hser.tendsto_sum_nat
      (Eventually.of_forall fun n => (Band k).sum_mem fun j _ => (Band k).smul_mem _ (hpow j))
  have hUC_cont : Continuous UC.U :=
    continuous_iff_continuousAt.mpr fun r => (UC.hasDeriv_op r).continuousAt
  have hpos_cont : Continuous (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • C)) := by
    have heq : (fun r : ℝ => NormedSpace.exp ((Complex.I * (r : ℂ)) • C)) = fun r => UC.U (-r) := by
      funext r; dsimp [UC, boundedUnitaryGroup]; congr 1; simp
    rw [heq]; exact hUC_cont.comp continuous_neg
  have hHI_cont : Continuous H_I := (hpos_cont.mul continuous_const).mul hUC_cont
  have hHIhw_cont : Continuous H_I_hw := (hpos_cont.mul continuous_const).mul hUC_cont
  have hHI_bdd : ∀ r, ‖H_I r‖ ≤ ‖B‖ := fun r => by
    have hrew : H_I r = UC.U (-r) * B * UC.U r := by
      dsimp [H_I, UC, boundedUnitaryGroup]; congr 2; congr 1; simp
    rw [hrew]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
    intro v
    rw [clm_mul_apply, clm_mul_apply, UC.unitary_norm]
    exact (ContinuousLinearMap.le_opNorm B _).trans_eq (by rw [UC.unitary_norm])
  have hPBP_norm : ‖P_L1 * B * P_L1‖ ≤ ‖B‖ := by
    calc
      ‖P_L1 * B * P_L1‖ ≤ ‖P_L1 * B‖ * ‖P_L1‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖P_L1‖ * ‖B‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hP_norm (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖B‖) * 1 := by gcongr
      _ = ‖B‖ := by ring
  have hHIhw_bdd : ∀ r, ‖H_I_hw r‖ ≤ ‖B‖ := fun r => by
    have hrew : H_I_hw r = UC.U (-r) * (P_L1 * B * P_L1) * UC.U r := by
      dsimp [H_I_hw, UC, boundedUnitaryGroup]; congr 2; congr 1; simp
    rw [hrew]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
    intro v
    rw [clm_mul_apply, clm_mul_apply, UC.unitary_norm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hPBP_norm (norm_nonneg _)).trans_eq (by rw [UC.unitary_norm]))
  have hint_mem : ∀ (k : ℕ) (φ : ℝ → H) (a b : ℝ),
      Continuous φ → (∀ r, φ r ∈ Band k) → (∫ r in a..b, φ r) ∈ Band k := by
    intro k φ a b hφc hφm
    have : CompleteSpace (Band k) := (hBand_closed k).completeSpace_coe
    have hint_closed : ∀ (μ : Measure ℝ), Integrable φ μ → (∫ r, φ r ∂μ) ∈ Band k := by
      intro μ hi
      let v : H := ∫ r, φ r ∂μ
      let p : H := (Band k).starProjection v
      let w : H := v - p
      have hw_orth : w ∈ (Band k)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
      have hw_zero : ∀ u ∈ Band k, ⟪w, u⟫_ℂ = 0 := fun u hu => by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal (Band k) w).mp hw_orth u hu, map_zero]
      have hL : ⟪w, v⟫_ℂ = ∫ r, ⟪w, φ r⟫_ℂ ∂μ := by
        exact ((innerSL ℂ w).integral_comp_comm hi).symm
      have hwv : ⟪w, v⟫_ℂ = 0 := by
        rw [hL]
        have hfun : (fun r => ⟪w, φ r⟫_ℂ) = fun _ => (0 : ℂ) := funext fun r => hw_zero (φ r) (hφm r)
        rw [hfun, integral_zero]
      have hwp : ⟪w, p⟫_ℂ = 0 := hw_zero p ((Band k).starProjection_apply_mem v)
      have hww : ⟪w, w⟫_ℂ = 0 := by
        dsimp [w]; rw [inner_sub_right, hwv, hwp, sub_zero]
      have hw0 : w = 0 := inner_self_eq_zero.mp hww
      have hvp : v = p := sub_eq_zero.mp hw0
      rw [show (∫ r, φ r ∂μ) = v from rfl, hvp]
      exact (Band k).starProjection_apply_mem v
    rcases le_total a b with hab | hba
    · rw [intervalIntegral.integral_of_le hab]
      exact hint_closed (volume.restrict (Ioc a b)) (hφc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    · rw [intervalIntegral.integral_of_ge hba]
      exact (Band k).neg_mem
        (hint_closed (volume.restrict (Ioc b a)) (hφc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
  have hagree : ∀ (k : ℕ), k ≤ m → ∀ u : ℝ,
      dysonTerm H_I k u s f ∈ Band (b0 + k * Jstep) ∧
      (k < m → dysonTerm H_I k u s f = dysonTerm H_I_hw k u s f) := by
    intro k
    induction k with
    | zero =>
      intro _ u
      refine ⟨by simpa [dysonTerm] using hf, fun _ => rfl⟩
    | succ k ih =>
      intro hkm u
      have hk_lt : k < m := Nat.lt_of_succ_le hkm
      have hstep_mem : ∀ r, (-Complex.I) • (H_I r (dysonTerm H_I k r s f)) ∈ Band (b0 + (k + 1) * Jstep) := by
        intro r
        have h1 := (ih hk_lt.le r).1
        have h2 := hexp_band (-Complex.I * (r : ℂ)) (b0 + k * Jstep) _ h1
        have h3 := hB_band (b0 + k * Jstep) _ h2
        have h4 := hexp_band (Complex.I * (r : ℂ)) (b0 + k * Jstep + Jstep) _ h3
        have hidx : b0 + k * Jstep + Jstep = b0 + (k + 1) * Jstep := by ring
        rw [hidx] at h4
        exact (Band _).smul_mem (-Complex.I) h4
      have hcont_I : Continuous (fun r => (-Complex.I) • (H_I r * dysonTerm H_I k r s)) :=
        (hHI_cont.mul (dysonTerm_continuous H_I hHI_cont s k)).const_smul (-Complex.I)
      have hcont_hw : Continuous (fun r => (-Complex.I) • (H_I_hw r * dysonTerm H_I_hw k r s)) :=
        (hHIhw_cont.mul (dysonTerm_continuous H_I_hw hHIhw_cont s k)).const_smul (-Complex.I)
      have happ_I : dysonTerm H_I (k + 1) u s f =
          ∫ r in s..u, (-Complex.I) • (H_I r (dysonTerm H_I k r s f)) := by
        rw [dysonTerm_succ]
        have h := (ContinuousLinearMap.apply ℂ H f).intervalIntegral_comp_comm
          (hcont_I.intervalIntegrable (μ := volume) s u)
        simpa [clm_smul_apply, clm_mul_apply] using h.symm
      have hmem_succ : dysonTerm H_I (k + 1) u s f ∈ Band (b0 + (k + 1) * Jstep) := by
        rw [happ_I]
        exact hint_mem (b0 + (k + 1) * Jstep) _ s u
          ((ContinuousLinearMap.apply ℂ H f).continuous.comp hcont_I) hstep_mem
      refine ⟨hmem_succ, fun hlt => ?_⟩
      have happ_hw : dysonTerm H_I_hw (k + 1) u s f =
          ∫ r in s..u, (-Complex.I) • (H_I_hw r (dysonTerm H_I_hw k r s f)) := by
        rw [dysonTerm_succ]
        have h := (ContinuousLinearMap.apply ℂ H f).intervalIntegral_comp_comm
          (hcont_hw.intervalIntegrable (μ := volume) s u)
        simpa [clm_smul_apply, clm_mul_apply] using h.symm
      rw [happ_I, happ_hw]
      congr 1; funext r
      rw [← (ih hk_lt.le r).2 hk_lt]
      congr 1
      dsimp [H_I, H_I_hw]
      simp only [clm_mul_apply]
      have h1 := (ih hk_lt.le r).1
      have h2 := hexp_band (-Complex.I * (r : ℂ)) (b0 + k * Jstep) _ h1
      have hle1 : b0 + k * Jstep ≤ L1 := by
        have : k * Jstep ≤ m * Jstep := Nat.mul_le_mul_right Jstep hk_lt.le
        omega
      have hle2 : b0 + k * Jstep + Jstep ≤ L1 := by
        have : (k + 1) * Jstep ≤ m * Jstep := Nat.mul_le_mul_right Jstep hkm
        nlinarith
      have hP1 : P_L1 (NormedSpace.exp ((-Complex.I * (r : ℂ)) • C) (dysonTerm H_I k r s f)) =
          NormedSpace.exp ((-Complex.I * (r : ℂ)) • C) (dysonTerm H_I k r s f) :=
        hP_band _ (hBand_mono hle1 h2)
      rw [hP1]
      have h3 := hB_band (b0 + k * Jstep) _ h2
      have hP2 : P_L1 (B (NormedSpace.exp ((-Complex.I * (r : ℂ)) • C) (dysonTerm H_I k r s f))) =
          B (NormedSpace.exp ((-Complex.I * (r : ℂ)) • C) (dysonTerm H_I k r s f)) :=
        hP_band _ (hBand_mono hle2 h3)
      rw [hP2]
  refine ⟨fun k hk => (hagree k hk.le t).2 hk, ?_⟩
  let S1 : H →L[ℂ] H := ∑ k ∈ Finset.range m, dysonTerm H_I k t s
  let S2 : H →L[ℂ] H := ∑ k ∈ Finset.range m, dysonTerm H_I_hw k t s
  have hS_eq : S1 f = S2 f := by
    dsimp [S1, S2]
    rw [clm_sum_apply, clm_sum_apply]
    exact Finset.sum_congr rfl fun k hk => (hagree k (Finset.mem_range.mp hk).le t).2 (Finset.mem_range.mp hk)
  have hsplit : dysonProp H_I t s f - dysonProp H_I_hw t s f =
      (dysonProp H_I t s - S1) f - (dysonProp H_I_hw t s - S2) f := by
    simp [hS_eq]
  rw [hsplit]
  have he1 := dysonProp_trunc_error H_I hHI_cont (norm_nonneg B) hHI_bdd t s m hm
  have he2 := dysonProp_trunc_error H_I_hw hHIhw_cont (norm_nonneg B) hHIhw_bdd t s m hm
  have h1 : ‖(dysonProp H_I t s - S1) f‖ ≤ 2 * (1 / 2 : ℝ) ^ m * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he1 (norm_nonneg f))
  have h2 : ‖(dysonProp H_I_hw t s - S2) f‖ ≤ 2 * (1 / 2 : ℝ) ^ m * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right he2 (norm_nonneg f))
  exact (norm_sub_le _ _).trans (by linarith)

def tensorRefOp (K_ref : ℕ) (A : H1 →L[ℂ] H2) :
    PiLp 2 (fun _ : Fin K_ref => H1) →L[ℂ] PiLp 2 (fun _ : Fin K_ref => H2) :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => WithLp.toLp 2 fun a => A (Ψ.ofLp a)
      map_add' := fun u v => by
        apply (WithLp.equiv 2 (Fin K_ref → H2)).injective; funext a; exact map_add A _ _
      map_smul' := fun c u => by
        apply (WithLp.equiv 2 (Fin K_ref → H2)).injective; funext a; exact map_smul A _ _ }
    ‖A‖
    (fun Ψ => by
      change ‖WithLp.toLp 2 (fun a : Fin K_ref => A (Ψ.ofLp a))‖ ≤ ‖A‖ * ‖Ψ‖
      have hsq : ‖WithLp.toLp 2 (fun a : Fin K_ref => A (Ψ.ofLp a))‖ ^ 2 ≤ (‖A‖ * ‖Ψ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum; intro a _
        exact (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm A (Ψ.ofLp a)) 2).trans_eq
          (mul_pow _ _ _)
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun a : Fin K_ref => A (Ψ.ofLp a))),
        mul_nonneg (norm_nonneg A) (norm_nonneg Ψ)])

theorem purification_channel_error (K_ref : ℕ) (A B : H1 →L[ℂ] H2)
    (Ψ : PiLp 2 (fun _ : Fin K_ref => H1)) :
    ‖tensorRefOp K_ref A Ψ - tensorRefOp K_ref B Ψ‖ ≤ ‖A - B‖ * ‖Ψ‖ := by
  have hsub : tensorRefOp K_ref A Ψ - tensorRefOp K_ref B Ψ = tensorRefOp K_ref (A - B) Ψ := by
    apply (WithLp.equiv 2 (Fin K_ref → H2)).injective; funext a; rfl
  rw [hsub]
  have hsq : ‖tensorRefOp K_ref (A - B) Ψ‖ ^ 2 ≤ (‖A - B‖ * ‖Ψ‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    change ‖(A - B) (Ψ.ofLp a)‖ ^ 2 ≤ _
    exact (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm (A - B) (Ψ.ofLp a)) 2).trans_eq
      (mul_pow _ _ _)
  nlinarith [norm_nonneg (tensorRefOp K_ref (A - B) Ψ), mul_nonneg (norm_nonneg (A - B)) (norm_nonneg Ψ)]

theorem purification_projection_loss (K_ref : ℕ) (P : H →L[ℂ] H)
    (Ψ : PiLp 2 (fun _ : Fin K_ref => H)) (δ : ℝ)
    (hloss : ∀ a : Fin K_ref, ‖Ψ.ofLp a - P (Ψ.ofLp a)‖ ^ 2 ≤ δ * ‖Ψ.ofLp a‖ ^ 2) :
    ‖Ψ - tensorRefOp K_ref P Ψ‖ ^ 2 ≤ δ * ‖Ψ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    change ‖Ψ.ofLp a - P (Ψ.ofLp a)‖ ^ 2 ≤ δ * ‖Ψ.ofLp a‖ ^ 2
    exact hloss a

def dysonTrunc (G : ℝ → H →L[ℂ] H) (m : ℕ) (t s : ℝ) : H →L[ℂ] H :=
  ∑ n ∈ Finset.range m, dysonTerm G n t s

def dysonSegmentProd (G : ℝ → H →L[ℂ] H) (m : ℕ) (T : ℝ) (S : ℕ) : ℕ → H →L[ℂ] H
  | 0 => 1
  | k + 1 => dysonTrunc G m (((k + 1 : ℕ) : ℝ) * (T / (S : ℝ))) ((k : ℝ) * (T / (S : ℝ))) *
      dysonSegmentProd G m T S k

theorem low_wiebe_dyson_segment_error (G : ℝ → H →L[ℂ] H) (hG : Continuous G)
    (hG_sa : ∀ r, IsSelfAdjoint (G r)) {M : ℝ} (hM : 0 ≤ M) (hG_bdd : ∀ r, ‖G r‖ ≤ M)
    (T : ℝ) (hT : 0 ≤ T) (S m : ℕ) (hS : 1 ≤ S)
    (hm : 2 * Real.exp 1 * (M * (T / (S : ℝ))) ≤ (m : ℝ)) :
    ‖dysonProp G T 0 - dysonSegmentProd G m T S S‖ ≤
      (S : ℝ) * (2 * (1 / 2 : ℝ) ^ m) * (1 + 2 * (1 / 2 : ℝ) ^ m) ^ S := by
  let Δt : ℝ := T / (S : ℝ)
  have hΔt : 0 ≤ Δt := by dsimp [Δt]; positivity
  let η : ℝ := 2 * (1 / 2 : ℝ) ^ m
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hseg_err (k : ℕ) :
      ‖dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt) -
        dysonTrunc G m (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt)‖ ≤ η := by
    have hdiff : |((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt| = Δt := by
      have heq : ((k + 1 : ℕ) : ℝ) * Δt - (k : ℝ) * Δt = Δt := by push_cast; ring
      rw [heq, abs_of_nonneg hΔt]
    exact dysonProp_trunc_error G hG hM hG_bdd _ _ m (by rwa [hdiff])
  have htrunc_norm (k : ℕ) :
      ‖dysonTrunc G m (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt)‖ ≤ 1 + η := by
    have hU := dysonProp_norm_le G hG hG_sa hM hG_bdd (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt)
    have h1 := norm_sub_le (dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt))
      (dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt) -
        dysonTrunc G m (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt))
    rw [sub_sub_cancel] at h1
    linarith [hseg_err k]
  have hind : ∀ k : ℕ,
      ‖dysonProp G ((k : ℝ) * Δt) 0 - dysonSegmentProd G m T S k‖ ≤
        (k : ℝ) * η * (1 + η) ^ k := by
    intro k
    induction k with
    | zero => simp [dysonSegmentProd, dysonProp_self]
    | succ k ih =>
      let U_step := dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt)
      let D_step := dysonTrunc G m (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt)
      let U_prev := dysonProp G ((k : ℝ) * Δt) 0
      let P_prev := dysonSegmentProd G m T S k
      have hcomp : dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) 0 = U_step * U_prev :=
        (dysonProp_comp G hG hG_sa hM hG_bdd _ _ 0).symm
      have hsplit : U_step * U_prev - D_step * P_prev =
          (U_step - D_step) * U_prev + D_step * (U_prev - P_prev) := by
        rw [sub_mul, mul_sub]; abel
      change ‖dysonProp G (((k + 1 : ℕ) : ℝ) * Δt) 0 - D_step * P_prev‖ ≤ _
      rw [hcomp, hsplit]
      have h1 : ‖(U_step - D_step) * U_prev‖ ≤ η := by
        calc
          _ ≤ ‖U_step - D_step‖ * ‖U_prev‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ η * 1 := mul_le_mul (hseg_err k) (dysonProp_norm_le G hG hG_sa hM hG_bdd _ _)
            (norm_nonneg _) hη
          _ = η := mul_one _
      have h2 : ‖D_step * (U_prev - P_prev)‖ ≤ (1 + η) * ((k : ℝ) * η * (1 + η) ^ k) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (htrunc_norm k) ih (norm_nonneg _) (by linarith))
      have hpow_ge : 1 ≤ (1 + η) ^ (k + 1) := one_le_pow₀ (by linarith)
      have hpow_eq : (1 + η) * ((k : ℝ) * η * (1 + η) ^ k) = (k : ℝ) * η * (1 + η) ^ (k + 1) := by
        rw [pow_succ']; ring
      have hfinal : η + (k : ℝ) * η * (1 + η) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * η * (1 + η) ^ (k + 1) := by
        push_cast; nlinarith
      exact (norm_add_le _ _).trans (by linarith)
  have hS_ne : (S : ℝ) ≠ 0 := by positivity
  have hT_eq : (S : ℝ) * Δt = T := by dsimp [Δt]; field_simp [hS_ne]
  simpa [hT_eq, η] using hind S


end BandwidthBufferAndPurification

end Digitization.OperatorLiebRobinson
