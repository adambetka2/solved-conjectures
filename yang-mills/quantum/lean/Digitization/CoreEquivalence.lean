module

public import Digitization.MultiLinkForm
public import Digitization.GaugeGround
public import Digitization.HardWall
public import Digitization.ChargedMatter
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open Digitization.MultiLinkForm
open Digitization.GaugeGround
open Digitization.HardWall
open Digitization.ChargedMatter

namespace Digitization.CoreEquivalence

section Mollification

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cs_integral_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * (∫ x, b x ^ 2 ∂μ) := by
  set A := ∫ x, a x ^ 2 ∂μ
  set B := ∫ x, a x * b x ∂μ
  set C := ∫ x, b x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t => by
    have h0 : 0 ≤ ∫ x, (t * a x + b x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * a x + b x) ^ 2) =
        fun x => (t ^ 2 * a x ^ 2 + 2 * t * (a x * b x)) + b x ^ 2 := by
      funext x; ring
    have h1 : Integrable (fun x => t ^ 2 * a x ^ 2) μ := (cint (ha.pow 2)).const_mul _
    have h2 : Integrable (fun x => 2 * t * (a x * b x)) μ := (cint (ha.mul hb)).const_mul _
    have h12 : Integrable (fun x => t ^ 2 * a x ^ 2 + 2 * t * (a x * b x)) μ := h1.add h2
    have h3 : Integrable (fun x => b x ^ 2) μ := cint (hb.pow 2)
    rw [hexp, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at hq
      have hc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hc] at hq
    have : B ^ 2 / A ≤ C := by linarith
    rwa [div_le_iff₀ hApos, mul_comm] at this

theorem continuous_lieFlow_path (X : sunLieAlgebra N) : Continuous (lieFlow X) :=
  Continuous.subtype_mk
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)) _

theorem lieFlow_add_eq (X : sunLieAlgebra N) (s t : ℝ) :
    lieFlow X (s + t) = lieFlow X s * lieFlow X t := by
  apply Subtype.ext
  change NormedSpace.exp ((s + t) • X.val) =
    NormedSpace.exp (s • X.val) * NormedSpace.exp (t • X.val)
  rw [add_smul]
  have hcomm : Commute (s • X.val) (t • X.val) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm]
  exact NormedSpace.exp_add_of_commute hcomm

theorem lieFlow_inv_eq (X : sunLieAlgebra N) (t : ℝ) :
    (lieFlow X t)⁻¹ = lieFlow (-X) t := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change NormedSpace.exp (t • (-X).val) * NormedSpace.exp (t • X.val) = 1
  have hcomm : Commute (t • (-X).val) (t • X.val) := by
    rw [Commute, SemiconjBy]
    simp
  rw [← NormedSpace.exp_add_of_commute hcomm]
  have hz : t • (-X).val + t • X.val = 0 := by
    change t • (-X.val) + t • X.val = 0
    rw [smul_neg, neg_add_cancel]
  rw [hz, NormedSpace.exp_zero]

theorem capPacket_mul_comm (R : ℝ) (a b : SUN N) :
    capPacket R (a * b) = capPacket R (b * a) := by
  unfold capPacket deficit
  rw [normTrace_mul_comm]

theorem capPacket_hasDeriv_at (R : ℝ) (hR : 0 < R) (X : sunLieAlgebra N) (u : SUN N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => capPacket R (lieFlow X s * u))
      (capPacketGrad R X (lieFlow X t * u)) t := by
  have h0 : HasDerivAt (fun s : ℝ => capPacket R (lieFlow X s * (lieFlow X t * u)))
      (capPacketGrad R X (lieFlow X t * u)) (t - t) := by
    simpa only [sub_self] using capPacket_hasDeriv R X (lieFlow X t * u) hR
  have hst : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hshift : HasDerivAt ((fun s : ℝ => capPacket R (lieFlow X s * (lieFlow X t * u))) ∘
      (fun s : ℝ => s - t)) (capPacketGrad R X (lieFlow X t * u) * 1) t :=
    HasDerivAt.comp t h0 hst
  simp only [Function.comp_def, mul_one] at hshift
  refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hflow : lieFlow X (s - t) * (lieFlow X t * u) = lieFlow X s * u := by
    rw [← mul_assoc, ← lieFlow_add_eq, sub_add_cancel]
  rw [hflow]

theorem capPacketGrad_add (R : ℝ) (X Y : sunLieAlgebra N) (u : SUN N) :
    capPacketGrad R (X + Y) u = capPacketGrad R X u + capPacketGrad R Y u := by
  unfold capPacketGrad
  have htr : ((X + Y).val * u.val).trace.re = (X.val * u.val).trace.re + (Y.val * u.val).trace.re := by
    change ((X.val + Y.val) * u.val).trace.re = _
    rw [add_mul, Matrix.trace_add, Complex.add_re]
  rw [htr]; ring

theorem capPacketGrad_smul (R : ℝ) (r : ℝ) (X : sunLieAlgebra N) (u : SUN N) :
    capPacketGrad R (r • X) u = r * capPacketGrad R X u := by
  unfold capPacketGrad
  have htr : ((r • X).val * u.val).trace.re = r * (X.val * u.val).trace.re := by
    change ((r • X.val) * u.val).trace.re = _
    rw [Matrix.smul_mul, Matrix.trace_smul]
    simp
  rw [htr]; ring

theorem capPacketGrad_neg (R : ℝ) (X : sunLieAlgebra N) (u : SUN N) :
    capPacketGrad R (-X) u = -capPacketGrad R X u := by
  have h := capPacketGrad_smul R (-1 : ℝ) X u
  rw [neg_one_smul ℝ X] at h
  linarith

theorem capPacketGrad_sum {ι : Type*} (s : Finset ι) (R : ℝ) (f : ι → sunLieAlgebra N) (u : SUN N) :
    capPacketGrad R (∑ i ∈ s, f i) u = ∑ i ∈ s, capPacketGrad R (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [capPacketGrad]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, capPacketGrad_add, ih]

def molKernel {M : ℕ} (R : ℝ) (y : Cfg N M) : ℝ :=
  ∏ e : Fin M, (capPacket R (y e) ^ 2 / capMass (N := N) R)

theorem continuous_molKernel {M : ℕ} (R : ℝ) : Continuous (molKernel (N := N) (M := M) R) :=
  continuous_finset_prod _ fun e _ =>
    (((capPacket_cont R).comp (continuous_apply e)).pow 2).div_const _

theorem molKernel_nonneg {M : ℕ} {R : ℝ} (hR : 0 < R) (y : Cfg N M) :
    0 ≤ molKernel (N := N) R y := by
  unfold molKernel
  apply Finset.prod_nonneg
  intro e _
  exact div_nonneg (sq_nonneg _) (capMass_pos (N := N) hR).le

theorem molKernel_integral {M : ℕ} {R : ℝ} (hR : 0 < R) :
    ∫ y : Cfg N M, molKernel (N := N) R y ∂cfgHaar N M = 1 := by
  unfold molKernel cfgHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin M) (u : SUN N) => capPacket R u ^ 2 / capMass (N := N) R)]
  apply Finset.prod_eq_one
  intro e _
  rw [integral_div]
  exact div_self (capMass_pos (N := N) hR).ne'

theorem molKernel_zero_outside {M : ℕ} {R : ℝ} (hR : 0 < R) (y : Cfg N M)
    (h : ∃ e : Fin M, y e ∉ matrixCap N R) : molKernel (N := N) R y = 0 := by
  obtain ⟨e, he⟩ := h
  unfold molKernel
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [capPacket_zero_outside hR (y e) he]
  simp

theorem integral_cfg_mul_left_eq_self {M : ℕ} (a : Cfg N M) (F : Cfg N M → ℝ) :
    ∫ y : Cfg N M, F (fun e => a e * y e) ∂cfgHaar N M = ∫ y : Cfg N M, F y ∂cfgHaar N M := by
  let eqv : Cfg N M ≃ᵐ Cfg N M :=
    (Homeomorph.piCongrRight fun e => Homeomorph.mulLeft (a e)).toMeasurableEquiv
  have hmp : MeasurePreserving eqv (cfgHaar N M) (cfgHaar N M) :=
    MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N)
      (fun e => measurePreserving_mul_left (sunHaar N) (a e))
  exact hmp.integral_comp' F

theorem integral_cfg_mul_right_eq_self {M : ℕ} (a : Cfg N M) (F : Cfg N M → ℝ) :
    ∫ y : Cfg N M, F (fun e => y e * a e) ∂cfgHaar N M = ∫ y : Cfg N M, F y ∂cfgHaar N M := by
  let eqv : Cfg N M ≃ᵐ Cfg N M :=
    (Homeomorph.piCongrRight fun e => Homeomorph.mulRight (a e)).toMeasurableEquiv
  have hmp : MeasurePreserving eqv (cfgHaar N M) (cfgHaar N M) :=
    MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N)
      (fun e => measurePreserving_mul_right (sunHaar N) (a e))
  exact hmp.integral_comp' F

def mollifyWave {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (x : Cfg N M) : ℝ :=
  ∫ y : Cfg N M, molKernel (N := N) R y * f.wave (fun e => x e * y e) ∂cfgHaar N M

def mollifyGrad {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (e : Fin M) (i : Axis N)
    (x : Cfg N M) : ℝ :=
  ∫ y : Cfg N M, molKernel (N := N) R y * f.grad e i (fun k => x k * y k) ∂cfgHaar N M

private theorem continuous_cfg_param_integral {M : ℕ} (F : Cfg N M → Cfg N M → ℝ)
    (hF : Continuous (fun p : Cfg N M × Cfg N M => F p.1 p.2)) :
    Continuous (fun x : Cfg N M => ∫ y : Cfg N M, F x y ∂cfgHaar N M) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have huc : UniformContinuous (fun p : Cfg N M × Cfg N M => F p.1 p.2) :=
    CompactSpace.uniformContinuous_of_continuous hF
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun x' hx' => ?_⟩
  rw [Real.dist_eq]
  have hi1 : Integrable (fun y : Cfg N M => F x' y) (cfgHaar N M) :=
    cint (hF.comp ((continuous_const (y := x')).prodMk continuous_id))
  have hi2 : Integrable (fun y : Cfg N M => F x y) (cfgHaar N M) :=
    cint (hF.comp ((continuous_const (y := x)).prodMk continuous_id))
  rw [← integral_sub hi1 hi2]
  have hbd : ‖∫ y : Cfg N M, (F x' y - F x y) ∂cfgHaar N M‖ ≤ ε / 2 := by
    calc
      ‖∫ y : Cfg N M, (F x' y - F x y) ∂cfgHaar N M‖
          ≤ ∫ y : Cfg N M, ‖F x' y - F x y‖ ∂cfgHaar N M := norm_integral_le_integral_norm _
      _ ≤ ∫ _y : Cfg N M, (ε / 2) ∂cfgHaar N M := by
        apply integral_mono (hi1.sub hi2).norm (integrable_const _)
        intro y
        have hd : dist (x', y) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hx' hδ
        have hlt := hdist hd
        rw [Real.dist_eq] at hlt
        exact le_of_lt hlt
      _ = ε / 2 := by simp [integral_const, probReal_univ]
  have hnorm : |∫ y : Cfg N M, (F x' y - F x y) ∂cfgHaar N M| =
      ‖∫ y : Cfg N M, (F x' y - F x y) ∂cfgHaar N M‖ := rfl
  linarith

theorem continuous_mollifyWave {M : ℕ} (R : ℝ) (f : MultiLinkState N M) :
    Continuous (mollifyWave R f) := by
  have hmul : Continuous (fun p : Cfg N M × Cfg N M => (fun e => p.1 e * p.2 e)) :=
    continuous_pi fun e => ((continuous_apply e).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)
  exact continuous_cfg_param_integral
    (fun x y => molKernel (N := N) R y * f.wave (fun e => x e * y e))
    (((continuous_molKernel R).comp continuous_snd).mul (f.cont.comp hmul))

theorem continuous_mollifyGrad {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (e : Fin M) (i : Axis N) :
    Continuous (mollifyGrad R f e i) := by
  have hmul : Continuous (fun p : Cfg N M × Cfg N M => (fun k => p.1 k * p.2 k)) :=
    continuous_pi fun k => ((continuous_apply k).comp continuous_fst).mul
      ((continuous_apply k).comp continuous_snd)
  exact continuous_cfg_param_integral
    (fun x y => molKernel (N := N) R y * f.grad e i (fun k => x k * y k))
    (((continuous_molKernel R).comp continuous_snd).mul ((f.grad_cont e i).comp hmul))

theorem mollifyWave_eq_left_kernel {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (x : Cfg N M) :
    mollifyWave R f x =
      ∫ z : Cfg N M, molKernel (N := N) R (fun e => (x e)⁻¹ * z e) * f.wave z ∂cfgHaar N M := by
  unfold mollifyWave
  have h' := integral_cfg_mul_left_eq_self (a := x)
    (F := fun z => molKernel (N := N) R (fun e => (x e)⁻¹ * z e) * f.wave z)
  rw [← h']
  congr 1; funext y
  have hinv : (fun e => (x e)⁻¹ * (x e * y e)) = y := by
    funext e; simp [← mul_assoc]
  rw [hinv]

theorem mollifyWave_hasDeriv_axis {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (e : Fin M)
    (i : Axis N) (x : Cfg N M) :
    HasDerivAt (fun t : ℝ => mollifyWave R f (cfgRotate e i t x))
      (mollifyGrad R f e i x) 0 := by
  have hrot_mul (t : ℝ) (y : Cfg N M) :
      (fun k => cfgRotate e i t x k * y k) = cfgRotate e i t (fun k => x k * y k) := by
    funext k
    by_cases hk : k = e
    · subst hk; simp [cfgRotate, mul_assoc]
    · simp [cfgRotate, Function.update_of_ne hk]
  have hderiv_pt (t : ℝ) (y : Cfg N M) :
      HasDerivAt (fun s : ℝ => molKernel (N := N) R y * f.wave (fun k => cfgRotate e i s x k * y k))
        (molKernel (N := N) R y * f.grad e i (cfgRotate e i t (fun k => x k * y k))) t := by
    simp_rw [hrot_mul]
    have h0 : HasDerivAt (fun s : ℝ => f.wave (cfgRotate e i s (cfgRotate e i t (fun k => x k * y k))))
        (f.grad e i (cfgRotate e i t (fun k => x k * y k))) (t - t) := by
      simpa only [sub_self] using f.deriv_eq e i (cfgRotate e i t (fun k => x k * y k))
    have hst : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hshift : HasDerivAt ((fun s : ℝ => f.wave (cfgRotate e i s (cfgRotate e i t (fun k => x k * y k)))) ∘
        (fun s : ℝ => s - t)) (f.grad e i (cfgRotate e i t (fun k => x k * y k)) * 1) t :=
      HasDerivAt.comp t h0 hst
    simp only [Function.comp_def, mul_one] at hshift
    have hcongr : HasDerivAt (fun s : ℝ => f.wave (cfgRotate e i s (fun k => x k * y k)))
        (f.grad e i (cfgRotate e i t (fun k => x k * y k))) t := by
      refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp only; congr 1; funext k
      by_cases hk : k = e
      · subst hk
        simp only [cfgRotate, Function.update_self, axisPath]
        rw [← mul_assoc (lieFlow _ (s - t)), ← lieFlow_add_eq, sub_add_cancel]
      · simp [cfgRotate, Function.update_of_ne hk]
    exact hcongr.const_mul _
  have hcont_t : Continuous (fun t : ℝ => axisPath N i t) :=
    continuous_lieFlow_path (sunLieBasis N i)
  have hcont_rot : Continuous (fun p : ℝ × Cfg N M => cfgRotate e i p.1 (fun k => x k * p.2 k)) := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = e
    · subst hk
      have h1 : Continuous (fun p : ℝ × Cfg N M => axisPath N i p.1 * (x k * p.2 k)) :=
        (hcont_t.comp continuous_fst).mul
          (continuous_const.mul ((continuous_apply k).comp continuous_snd))
      simpa [cfgRotate] using h1
    · have h1 : Continuous (fun p : ℝ × Cfg N M => x k * p.2 k) :=
        continuous_const.mul ((continuous_apply k).comp continuous_snd)
      simpa [cfgRotate, Function.update_of_ne hk] using h1
  have hcont_F' : Continuous (fun p : ℝ × Cfg N M =>
      molKernel (N := N) R p.2 * f.grad e i (cfgRotate e i p.1 (fun k => x k * p.2 k))) :=
    ((continuous_molKernel R).comp continuous_snd).mul ((f.grad_cont e i).comp hcont_rot)
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (Cfg N M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_F'.continuousOn
  have hcont_F (t : ℝ) : Continuous (fun y : Cfg N M =>
      molKernel (N := N) R y * f.wave (fun k => cfgRotate e i t x k * y k)) :=
    (continuous_molKernel R).mul (f.cont.comp (continuous_pi fun k =>
      continuous_const.mul (continuous_apply k)))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cfgHaar N M)
    (F := fun t y => molKernel (N := N) R y * f.wave (fun k => cfgRotate e i t x k * y k))
    (F' := fun t y => molKernel (N := N) R y * f.grad e i (cfgRotate e i t (fun k => x k * y k)))
    (bound := fun _ => B)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hcont_F t).aestronglyMeasurable)
    (cint (hcont_F 0))
    ((hcont_F'.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht => by
      have hmem : (t, y) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (Cfg N M)) := by
        have habs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        exact ⟨⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩, mem_univ _⟩
      exact hB (t, y) hmem)
    (integrable_const B)
    (Eventually.of_forall fun y t _ => hderiv_pt t y)).2
  have hzero : ∀ y : Cfg N M, cfgRotate e i 0 (fun k => x k * y k) = fun k => x k * y k := by
    intro y; funext k
    by_cases hk : k = e
    · subst hk; simp [cfgRotate, axisPath, lieFlow_zero]
    · simp [cfgRotate, Function.update_of_ne hk]
  simpa [mollifyWave, mollifyGrad, hzero] using hmain

def molLieDeriv {M : ℕ} (R : ℝ) (f : MultiLinkState N M) (e : Fin M) (X : sunLieAlgebra N)
    (x : Cfg N M) : ℝ :=
  ∫ z : Cfg N M,
    ((2 * capPacket R (z e * (x e)⁻¹) * capPacketGrad R (-X) (z e * (x e)⁻¹) / capMass (N := N) R) *
      ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) *
    f.wave z ∂cfgHaar N M

theorem mollifyWave_hasDeriv_lie {M : ℕ} {R : ℝ} (hR : 0 < R) (f : MultiLinkState N M)
    (e : Fin M) (X : sunLieAlgebra N) (x : Cfg N M) :
    HasDerivAt (fun t : ℝ => mollifyWave R f (Function.update x e (lieFlow X t * x e)))
      (molLieDeriv R f e X x) 0 := by
  have hrew (t : ℝ) :
      mollifyWave R f (Function.update x e (lieFlow X t * x e)) =
        ∫ z : Cfg N M,
          ((capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) ^ 2 / capMass (N := N) R) *
            ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) *
          f.wave z ∂cfgHaar N M := by
    rw [mollifyWave_eq_left_kernel]
    congr 1; funext z
    congr 1
    unfold molKernel
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    · simp only [Function.update_self]
      have harg : (lieFlow X t * x e)⁻¹ * z e = (x e)⁻¹ * (lieFlow (-X) t * z e) := by
        rw [mul_inv_rev, lieFlow_inv_eq, mul_assoc]
      rw [harg, capPacket_mul_comm, mul_assoc]
    · apply Finset.prod_congr rfl
      intro k hk
      dsimp only
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp_rw [hrew]
  let rest : Cfg N M → ℝ := fun z =>
    (∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) * f.wave z
  have hrest_cont : Continuous rest :=
    (continuous_finset_prod _ fun k _ =>
      (((capPacket_cont R).comp (continuous_const.mul (continuous_apply k))).pow 2).div_const _).mul f.cont
  have hF_rew (t : ℝ) (z : Cfg N M) :
      ((capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) ^ 2 / capMass (N := N) R) *
        ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) *
      f.wave z =
      (capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) ^ 2 / capMass (N := N) R) * rest z := by
    dsimp [rest]; ring
  simp_rw [hF_rew]
  have hderiv_pt (t : ℝ) (z : Cfg N M) :
      HasDerivAt (fun s : ℝ => (capPacket R (lieFlow (-X) s * (z e * (x e)⁻¹)) ^ 2 /
          capMass (N := N) R) * rest z)
        ((2 * capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) *
          capPacketGrad R (-X) (lieFlow (-X) t * (z e * (x e)⁻¹)) / capMass (N := N) R) * rest z) t := by
    have h1 := capPacket_hasDeriv_at R hR (-X) (z e * (x e)⁻¹) t
    have h2 : HasDerivAt (fun s : ℝ => capPacket R (lieFlow (-X) s * (z e * (x e)⁻¹)) ^ 2)
        (2 * capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) *
          capPacketGrad R (-X) (lieFlow (-X) t * (z e * (x e)⁻¹))) t := by
      have hp := h1.pow 2
      convert hp using 1
      ring
    exact (h2.div_const _).mul_const _
  have hcont_arg : Continuous (fun p : ℝ × Cfg N M => lieFlow (-X) p.1 * (p.2 e * (x e)⁻¹)) :=
    ((continuous_lieFlow_path (-X)).comp continuous_fst).mul
      (((continuous_apply e).comp continuous_snd).mul continuous_const)
  have hcont_F' : Continuous (fun p : ℝ × Cfg N M =>
      (2 * capPacket R (lieFlow (-X) p.1 * (p.2 e * (x e)⁻¹)) *
        capPacketGrad R (-X) (lieFlow (-X) p.1 * (p.2 e * (x e)⁻¹)) / capMass (N := N) R) * rest p.2) :=
    ((((continuous_const.mul ((capPacket_cont R).comp hcont_arg)).mul
      ((capPacketGrad_cont R (-X)).comp hcont_arg)).div_const _).mul (hrest_cont.comp continuous_snd))
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (Cfg N M))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_F'.continuousOn
  have hcont_F (t : ℝ) : Continuous (fun z : Cfg N M =>
      (capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) ^ 2 / capMass (N := N) R) * rest z) :=
    ((((capPacket_cont R).comp (continuous_const.mul ((continuous_apply e).mul continuous_const))).pow 2).div_const _).mul hrest_cont
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cfgHaar N M)
    (F := fun t z => (capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) ^ 2 / capMass (N := N) R) * rest z)
    (F' := fun t z => (2 * capPacket R (lieFlow (-X) t * (z e * (x e)⁻¹)) *
      capPacketGrad R (-X) (lieFlow (-X) t * (z e * (x e)⁻¹)) / capMass (N := N) R) * rest z)
    (bound := fun _ => B)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hcont_F t).aestronglyMeasurable)
    (cint (hcont_F 0))
    ((hcont_F'.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => by
      have hmem : (t, z) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (Cfg N M)) := by
        have habs : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        exact ⟨⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩, mem_univ _⟩
      exact hB (t, z) hmem)
    (integrable_const B)
    (Eventually.of_forall fun z t _ => hderiv_pt t z)).2
  refine hmain.congr_deriv ?_
  unfold molLieDeriv
  congr 1; funext z
  simp only [lieFlow_zero, one_mul, rest]
  ring

theorem molLieDeriv_eq_sum {M : ℕ} {R : ℝ} (hR : 0 < R) (f : MultiLinkState N M)
    (e : Fin M) (X : sunLieAlgebra N) (x : Cfg N M) :
    molLieDeriv R f e X x =
      ∑ i : Axis N, inner ℝ (sunLieBasis N i) X * mollifyGrad R f e i x := by
  have hbasis (i : Axis N) : molLieDeriv R f e (sunLieBasis N i) x = mollifyGrad R f e i x := by
    have h1 := mollifyWave_hasDeriv_lie hR f e (sunLieBasis N i) x
    have h2 := mollifyWave_hasDeriv_axis R f e i x
    exact h1.unique h2
  have hX : X = ∑ i : Axis N, inner ℝ (sunLieBasis N i) X • sunLieBasis N i :=
    ((sunLieBasis N).sum_repr' X).symm
  let rest : Cfg N M → ℝ := fun z =>
    (∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) * f.wave z
  have hlin : molLieDeriv R f e X x =
      ∑ i : Axis N, inner ℝ (sunLieBasis N i) X * molLieDeriv R f e (sunLieBasis N i) x := by
    unfold molLieDeriv
    have hpt (z : Cfg N M) :
        ((2 * capPacket R (z e * (x e)⁻¹) * capPacketGrad R (-X) (z e * (x e)⁻¹) / capMass (N := N) R) *
          ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) * f.wave z =
        ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
          (((2 * capPacket R (z e * (x e)⁻¹) * capPacketGrad R (-sunLieBasis N i) (z e * (x e)⁻¹) /
            capMass (N := N) R) *
            ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) * f.wave z) := by
      have hgrad : capPacketGrad R (-X) (z e * (x e)⁻¹) =
          ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
            capPacketGrad R (-sunLieBasis N i) (z e * (x e)⁻¹) := by
        rw [capPacketGrad_neg]
        conv_lhs => rw [hX]
        rw [capPacketGrad_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [capPacketGrad_smul, capPacketGrad_neg]; ring
      rw [hgrad]
      have hfactor (a b c : ℝ) : (a * (∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
          capPacketGrad R (-sunLieBasis N i) (z e * (x e)⁻¹)) / b) * c =
          ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
            ((a * capPacketGrad R (-sunLieBasis N i) (z e * (x e)⁻¹) / b) * c) := by
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      have h1 := hfactor (2 * capPacket R (z e * (x e)⁻¹)) (capMass (N := N) R) (rest z)
      simpa only [rest, mul_assoc] using h1
    simp_rw [hpt]
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl; intro i _
      rw [integral_const_mul]
    · intro i _
      have hc : Continuous (fun z : Cfg N M =>
          inner ℝ (sunLieBasis N i) X *
            (((2 * capPacket R (z e * (x e)⁻¹) * capPacketGrad R (-sunLieBasis N i) (z e * (x e)⁻¹) /
              capMass (N := N) R) *
              ∏ k ∈ Finset.univ.erase e, (capPacket R ((x k)⁻¹ * z k) ^ 2 / capMass (N := N) R)) * f.wave z)) :=
        continuous_const.mul (((((continuous_const.mul
          ((capPacket_cont R).comp ((continuous_apply e).mul continuous_const))).mul
          ((capPacketGrad_cont R (-sunLieBasis N i)).comp ((continuous_apply e).mul continuous_const))).div_const _).mul
          (continuous_finset_prod _ fun k _ =>
            (((capPacket_cont R).comp (continuous_const.mul (continuous_apply k))).pow 2).div_const _)).mul f.cont)
      exact cint hc
  rw [hlin]
  apply Finset.sum_congr rfl; intro i _
  rw [hbasis i]

def mollifySmooth {M : ℕ} (R : ℝ) (hR : 0 < R) (f : MultiLinkState N M) :
    SmoothCoreState N M where
  wave := mollifyWave R f
  grad := mollifyGrad R f
  cont := continuous_mollifyWave R f
  grad_cont := continuous_mollifyGrad R f
  deriv_eq := mollifyWave_hasDeriv_axis R f
  lie_deriv := fun e X x => by
    rw [← molLieDeriv_eq_sum hR f e X x]
    exact mollifyWave_hasDeriv_lie hR f e X x

theorem mollifySmooth_linkKin_le {M : ℕ} {R : ℝ} (hR : 0 < R) (f : MultiLinkState N M)
    (e : Fin M) :
    linkKin e (mollifySmooth R hR f).toMultiLinkState ≤ linkKin e f := by
  have hpt (i : Axis N) (x : Cfg N M) :
      mollifyGrad R f e i x ^ 2 ≤
        ∫ y : Cfg N M, molKernel (N := N) R y * f.grad e i (fun k => x k * y k) ^ 2 ∂cfgHaar N M := by
    unfold mollifyGrad
    have ha : Continuous (fun y : Cfg N M => Real.sqrt (molKernel (N := N) R y)) :=
      (continuous_molKernel R).sqrt
    have hb : Continuous (fun y : Cfg N M =>
        Real.sqrt (molKernel (N := N) R y) * f.grad e i (fun k => x k * y k)) :=
      ha.mul ((f.grad_cont e i).comp (continuous_pi fun k => continuous_const.mul (continuous_apply k)))
    have hcs := cs_integral_sq (μ := cfgHaar N M) ha hb
    have hmul : (fun y : Cfg N M => Real.sqrt (molKernel (N := N) R y) *
        (Real.sqrt (molKernel (N := N) R y) * f.grad e i (fun k => x k * y k))) =
        fun y => molKernel (N := N) R y * f.grad e i (fun k => x k * y k) := by
      funext y
      rw [← mul_assoc, Real.mul_self_sqrt (molKernel_nonneg hR y)]
    have ha2 : (fun y : Cfg N M => Real.sqrt (molKernel (N := N) R y) ^ 2) = molKernel (N := N) R := by
      funext y; exact Real.sq_sqrt (molKernel_nonneg hR y)
    have hb2 : (fun y : Cfg N M =>
        (Real.sqrt (molKernel (N := N) R y) * f.grad e i (fun k => x k * y k)) ^ 2) =
        fun y => molKernel (N := N) R y * f.grad e i (fun k => x k * y k) ^ 2 := by
      funext y; rw [mul_pow, Real.sq_sqrt (molKernel_nonneg hR y)]
    rw [hmul, ha2, hb2, molKernel_integral hR, one_mul] at hcs
    exact hcs
  have hsum_pt (x : Cfg N M) :
      ∑ i : Axis N, mollifyGrad R f e i x ^ 2 ≤
        ∫ y : Cfg N M, molKernel (N := N) R y *
          (∑ i : Axis N, f.grad e i (fun k => x k * y k) ^ 2) ∂cfgHaar N M := by
    calc
      ∑ i : Axis N, mollifyGrad R f e i x ^ 2
          ≤ ∑ i : Axis N, ∫ y : Cfg N M,
              molKernel (N := N) R y * f.grad e i (fun k => x k * y k) ^ 2 ∂cfgHaar N M :=
        Finset.sum_le_sum fun i _ => hpt i x
      _ = ∫ y : Cfg N M, ∑ i : Axis N,
            molKernel (N := N) R y * f.grad e i (fun k => x k * y k) ^ 2 ∂cfgHaar N M := by
        rw [← integral_finset_sum]
        intro i _
        exact cint ((continuous_molKernel R).mul (((f.grad_cont e i).comp
          (continuous_pi fun k => continuous_const.mul (continuous_apply k))).pow 2))
      _ = _ := by
        congr 1; funext y; rw [← Finset.mul_sum]
  have hmul_cont : Continuous (fun p : Cfg N M × Cfg N M => (fun k => p.1 k * p.2 k)) :=
    continuous_pi fun k => ((continuous_apply k).comp continuous_fst).mul
      ((continuous_apply k).comp continuous_snd)
  have hjoint : Integrable (fun p : Cfg N M × Cfg N M =>
      molKernel (N := N) R p.2 * (∑ i : Axis N, f.grad e i (fun k => p.1 k * p.2 k) ^ 2))
      ((cfgHaar N M).prod (cfgHaar N M)) :=
    cint (((continuous_molKernel R).comp continuous_snd).mul
      (continuous_finset_sum _ fun i _ => ((f.grad_cont e i).comp hmul_cont).pow 2))
  have hmono := integral_mono
    (cint (continuous_finset_sum _ fun i _ => (continuous_mollifyGrad R f e i).pow 2))
    hjoint.integral_prod_left hsum_pt
  rw [integral_integral_swap hjoint] at hmono
  simp_rw [integral_const_mul,
    integral_cfg_mul_right_eq_self _ (fun x => ∑ i : Axis N, f.grad e i x ^ 2)] at hmono
  rw [integral_mul_const, molKernel_integral hR, one_mul] at hmono
  exact hmono

theorem mollifyWave_uniform_approx {M : ℕ} (f : MultiLinkState N M) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Cfg N M, |mollifyWave R f x - f.wave x| ≤ ε := by
  have hunif := CompactSpace.uniformContinuous_of_continuous f.cont
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨δ, hδ, hδ_spec⟩ := hunif ε hε
  refine ⟨δ / 2, by positivity, fun x => ?_⟩
  have hR : 0 < δ / 2 := by positivity
  have hsub : mollifyWave (δ / 2) f x - f.wave x =
      ∫ y : Cfg N M, molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)
        ∂cfgHaar N M := by
    unfold mollifyWave
    have hi1 : Integrable (fun y : Cfg N M =>
        molKernel (N := N) (δ / 2) y * f.wave (fun e => x e * y e)) (cfgHaar N M) :=
      cint ((continuous_molKernel (δ / 2)).mul
        (f.cont.comp (continuous_pi fun e => continuous_const.mul (continuous_apply e))))
    have hi2 : Integrable (fun y : Cfg N M => molKernel (N := N) (δ / 2) y * f.wave x) (cfgHaar N M) :=
      cint ((continuous_molKernel (δ / 2)).mul continuous_const)
    have hrew : (fun y : Cfg N M =>
        molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)) =
        fun y => molKernel (N := N) (δ / 2) y * f.wave (fun e => x e * y e) -
          molKernel (N := N) (δ / 2) y * f.wave x := by
      funext y; ring
    rw [hrew, integral_sub hi1 hi2, integral_mul_const, molKernel_integral hR, one_mul]
  rw [hsub]
  have hpt (y : Cfg N M) :
      |molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)| ≤
        molKernel (N := N) (δ / 2) y * ε := by
    by_cases hcap : ∀ e : Fin M, y e ∈ matrixCap N (δ / 2)
    · have hdist : dist (fun e => x e * y e) x < δ := by
        rw [dist_pi_lt_iff hδ]
        intro e
        have hye : ‖(y e).val - 1‖ < δ / 2 := hcap e
        have hde : dist (x e * y e) (x e) = ‖(y e).val - 1‖ := by
          rw [Subtype.dist_eq, dist_eq_norm]
          have hfac : (x e * y e).val - (x e).val = (x e).val * ((y e).val - 1) := by
            change (x e).val * (y e).val - (x e).val = _; rw [mul_sub, mul_one]
          rw [hfac, left_unitary_norm]
        rw [hde]; linarith
      have hf := hδ_spec hdist
      rw [Real.dist_eq] at hf
      rw [abs_mul, abs_of_nonneg (molKernel_nonneg hR y)]
      exact mul_le_mul_of_nonneg_left hf.le (molKernel_nonneg hR y)
    · push Not at hcap
      rw [molKernel_zero_outside hR y hcap]
      simp
  have hi_abs : Integrable (fun y : Cfg N M =>
      |molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)|) (cfgHaar N M) :=
    cint (((continuous_molKernel (δ / 2)).mul
      ((f.cont.comp (continuous_pi fun e => continuous_const.mul (continuous_apply e))).sub
        continuous_const)).abs)
  have hi_rhs : Integrable (fun y : Cfg N M => molKernel (N := N) (δ / 2) y * ε) (cfgHaar N M) :=
    cint ((continuous_molKernel (δ / 2)).mul continuous_const)
  calc
    |∫ y : Cfg N M, molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)
        ∂cfgHaar N M|
        ≤ ∫ y : Cfg N M, |molKernel (N := N) (δ / 2) y * (f.wave (fun e => x e * y e) - f.wave x)|
          ∂cfgHaar N M := abs_integral_le_integral_abs
    _ ≤ ∫ y : Cfg N M, molKernel (N := N) (δ / 2) y * ε ∂cfgHaar N M :=
        integral_mono hi_abs hi_rhs hpt
    _ = ε := by rw [integral_mul_const, molKernel_integral hR, one_mul]

theorem mollifyWave_simultaneous_approx {M : ℕ} (f : MultiLinkState N M)
    (Q1 Q2 : Cfg N M → ℝ) (hQ1 : Continuous Q1) (hQ2 : Continuous Q2) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧
      |∫ x, mollifyWave R f x ^ 2 ∂cfgHaar N M - multiMass f| ≤ η ∧
      |∫ x, Q1 x * mollifyWave R f x ^ 2 ∂cfgHaar N M - ∫ x, Q1 x * f.wave x ^ 2 ∂cfgHaar N M| ≤ η ∧
      |∫ x, Q2 x * mollifyWave R f x ^ 2 ∂cfgHaar N M - ∫ x, Q2 x * f.wave x ^ 2 ∂cfgHaar N M| ≤ η := by
  obtain ⟨Bf, hBf⟩ := isCompact_univ.exists_bound_of_continuousOn f.cont.continuousOn
  obtain ⟨B1, hB1⟩ := isCompact_univ.exists_bound_of_continuousOn hQ1.continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_univ.exists_bound_of_continuousOn hQ2.continuousOn
  let Mf : ℝ := max Bf 0
  let MQ : ℝ := max (max B1 B2) 1
  have hMf : 0 ≤ Mf := le_max_right _ _
  have hMQ : 1 ≤ MQ := le_max_right _ _
  let ε : ℝ := min 1 (η / (MQ * (2 * Mf + 1)))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hη (by positivity))
  obtain ⟨R, hR, happrox⟩ := mollifyWave_uniform_approx f hε
  have hgen (Q : Cfg N M → ℝ) (hQ : Continuous Q) (hQB : ∀ x, |Q x| ≤ MQ) :
      |∫ x, Q x * mollifyWave R f x ^ 2 ∂cfgHaar N M -
        ∫ x, Q x * f.wave x ^ 2 ∂cfgHaar N M| ≤ η := by
    have hi1 : Integrable (fun x : Cfg N M => Q x * mollifyWave R f x ^ 2) (cfgHaar N M) :=
      cint (hQ.mul ((continuous_mollifyWave R f).pow 2))
    have hi2 : Integrable (fun x : Cfg N M => Q x * f.wave x ^ 2) (cfgHaar N M) :=
      cint (hQ.mul (f.cont.pow 2))
    have hsub : (∫ x, Q x * mollifyWave R f x ^ 2 ∂cfgHaar N M) -
        (∫ x, Q x * f.wave x ^ 2 ∂cfgHaar N M) =
        ∫ x, Q x * (mollifyWave R f x ^ 2 - f.wave x ^ 2) ∂cfgHaar N M := by
      rw [← integral_sub hi1 hi2]
      congr 1; funext x; ring
    rw [hsub]
    have hpt (x : Cfg N M) : |Q x * (mollifyWave R f x ^ 2 - f.wave x ^ 2)| ≤ η := by
      have hfx : |f.wave x| ≤ Mf := (hBf x (mem_univ x)).trans (le_max_left _ _)
      have hdiff := happrox x
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hsum : |mollifyWave R f x + f.wave x| ≤ 2 * Mf + 1 := by
        have heq : mollifyWave R f x + f.wave x = (mollifyWave R f x - f.wave x) + 2 * f.wave x := by ring
        rw [heq]
        calc
          |(mollifyWave R f x - f.wave x) + 2 * f.wave x|
              ≤ |mollifyWave R f x - f.wave x| + |2 * f.wave x| := abs_add_le _ _
          _ = |mollifyWave R f x - f.wave x| + 2 * |f.wave x| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ ε + 2 * Mf := by linarith
          _ ≤ 2 * Mf + 1 := by linarith
      have hsq : |mollifyWave R f x ^ 2 - f.wave x ^ 2| ≤ (2 * Mf + 1) * ε := by
        have hfac : mollifyWave R f x ^ 2 - f.wave x ^ 2 =
            (mollifyWave R f x + f.wave x) * (mollifyWave R f x - f.wave x) := by ring
        rw [hfac, abs_mul]
        exact mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      have hε2 : ε ≤ η / (MQ * (2 * Mf + 1)) := min_le_right _ _
      have hpos_den : 0 < MQ * (2 * Mf + 1) := by positivity
      calc
        |Q x * (mollifyWave R f x ^ 2 - f.wave x ^ 2)|
            = |Q x| * |mollifyWave R f x ^ 2 - f.wave x ^ 2| := abs_mul _ _
        _ ≤ MQ * ((2 * Mf + 1) * ε) := mul_le_mul (hQB x) hsq (abs_nonneg _) (by positivity)
        _ = (MQ * (2 * Mf + 1)) * ε := by ring
        _ ≤ (MQ * (2 * Mf + 1)) * (η / (MQ * (2 * Mf + 1))) :=
            mul_le_mul_of_nonneg_left hε2 hpos_den.le
        _ = η := mul_div_cancel₀ η hpos_den.ne'
    calc
      |∫ x, Q x * (mollifyWave R f x ^ 2 - f.wave x ^ 2) ∂cfgHaar N M|
          ≤ ∫ x, |Q x * (mollifyWave R f x ^ 2 - f.wave x ^ 2)| ∂cfgHaar N M :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _x : Cfg N M, η ∂cfgHaar N M :=
        integral_mono (cint ((hQ.mul (((continuous_mollifyWave R f).pow 2).sub (f.cont.pow 2))).abs))
          (integrable_const η) hpt
      _ = η := by simp [integral_const, probReal_univ]
  refine ⟨R, hR, ?_, hgen Q1 hQ1 fun x => (hB1 x (mem_univ x)).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    hgen Q2 hQ2 fun x => (hB2 x (mem_univ x)).trans
      ((le_max_right _ _).trans (le_max_left _ _))⟩
  have h1 := hgen (fun _ => 1) continuous_const fun _ => by simpa using hMQ
  simpa [multiMass] using h1

theorem coreBottom_eq_multiBottom {M P : ℕ} (L : PlaquetteModel N M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    coreBottom L κ J = multiBottom L κ J := by
  have hne_core : (coreRayleigh L κ J).Nonempty := by
    refine ⟨_, SmoothCoreState.constant N M, ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N M)
    rw [multiMass_constant]; norm_num
  have hbdd_core : BddBelow (coreRayleigh L κ J) := by
    use 0
    rintro v ⟨f, hf, rfl⟩
    exact div_nonneg (multiEnergy_nonneg L hκ hJ f.toMultiLinkState) hf.le
  apply le_antisymm
  · apply le_csInf (multiRayleigh_nonempty L κ J)
    rintro v ⟨f, hf, rfl⟩
    by_contra hlt
    push Not at hlt
    let δ := coreBottom L κ J - multiEnergy L κ J f / multiMass f
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hcore_nn : 0 ≤ coreBottom L κ J := le_csInf hne_core fun w ⟨g, hg, hw⟩ => by
      rw [hw]; exact div_nonneg (multiEnergy_nonneg L hκ hJ g.toMultiLinkState) hg.le
    let denom : ℝ := J + coreBottom L κ J + 1
    have hdenom : 0 < denom := by dsimp [denom]; positivity
    let η : ℝ := min (multiMass f / 2) (δ * multiMass f / (2 * denom))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨R, hR, hmass_err, hpot_err, _⟩ :=
      mollifyWave_simultaneous_approx f L.potential (fun _ => 0) L.continuous_potential
        continuous_const hη
    let g := mollifySmooth R hR f
    have hgm_eq : multiMass g.toMultiLinkState = ∫ x, mollifyWave R f x ^ 2 ∂cfgHaar N M := rfl
    have hgm : 0 < multiMass g.toMultiLinkState := by
      rw [hgm_eq]
      have h1 := (abs_le.mp hmass_err).1
      have h2 : η ≤ multiMass f / 2 := min_le_left _ _
      linarith
    have hkin : totalKin g.toMultiLinkState ≤ totalKin f :=
      Finset.sum_le_sum fun e _ => mollifySmooth_linkKin_le hR f e
    have hpot : (∫ x, L.potential x * g.wave x ^ 2 ∂cfgHaar N M) ≤
        (∫ x, L.potential x * f.wave x ^ 2 ∂cfgHaar N M) + η := by
      have h1 := (abs_le.mp hpot_err).2
      simpa [g, mollifySmooth] using (show _ ≤ _ by linarith)
    have hEn : multiEnergy L κ J g.toMultiLinkState ≤ multiEnergy L κ J f + J * η := by
      unfold multiEnergy
      nlinarith
    have hle : coreBottom L κ J ≤ multiEnergy L κ J g.toMultiLinkState / multiMass g.toMultiLinkState :=
      csInf_le hbdd_core ⟨g, hgm, rfl⟩
    have hmul := (le_div_iff₀ hgm).mp hle
    have hmass_lb : multiMass f - η ≤ multiMass g.toMultiLinkState := by
      rw [hgm_eq]; linarith [(abs_le.mp hmass_err).1]
    have hstep : coreBottom L κ J * (multiMass f - η) ≤ multiEnergy L κ J f + J * η := by
      nlinarith [mul_le_mul_of_nonneg_left hmass_lb hcore_nn]
    have hδeq : δ * multiMass f = coreBottom L κ J * multiMass f - multiEnergy L κ J f := by
      dsimp [δ]; field_simp [hf.ne']
    have hη_le : η ≤ δ * multiMass f / (2 * denom) := min_le_right _ _
    have hsmall : (J + coreBottom L κ J) * η < δ * multiMass f := by
      have h1 : (J + coreBottom L κ J) * η ≤ (J + coreBottom L κ J) * (δ * multiMass f / (2 * denom)) :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      have h2 : (J + coreBottom L κ J) * (δ * multiMass f / (2 * denom)) < δ * multiMass f := by
        have hlt_d : J + coreBottom L κ J < 2 * denom := by dsimp [denom]; linarith
        calc
          (J + coreBottom L κ J) * (δ * multiMass f / (2 * denom))
              = (δ * multiMass f) * ((J + coreBottom L κ J) / (2 * denom)) := by ring
          _ < (δ * multiMass f) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt_d) (by positivity)
          _ = δ * multiMass f := mul_one _
      linarith
    linarith
  · apply le_csInf hne_core
    rintro v ⟨f, hf, rfl⟩
    exact csInf_le (multiRayleigh_bdd L hκ hJ) ⟨f.toMultiLinkState, hf, rfl⟩

theorem physBottom_eq_multiBottom {V M P : ℕ} (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = multiBottom G.model κ J :=
  (physBottom_eq_coreBottom G hκ hJ).trans (coreBottom_eq_multiBottom G.model hκ hJ)

theorem physBottom_eq_complexMultiBottom {V M P : ℕ} (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = complexMultiBottom G.model κ J :=
  (physBottom_eq_multiBottom G hκ hJ).trans (complexMultiBottom_eq_real G.model hκ hJ).symm

theorem higgs_coreBottom_eq_bottom {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.coreBottom g γ J = G.bottom g γ J := by
  let S_core : Set ℝ := {v | ∃ f : SmoothCoreState N (V + M),
    0 < multiMass f.toMultiLinkState ∧ v = G.energy g γ J f.toMultiLinkState / multiMass f.toMultiLinkState}
  let S_all : Set ℝ := {v | ∃ f : MultiLinkState N (V + M),
    0 < multiMass f ∧ v = G.energy g γ J f / multiMass f}
  have hne_core : S_core.Nonempty := by
    refine ⟨_, SmoothCoreState.constant N (V + M), ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N (V + M))
    rw [multiMass_constant]; norm_num
  have hne_all : S_all.Nonempty := by
    refine ⟨_, MultiLinkState.constant N (V + M), ?_, rfl⟩
    rw [multiMass_constant]; norm_num
  have hbdd_core : BddBelow S_core := by
    use 0; rintro v ⟨f, hf, rfl⟩; exact div_nonneg (G.energy_nonneg hg hγ hJ f.toMultiLinkState) hf.le
  have hbdd_all : BddBelow S_all := by
    use 0; rintro v ⟨f, hf, rfl⟩; exact div_nonneg (G.energy_nonneg hg hγ hJ f) hf.le
  change sInf S_core = sInf S_all
  apply le_antisymm
  · apply le_csInf hne_all
    rintro v ⟨f, hf, rfl⟩
    by_contra hlt
    push Not at hlt
    let δ := sInf S_core - G.energy g γ J f / multiMass f
    have hδ : 0 < δ := sub_pos.mpr hlt
    have hcore_nn : 0 ≤ sInf S_core := le_csInf hne_core fun w ⟨u, hu, hw⟩ => by
      rw [hw]; exact div_nonneg (G.energy_nonneg hg hγ hJ u.toMultiLinkState) hu.le
    let denom : ℝ := g⁻¹ ^ 2 + J + sInf S_core + 1
    have hdenom : 0 < denom := by dsimp [denom]; positivity
    let η : ℝ := min (multiMass f / 2) (δ * multiMass f / (2 * denom))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨R, hR, hmass_err, hmag_err, hhig_err⟩ :=
      mollifyWave_simultaneous_approx f G.magPot G.higgsPot G.continuous_magPot G.continuous_higgsPot hη
    let u := mollifySmooth R hR f
    have hum_eq : multiMass u.toMultiLinkState = ∫ x, mollifyWave R f x ^ 2 ∂cfgHaar N (V + M) := rfl
    have hum : 0 < multiMass u.toMultiLinkState := by
      rw [hum_eq]
      have h1 := (abs_le.mp hmass_err).1
      have h2 : η ≤ multiMass f / 2 := min_le_left _ _
      linarith
    have hkin : ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i u.toMultiLinkState ≤
        ∑ i : Fin (V + M), G.energyCoeff g γ J i * linkKin i f := by
      apply Finset.sum_le_sum; intro i _
      have hc : 0 ≤ G.energyCoeff g γ J i := by dsimp [HiggsLattice.energyCoeff]; split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_left (mollifySmooth_linkKin_le hR f i) hc
    have hmag : (∫ z, G.magPot z * u.wave z ^ 2 ∂cfgHaar N (V + M)) ≤
        (∫ z, G.magPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) + η := by
      have h1 := (abs_le.mp hmag_err).2
      simpa [u, mollifySmooth] using (show _ ≤ _ by linarith)
    have hhig : (∫ z, G.higgsPot z * u.wave z ^ 2 ∂cfgHaar N (V + M)) ≤
        (∫ z, G.higgsPot z * f.wave z ^ 2 ∂cfgHaar N (V + M)) + η := by
      have h1 := (abs_le.mp hhig_err).2
      simpa [u, mollifySmooth] using (show _ ≤ _ by linarith)
    have hEn : G.energy g γ J u.toMultiLinkState ≤ G.energy g γ J f + (g⁻¹ ^ 2 + J) * η := by
      unfold HiggsLattice.energy
      have hg2 : 0 ≤ g⁻¹ ^ 2 := by positivity
      nlinarith
    have hle : sInf S_core ≤ G.energy g γ J u.toMultiLinkState / multiMass u.toMultiLinkState :=
      csInf_le hbdd_core ⟨u, hum, rfl⟩
    have hmul := (le_div_iff₀ hum).mp hle
    have hmass_lb : multiMass f - η ≤ multiMass u.toMultiLinkState := by
      rw [hum_eq]; linarith [(abs_le.mp hmass_err).1]
    have hstep : sInf S_core * (multiMass f - η) ≤ G.energy g γ J f + (g⁻¹ ^ 2 + J) * η := by
      nlinarith [mul_le_mul_of_nonneg_left hmass_lb hcore_nn]
    have hδeq : δ * multiMass f = sInf S_core * multiMass f - G.energy g γ J f := by
      dsimp [δ]; field_simp [hf.ne']
    have hη_le : η ≤ δ * multiMass f / (2 * denom) := min_le_right _ _
    have hsmall : (g⁻¹ ^ 2 + J + sInf S_core) * η < δ * multiMass f := by
      have h1 : (g⁻¹ ^ 2 + J + sInf S_core) * η ≤
          (g⁻¹ ^ 2 + J + sInf S_core) * (δ * multiMass f / (2 * denom)) :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      have h2 : (g⁻¹ ^ 2 + J + sInf S_core) * (δ * multiMass f / (2 * denom)) < δ * multiMass f := by
        have hlt_d : g⁻¹ ^ 2 + J + sInf S_core < 2 * denom := by dsimp [denom]; linarith
        calc
          (g⁻¹ ^ 2 + J + sInf S_core) * (δ * multiMass f / (2 * denom))
              = (δ * multiMass f) * ((g⁻¹ ^ 2 + J + sInf S_core) / (2 * denom)) := by ring
          _ < (δ * multiMass f) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt_d) (by positivity)
          _ = δ * multiMass f := mul_one _
      linarith
    linarith
  · apply le_csInf hne_core
    rintro v ⟨f, hf, rfl⟩
    exact csInf_le hbdd_all ⟨f.toMultiLinkState, hf, rfl⟩

theorem higgs_physCoreBottom_eq_bottom {V M P : ℕ} (G : HiggsLattice N V M P)
    {g γ J : ℝ} (hg : 0 < g) (hγ : 0 < γ) (hJ : 0 < J) :
    G.physCoreBottom g γ J = G.bottom g γ J :=
  (higgs_physCoreBottom_eq_coreBottom G hg hγ hJ).trans (higgs_coreBottom_eq_bottom G hg hγ hJ)

end Mollification

section PositivityImproving

private theorem cintP {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_pos_of_continuous_nonneg_nonzero {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] {g : Ω → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hne : ∃ x, g x ≠ 0) : 0 < ∫ x, g x ∂μ := by
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < g x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
  let U : Set Ω := {y | g x / 2 < g y}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg
  have hU_ne : U.Nonempty := ⟨x, by dsimp [U]; linarith⟩
  have hU_pos : 0 < μ U := hU_open.measure_pos μ hU_ne
  have hU_real : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hlb : (g x / 2) * μ.real U ≤ ∫ y, g y ∂μ := by
    have hmono := integral_mono ((integrable_const (g x / 2)).indicator hU_open.measurableSet)
      (cintP μ hg) (fun y => by
        by_cases hy : y ∈ U
        · rw [Set.indicator_of_mem hy]; exact le_of_lt hy
        · rw [Set.indicator_of_notMem hy]; exact hnn y)
    rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hprod : 0 < (g x / 2) * μ.real U := by positivity
  linarith

private theorem continuous_kernel_op {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [FirstCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {K : Ω → Ω → ℝ} (hK : Continuous (fun p : Ω × Ω => K p.1 p.2))
    {u : Ω → ℝ} (hu : Continuous u) :
    Continuous (fun x => ∫ y, K x y * u y ∂μ) := by
  have hc : Continuous (fun p : Ω × Ω => K p.1 p.2 * u p.2) :=
    hK.mul (hu.comp continuous_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact MeasureTheory.continuous_of_dominated (bound := fun _ => B)
    (fun x => (hc.comp ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => hB (x, y) (mem_univ _))
    (integrable_const B)
    (Eventually.of_forall fun y => hc.comp (continuous_id.prodMk (continuous_const (y := y))))

theorem positivity_improving_ground_unique_invariant {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {K : Ω → Ω → ℝ} (hK_cont : Continuous (fun p : Ω × Ω => K p.1 p.2))
    (_hK_symm : ∀ x y, K x y = K y x) (hK_pos : ∀ x y, 0 < K x y)
    {lam : ℝ}
    (hmax : ∀ u : Ω → ℝ, Continuous u →
      ∫ x, u x * (∫ y, K x y * u y ∂μ) ∂μ ≤ lam * ∫ x, u x ^ 2 ∂μ)
    {f : Ω → ℝ} (hf_cont : Continuous f) (hf_nz : ∃ x, f x ≠ 0)
    (hf_eig : ∀ x, ∫ y, K x y * f y ∂μ = lam * f x) :
    0 < lam ∧
    ((∀ x, 0 < f x) ∨ (∀ x, f x < 0)) ∧
    (∀ g : Ω → ℝ, Continuous g → (∀ x, ∫ y, K x y * g y ∂μ = lam * g x) →
      ∃ c : ℝ, ∀ x, g x = c * f x) ∧
    (∀ α : Ω ≃ₜ Ω, MeasurePreserving α μ μ →
      (∀ x y, K (α x) (α y) = K x y) → ∀ x, f (α x) = f x) := by
  have hlam_pos : 0 < lam := by
    have hpos_int : 0 < ∫ x, |f x| * (∫ y, K x y * |f y| ∂μ) ∂μ := by
      apply integral_pos_of_continuous_nonneg_nonzero
        (hf_cont.abs.mul (continuous_kernel_op hK_cont hf_cont.abs))
        (fun x => mul_nonneg (abs_nonneg _)
          (integral_nonneg fun y => mul_nonneg (hK_pos x y).le (abs_nonneg _)))
      obtain ⟨x0, hx0⟩ := hf_nz
      refine ⟨x0, mul_ne_zero (abs_ne_zero.mpr hx0) ?_⟩
      have hinner : 0 < ∫ y, K x0 y * |f y| ∂μ :=
        integral_pos_of_continuous_nonneg_nonzero
          ((hK_cont.comp ((continuous_const (y := x0)).prodMk continuous_id)).mul hf_cont.abs)
          (fun y => mul_nonneg (hK_pos x0 y).le (abs_nonneg _))
          ⟨x0, mul_ne_zero (hK_pos x0 x0).ne' (abs_ne_zero.mpr hx0)⟩
      exact hinner.ne'
    have hle := hmax (fun x => |f x|) hf_cont.abs
    have hsq_pos : 0 < ∫ x, |f x| ^ 2 ∂μ :=
      integral_pos_of_continuous_nonneg_nonzero (hf_cont.abs.pow 2)
        (fun _ => sq_nonneg _) (by obtain ⟨x0, hx0⟩ := hf_nz; exact ⟨x0, by positivity⟩)
    nlinarith
  have hsign : ∀ u : Ω → ℝ, Continuous u → (∃ x, u x ≠ 0) →
      (∀ x, ∫ y, K x y * u y ∂μ = lam * u x) →
      (∀ x, 0 < u x) ∨ (∀ x, u x < 0) := by
    intro u hu_cont hu_nz hu_eig
    have hnorm_eq : ∫ x, u x * (∫ y, K x y * u y ∂μ) ∂μ = lam * ∫ x, u x ^ 2 ∂μ := by
      simp_rw [hu_eig]
      have hrew : (fun x => u x * (lam * u x)) = fun x => lam * u x ^ 2 := by funext x; ring
      rw [hrew, integral_const_mul]
    have habs_le : ∫ x, u x * (∫ y, K x y * u y ∂μ) ∂μ ≤
        ∫ x, |u x| * (∫ y, K x y * |u y| ∂μ) ∂μ := by
      have hpt (x : Ω) : u x * (∫ y, K x y * u y ∂μ) ≤ |u x| * (∫ y, K x y * |u y| ∂μ) := by
        have h1 : |∫ y, K x y * u y ∂μ| ≤ ∫ y, K x y * |u y| ∂μ := by
          have ha : ∀ y, |K x y * u y| = K x y * |u y| := fun y => by
            rw [abs_mul, abs_of_pos (hK_pos x y)]
          simpa only [ha] using abs_integral_le_integral_abs (μ := μ) (f := fun y => K x y * u y)
        calc
          u x * (∫ y, K x y * u y ∂μ) ≤ |u x * (∫ y, K x y * u y ∂μ)| := le_abs_self _
          _ = |u x| * |∫ y, K x y * u y ∂μ| := abs_mul _ _
          _ ≤ |u x| * (∫ y, K x y * |u y| ∂μ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      exact integral_mono (cintP μ (hu_cont.mul (continuous_kernel_op hK_cont hu_cont)))
        (cintP μ (hu_cont.abs.mul (continuous_kernel_op hK_cont hu_cont.abs))) hpt
    have habs_max := hmax (fun x => |u x|) hu_cont.abs
    have hsq_abs : ∫ x, |u x| ^ 2 ∂μ = ∫ x, u x ^ 2 ∂μ := by
      congr 1; funext x; exact sq_abs (u x)
    rw [hsq_abs] at habs_max
    have habs_eq : ∫ x, |u x| * (∫ y, K x y * |u y| ∂μ) ∂μ = lam * ∫ x, u x ^ 2 ∂μ :=
      le_antisymm habs_max (hnorm_eq ▸ habs_le)
    have hdiff_zero : ∫ p : Ω × Ω, K p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2) ∂(μ.prod μ) = 0 := by
      have h1 : Integrable (fun p : Ω × Ω => K p.1 p.2 * (|u p.1| * |u p.2|)) (μ.prod μ) :=
        cintP (μ.prod μ) (hK_cont.mul ((hu_cont.abs.comp continuous_fst).mul (hu_cont.abs.comp continuous_snd)))
      have h2 : Integrable (fun p : Ω × Ω => K p.1 p.2 * (u p.1 * u p.2)) (μ.prod μ) :=
        cintP (μ.prod μ) (hK_cont.mul ((hu_cont.comp continuous_fst).mul (hu_cont.comp continuous_snd)))
      have hrew : (fun p : Ω × Ω => K p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2)) =
          fun p => K p.1 p.2 * (|u p.1| * |u p.2|) - K p.1 p.2 * (u p.1 * u p.2) := by
        funext p; ring
      rw [hrew, integral_sub h1 h2, MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod _ h2]
      have ha_eq : (∫ x, ∫ y, K x y * (|u x| * |u y|) ∂μ ∂μ) =
          ∫ x, |u x| * (∫ y, K x y * |u y| ∂μ) ∂μ := by
        congr 1; funext x
        have h : (fun y => K x y * (|u x| * |u y|)) = fun y => |u x| * (K x y * |u y|) := by
          funext y; ring
        rw [h, integral_const_mul]
      have hb_eq : (∫ x, ∫ y, K x y * (u x * u y) ∂μ ∂μ) =
          ∫ x, u x * (∫ y, K x y * u y ∂μ) ∂μ := by
        congr 1; funext x
        have h : (fun y => K x y * (u x * u y)) = fun y => u x * (K x y * u y) := by
          funext y; ring
        rw [h, integral_const_mul]
      rw [ha_eq, hb_eq, habs_eq, hnorm_eq, sub_self]
    have hprod_sign : ∀ x y : Ω, |u x| * |u y| = u x * u y := by
      have hcont_d : Continuous (fun p : Ω × Ω =>
          K p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2)) :=
        hK_cont.mul (((hu_cont.abs.comp continuous_fst).mul (hu_cont.abs.comp continuous_snd)).sub
          ((hu_cont.comp continuous_fst).mul (hu_cont.comp continuous_snd)))
      have hnn_d : ∀ p : Ω × Ω, 0 ≤ K p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2) := fun p => by
        apply mul_nonneg (hK_pos p.1 p.2).le
        have := le_abs_self (u p.1 * u p.2)
        rw [abs_mul] at this; linarith
      have hzero_d : ∀ p : Ω × Ω, K p.1 p.2 * (|u p.1| * |u p.2| - u p.1 * u p.2) = 0 := by
        intro p
        by_contra hne
        have hpos := integral_pos_of_continuous_nonneg_nonzero (μ := μ.prod μ) hcont_d hnn_d ⟨p, hne⟩
        linarith
      intro x y
      have h0 := hzero_d (x, y)
      rcases mul_eq_zero.mp h0 with hK0 | hd0
      · exact absurd hK0 (hK_pos x y).ne'
      · linarith
    obtain ⟨x0, hx0⟩ := hu_nz
    have hnot_zero : ∀ x : Ω, u x ≠ 0 := by
      intro x hx
      have h0 := hu_eig x
      rw [hx, mul_zero] at h0
      have hsame_sign : ∀ y : Ω, u x0 * u y ≥ 0 := fun y => by
        have := hprod_sign x0 y; nlinarith [abs_nonneg (u x0), abs_nonneg (u y)]
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · have hle0 : ∀ y, u y ≤ 0 := fun y => by
          by_contra hgt; push Not at hgt; nlinarith [hsame_sign y]
        have hpos_int : 0 < ∫ y, K x y * (-u y) ∂μ :=
          integral_pos_of_continuous_nonneg_nonzero
            ((hK_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).mul hu_cont.neg)
            (fun y => mul_nonneg (hK_pos x y).le (by linarith [hle0 y]))
            ⟨x0, mul_ne_zero (hK_pos x x0).ne' (by linarith)⟩
        have hneg_eq : ∫ y, K x y * (-u y) ∂μ = -(∫ y, K x y * u y ∂μ) := by
          have hrew : (fun y => K x y * (-u y)) = fun y => -(K x y * u y) := by funext y; ring
          rw [hrew, integral_neg]
        linarith
      · have hge0 : ∀ y, 0 ≤ u y := fun y => by
          by_contra hlt; push Not at hlt; nlinarith [hsame_sign y]
        have hpos_int : 0 < ∫ y, K x y * u y ∂μ :=
          integral_pos_of_continuous_nonneg_nonzero
            ((hK_cont.comp ((continuous_const (y := x)).prodMk continuous_id)).mul hu_cont)
            (fun y => mul_nonneg (hK_pos x y).le (hge0 y))
            ⟨x0, mul_ne_zero (hK_pos x x0).ne' hpos.ne'⟩
        linarith
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · right; intro x
      have h := hprod_sign x0 x
      have hne := hnot_zero x
      by_contra hge; push Not at hge
      have hxp : 0 < u x := lt_of_le_of_ne hge (Ne.symm hne)
      rw [abs_of_neg hneg, abs_of_pos hxp] at h
      nlinarith
    · left; intro x
      have h := hprod_sign x0 x
      have hne := hnot_zero x
      by_contra hle; push Not at hle
      have hxn : u x < 0 := lt_of_le_of_ne hle hne
      rw [abs_of_pos hpos, abs_of_neg hxn] at h
      nlinarith
  have hf_sign := hsign f hf_cont hf_nz hf_eig
  have huniq : ∀ g : Ω → ℝ, Continuous g → (∀ x, ∫ y, K x y * g y ∂μ = lam * g x) →
      ∃ c : ℝ, ∀ x, g x = c * f x := by
    intro g hg_cont hg_eig
    obtain ⟨x0, hx0⟩ := hf_nz
    let c : ℝ := g x0 / f x0
    refine ⟨c, fun x => ?_⟩
    let h : Ω → ℝ := fun y => g y - c * f y
    have hh_cont : Continuous h := hg_cont.sub (continuous_const.mul hf_cont)
    have hh_eig : ∀ y, ∫ z, K y z * h z ∂μ = lam * h y := by
      intro y
      have hrew : (fun z => K y z * h z) = fun z => K y z * g z - c * (K y z * f z) := by
        funext z; dsimp [h]; ring
      have hi1 : Integrable (fun z => K y z * g z) μ :=
        cintP μ ((hK_cont.comp ((continuous_const (y := y)).prodMk continuous_id)).mul hg_cont)
      have hi2 : Integrable (fun z => c * (K y z * f z)) μ :=
        (cintP μ ((hK_cont.comp ((continuous_const (y := y)).prodMk continuous_id)).mul hf_cont)).const_mul c
      rw [hrew, integral_sub hi1 hi2, integral_const_mul, hg_eig y, hf_eig y]
      dsimp [h]; ring
    have hh0 : h x0 = 0 := by dsimp [h, c]; field_simp [hx0]; ring
    by_contra hne
    have hhz : ∃ y, h y ≠ 0 := ⟨x, sub_ne_zero.mpr hne⟩
    rcases hsign h hh_cont hhz hh_eig with hpos | hneg
    · linarith [hpos x0]
    · linarith [hneg x0]
  refine ⟨hlam_pos, hf_sign, huniq, ?_⟩
  intro α hα_mp hα_K
  have hα_me : MeasurePreserving α.toMeasurableEquiv μ μ := hα_mp
  have hcomp_eig : ∀ x, ∫ y, K x y * f (α y) ∂μ = lam * f (α x) := by
    intro x
    have h1 : ∫ y, K (α x) (α y) * f (α y) ∂μ = ∫ z, K (α x) z * f z ∂μ :=
      hα_me.integral_comp' (g := fun z => K (α x) z * f z)
    have h2 : (fun y => K (α x) (α y) * f (α y)) = fun y => K x y * f (α y) := by
      funext y; rw [hα_K x y]
    rw [h2] at h1
    rw [h1, hf_eig (α x)]
  obtain ⟨c, hc⟩ := huniq (fun x => f (α x)) (hf_cont.comp α.continuous) hcomp_eig
  have hnorm_f : ∫ x, f (α x) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ :=
    hα_me.integral_comp' (g := fun z => f z ^ 2)
  have hnorm_c : ∫ x, f (α x) ^ 2 ∂μ = c ^ 2 * ∫ x, f x ^ 2 ∂μ := by
    have hrew : (fun x => f (α x) ^ 2) = fun x => c ^ 2 * f x ^ 2 := by
      funext x; rw [hc x]; ring
    rw [hrew, integral_const_mul]
  have hf_sq_pos : 0 < ∫ x, f x ^ 2 ∂μ :=
    integral_pos_of_continuous_nonneg_nonzero (hf_cont.pow 2) (fun _ => sq_nonneg _)
      (by obtain ⟨x0, hx0⟩ := hf_nz; exact ⟨x0, by positivity⟩)
  have hc2 : c ^ 2 = 1 := by nlinarith
  obtain ⟨x0, _⟩ := hf_nz
  have hc_pos : 0 < c := by
    rcases hf_sign with hpos | hneg
    · have h1 := hpos (α x0)
      have h2 := hpos x0
      rw [hc x0] at h1; nlinarith
    · have h1 := hneg (α x0)
      have h2 := hneg x0
      rw [hc x0] at h1; nlinarith
  have hc1 : c = 1 := by nlinarith
  intro x; rw [hc x, hc1, one_mul]

end PositivityImproving

section ConcreteSingleLinkLowerBound

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cintS {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def singleVertexGauge {V : ℕ} (v0 : Fin V) (g : SUN N) : GaugeCfg N V :=
  fun v => if v = v0 then g else 1

private def compGaugeActHomeo {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (h : GaugeCfg N V) : CompCfg N M {e} ≃ₜ CompCfg N M {e} :=
  Homeomorph.piCongrRight fun k =>
    (Homeomorph.mulLeft (h (src k.1))).trans (Homeomorph.mulRight (h (dst k.1))⁻¹)

private theorem measurePreserving_compGaugeActHomeo {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (h : GaugeCfg N V) :
    MeasurePreserving (compGaugeActHomeo (N := N) src dst e h).toMeasurableEquiv
      (compHaar N M {e}) (compHaar N M {e}) := by
  unfold compHaar
  have hpi := MeasureTheory.measurePreserving_pi
    (α := fun _ : {k : Fin M // k ∉ ({e} : Finset (Fin M))} => SUN N)
    (f := fun k (u : SUN N) => h (src k.1) * u * (h (dst k.1))⁻¹)
    (fun _ => sunHaar N) (fun _ => sunHaar N) (fun k =>
      (measurePreserving_mul_right (sunHaar N) (h (dst k.1))⁻¹).comp
        (measurePreserving_mul_left (sunHaar N) (h (src k.1))))
  exact hpi

private theorem mergeCfg_singleVertexGauge {V M : ℕ} (src dst : Fin M → Fin V) (e : Fin M)
    (hno : src e ≠ dst e) (g : SUN N) (w : SUN N) (y : CompCfg N M {e}) :
    gaugeAct src dst (singleVertexGauge (src e) g) (mergeCfg {e} (fun _ => w) y) =
      mergeCfg {e} (fun _ => g * w) (compGaugeActHomeo src dst e (singleVertexGauge (src e) g) y) := by
  funext k
  by_cases hk : k = e
  · subst hk
    simp [gaugeAct, mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, singleVertexGauge, hno.symm]
  · have hmem : k ∉ ({e} : Finset (Fin M)) := by simpa using hk
    simp [gaugeAct, mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hmem, compGaugeActHomeo]

private def stapleAfter {M : ℕ} (p : Plaquette M) (idx : Fin 4) (e : Fin M)
    (y : CompCfg N M {e}) : SUN N :=
  let evalLink : SignedLink M → SUN N := fun s =>
    if h : s.link ∈ ({e} : Finset (Fin M)) then 1
    else if s.inverse then (y ⟨s.link, h⟩)⁻¹ else y ⟨s.link, h⟩
  match idx with
  | ⟨0, _⟩ => evalLink (p.links 1) * evalLink (p.links 2) * evalLink (p.links 3)
  | ⟨1, _⟩ => evalLink (p.links 2) * evalLink (p.links 3) * evalLink (p.links 0)
  | ⟨2, _⟩ => evalLink (p.links 3) * evalLink (p.links 0) * evalLink (p.links 1)
  | ⟨3, _⟩ => evalLink (p.links 0) * evalLink (p.links 1) * evalLink (p.links 2)

private theorem continuous_stapleAfter {M : ℕ} (p : Plaquette M) (idx : Fin 4) (e : Fin M) :
    Continuous (stapleAfter (N := N) p idx e) := by
  have heval (s : SignedLink M) : Continuous (fun y : CompCfg N M {e} =>
      if h : s.link ∈ ({e} : Finset (Fin M)) then (1 : SUN N)
      else if s.inverse then (y ⟨s.link, h⟩)⁻¹ else y ⟨s.link, h⟩) := by
    by_cases h : s.link ∈ ({e} : Finset (Fin M))
    · simp only [dite_eq_left h]; exact continuous_const
    · simp only [dite_eq_right h]
      have hcoord : Continuous (fun y : CompCfg N M {e} => y ⟨s.link, h⟩) :=
        continuous_apply (⟨s.link, h⟩ : {x : Fin M // x ∉ ({e} : Finset (Fin M))})
      cases s.inverse
      · simpa using hcoord
      · simpa using hcoord.inv
  fin_cases idx <;> exact ((heval _).mul (heval _)).mul (heval _)

private def stapleCenter {M : ℕ} (p : Plaquette M) (idx : Fin 4) (e : Fin M)
    (y : CompCfg N M {e}) : SUN N :=
  if (p.links idx).inverse then stapleAfter p idx e y else (stapleAfter p idx e y)⁻¹

private theorem continuous_stapleCenter {M : ℕ} (p : Plaquette M) (idx : Fin 4) (e : Fin M) :
    Continuous (stapleCenter (N := N) p idx e) := by
  unfold stapleCenter
  split_ifs
  · exact continuous_stapleAfter p idx e
  · exact (continuous_stapleAfter p idx e).inv

private theorem norm_sub_one_conj (a b : SUN N) :
    ‖(a * b * a⁻¹).val - 1‖ = ‖b.val - 1‖ := by
  have h : (a * b * a⁻¹).val - 1 = a.val * (b.val - 1) * a.valᴴ := by
    change a.val * b.val * a.valᴴ - 1 = a.val * (b.val - 1) * a.valᴴ
    rw [mul_sub, mul_one, sub_mul, unitary_eq]
  rw [h]
  have h1 : ‖a.val * (b.val - 1) * a.valᴴ‖ = ‖a.val * (b.val - 1)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (a.val * (b.val - 1) * a.valᴴ),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, left_unitary_norm,
      Matrix.frobenius_norm_conjTranspose]
  rw [h1, left_unitary_norm]

private theorem plaquette_hol_dist_eq_stapleCenter {M : ℕ} (p : Plaquette M) (idx : Fin 4)
    {e : Fin M} (he : (p.links idx).link = e) (w : SUN N) (y : CompCfg N M {e}) :
    ‖(p.hol (mergeCfg {e} (fun _ => w) y)).val - 1‖ =
      ‖w.val - (stapleCenter p idx e y).val‖ := by
  have hne_all : ∀ j : Fin 4, j ≠ idx → (p.links j).link ≠ e := by
    intro j hj heq
    exact hj (p.distinct (heq.trans he.symm))
  have heval_ne : ∀ j : Fin 4, j ≠ idx →
      (p.links j).eval (mergeCfg {e} (fun _ => w) y) =
        if h : (p.links j).link ∈ ({e} : Finset (Fin M)) then 1
        else if (p.links j).inverse then (y ⟨(p.links j).link, h⟩)⁻¹ else y ⟨(p.links j).link, h⟩ := by
    intro j hj
    have hnot : (p.links j).link ∉ ({e} : Finset (Fin M)) := by simpa using hne_all j hj
    rw [dite_eq_right hnot]
    unfold SignedLink.eval
    have hm : mergeCfg {e} (fun _ => w) y (p.links j).link = y ⟨(p.links j).link, hnot⟩ := by
      simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply, hnot]
    rw [hm]
  have heval_eq : (p.links idx).eval (mergeCfg {e} (fun _ => w) y) =
      if (p.links idx).inverse then w⁻¹ else w := by
    unfold SignedLink.eval
    have hm : mergeCfg {e} (fun _ => w) y (p.links idx).link = w := by
      rw [he]; simp [mergeCfg, Equiv.piEquivPiSubtypeProd_symm_apply]
    rw [hm]
  have hconj : ‖(p.hol (mergeCfg {e} (fun _ => w) y)).val - 1‖ =
      ‖((if (p.links idx).inverse then w⁻¹ else w) * stapleAfter p idx e y).val - 1‖ := by
    rw [Plaquette.hol_eq]
    fin_cases idx <;> dsimp only at heval_eq heval_ne ⊢
    · change (p.links 0).eval (mergeCfg {e} (fun _ => w) y) = _ at heval_eq
      rw [heval_eq, heval_ne 1 (by decide), heval_ne 2 (by decide), heval_ne 3 (by decide)]
      simp only [stapleAfter, mul_assoc]
    · change (p.links 1).eval (mergeCfg {e} (fun _ => w) y) = _ at heval_eq
      let a := (p.links 0).eval (mergeCfg {e} (fun _ => w) y)
      let x1 := if (p.links 1).inverse then w⁻¹ else w
      let x2 := (p.links 2).eval (mergeCfg {e} (fun _ => w) y)
      let x3 := (p.links 3).eval (mergeCfg {e} (fun _ => w) y)
      have hcyc := norm_sub_one_conj a⁻¹ (a * x1 * x2 * x3)
      have hsimp : a⁻¹ * (a * x1 * x2 * x3) * (a⁻¹)⁻¹ = x1 * (x2 * x3 * a) := by group
      rw [hsimp] at hcyc
      have ha : a = if h : (p.links 0).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 0).inverse then (y ⟨(p.links 0).link, h⟩)⁻¹ else y ⟨(p.links 0).link, h⟩ :=
        heval_ne 0 (by decide)
      have hx2 : x2 = if h : (p.links 2).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 2).inverse then (y ⟨(p.links 2).link, h⟩)⁻¹ else y ⟨(p.links 2).link, h⟩ :=
        heval_ne 2 (by decide)
      have hx3 : x3 = if h : (p.links 3).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 3).inverse then (y ⟨(p.links 3).link, h⟩)⁻¹ else y ⟨(p.links 3).link, h⟩ :=
        heval_ne 3 (by decide)
      rw [heval_eq]
      change ‖(a * x1 * x2 * x3).val - 1‖ = _
      rw [← hcyc, ha, hx2, hx3]
      rfl
    · change (p.links 2).eval (mergeCfg {e} (fun _ => w) y) = _ at heval_eq
      let x0 := (p.links 0).eval (mergeCfg {e} (fun _ => w) y)
      let x1 := (p.links 1).eval (mergeCfg {e} (fun _ => w) y)
      let x2 := if (p.links 2).inverse then w⁻¹ else w
      let x3 := (p.links 3).eval (mergeCfg {e} (fun _ => w) y)
      have hcyc := norm_sub_one_conj (x0 * x1)⁻¹ (x0 * x1 * x2 * x3)
      have hsimp : (x0 * x1)⁻¹ * (x0 * x1 * x2 * x3) * ((x0 * x1)⁻¹)⁻¹ = x2 * (x3 * x0 * x1) := by group
      rw [hsimp] at hcyc
      have hx0 : x0 = if h : (p.links 0).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 0).inverse then (y ⟨(p.links 0).link, h⟩)⁻¹ else y ⟨(p.links 0).link, h⟩ :=
        heval_ne 0 (by decide)
      have hx1 : x1 = if h : (p.links 1).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 1).inverse then (y ⟨(p.links 1).link, h⟩)⁻¹ else y ⟨(p.links 1).link, h⟩ :=
        heval_ne 1 (by decide)
      have hx3 : x3 = if h : (p.links 3).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 3).inverse then (y ⟨(p.links 3).link, h⟩)⁻¹ else y ⟨(p.links 3).link, h⟩ :=
        heval_ne 3 (by decide)
      rw [heval_eq]
      change ‖(x0 * x1 * x2 * x3).val - 1‖ = _
      rw [← hcyc, hx0, hx1, hx3]
      rfl
    · change (p.links 3).eval (mergeCfg {e} (fun _ => w) y) = _ at heval_eq
      let x0 := (p.links 0).eval (mergeCfg {e} (fun _ => w) y)
      let x1 := (p.links 1).eval (mergeCfg {e} (fun _ => w) y)
      let x2 := (p.links 2).eval (mergeCfg {e} (fun _ => w) y)
      let x3 := if (p.links 3).inverse then w⁻¹ else w
      have hcyc := norm_sub_one_conj (x0 * x1 * x2)⁻¹ (x0 * x1 * x2 * x3)
      have hsimp : (x0 * x1 * x2)⁻¹ * (x0 * x1 * x2 * x3) * ((x0 * x1 * x2)⁻¹)⁻¹ = x3 * (x0 * x1 * x2) := by group
      rw [hsimp] at hcyc
      have hx0 : x0 = if h : (p.links 0).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 0).inverse then (y ⟨(p.links 0).link, h⟩)⁻¹ else y ⟨(p.links 0).link, h⟩ :=
        heval_ne 0 (by decide)
      have hx1 : x1 = if h : (p.links 1).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 1).inverse then (y ⟨(p.links 1).link, h⟩)⁻¹ else y ⟨(p.links 1).link, h⟩ :=
        heval_ne 1 (by decide)
      have hx2 : x2 = if h : (p.links 2).link ∈ ({e} : Finset (Fin M)) then 1
          else if (p.links 2).inverse then (y ⟨(p.links 2).link, h⟩)⁻¹ else y ⟨(p.links 2).link, h⟩ :=
        heval_ne 2 (by decide)
      rw [heval_eq]
      change ‖(x0 * x1 * x2 * x3).val - 1‖ = _
      rw [← hcyc, hx0, hx1, hx2]
      rfl
  rw [hconj]
  unfold stapleCenter
  cases hinv : (p.links idx).inverse
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let W := stapleAfter p idx e y
    have hWW : W.valᴴ * W.val = 1 := by
      have h1 := Matrix.mem_unitaryGroup_iff'.mp W.property.1
      simpa [Matrix.star_eq_conjTranspose] using h1
    have hfac : (w * W).val - 1 = (w.val - (W⁻¹).val) * W.val := by
      change w.val * W.val - 1 = (w.val - W.valᴴ) * W.val
      rw [sub_mul, hWW]
    rw [hfac, ← Matrix.frobenius_norm_conjTranspose ((w.val - (W⁻¹).val) * W.val),
      Matrix.conjTranspose_mul]
    have hleft : ‖W.valᴴ * (w.val - (W⁻¹).val)ᴴ‖ = ‖(w.val - (W⁻¹).val)ᴴ‖ :=
      left_unitary_norm (W⁻¹) (w.val - (W⁻¹).val)ᴴ
    rw [hleft, Matrix.frobenius_norm_conjTranspose]
  · simp only [↓reduceIte]
    let W := stapleAfter p idx e y
    have hww : w.valᴴ * w.val = 1 := by
      have h1 := Matrix.mem_unitaryGroup_iff'.mp w.property.1
      simpa [Matrix.star_eq_conjTranspose] using h1
    have hfac : (w⁻¹ * W).val - 1 = w.valᴴ * (W.val - w.val) := by
      change w.valᴴ * W.val - 1 = w.valᴴ * (W.val - w.val)
      rw [mul_sub, hww]
    rw [hfac]
    have hleft : ‖w.valᴴ * (W.val - w.val)‖ = ‖W.val - w.val‖ :=
      left_unitary_norm (w⁻¹) (W.val - w.val)
    rw [hleft, norm_sub_rev]

private theorem stapleCenter_gaugeAct {V M P : ℕ} (G : GaugeLattice N V M P) (pid : Fin P)
    (idx : Fin 4) {e : Fin M} (he : ((G.model.plaq pid).links idx).link = e)
    (hno : G.src e ≠ G.dst e) (g : SUN N) (y : CompCfg N M {e}) :
    stapleCenter (G.model.plaq pid) idx e
        (compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g) y) =
      g * stapleCenter (G.model.plaq pid) idx e y := by
  let h := singleVertexGauge (N := N) (G.src e) g
  have hne_all : ∀ j : Fin 4, j ≠ idx → ((G.model.plaq pid).links j).link ≠ e := by
    intro j hj heq
    exact hj ((G.model.plaq pid).distinct (heq.trans he.symm))
  have hstep : ∀ j : Fin 4, j ≠ idx →
      (if hm : ((G.model.plaq pid).links j).link ∈ ({e} : Finset (Fin M)) then (1 : SUN N)
       else if ((G.model.plaq pid).links j).inverse then
         (compGaugeActHomeo G.src G.dst e h y ⟨((G.model.plaq pid).links j).link, hm⟩)⁻¹
       else compGaugeActHomeo G.src G.dst e h y ⟨((G.model.plaq pid).links j).link, hm⟩) =
      h (signedSrc G.src G.dst ((G.model.plaq pid).links j)) *
        (if hm : ((G.model.plaq pid).links j).link ∈ ({e} : Finset (Fin M)) then (1 : SUN N)
         else if ((G.model.plaq pid).links j).inverse then (y ⟨((G.model.plaq pid).links j).link, hm⟩)⁻¹
         else y ⟨((G.model.plaq pid).links j).link, hm⟩) *
        (h (signedDst G.src G.dst ((G.model.plaq pid).links j)))⁻¹ := by
    intro j hj
    have hnot : ((G.model.plaq pid).links j).link ∉ ({e} : Finset (Fin M)) := by simpa using hne_all j hj
    rw [dite_eq_right hnot, dite_eq_right hnot]
    cases hinv : ((G.model.plaq pid).links j).inverse
    · simp [compGaugeActHomeo, signedSrc, signedDst, hinv]
    · simp [compGaugeActHomeo, signedSrc, signedDst, hinv, mul_inv_rev, mul_assoc]
  have hW : stapleAfter (G.model.plaq pid) idx e (compGaugeActHomeo G.src G.dst e h y) =
      h (signedDst G.src G.dst ((G.model.plaq pid).links idx)) * stapleAfter (G.model.plaq pid) idx e y *
        (h (signedSrc G.src G.dst ((G.model.plaq pid).links idx)))⁻¹ := by
    have hc01 := G.closed01 pid
    have hc12 := G.closed12 pid
    have hc23 := G.closed23 pid
    have hc30 := G.closed30 pid
    fin_cases idx <;> dsimp only at hstep ⊢
    · simp only [stapleAfter]
      rw [hstep 1 (by decide), hstep 2 (by decide), hstep 3 (by decide)]
      rw [← hc01, hc12, hc23, hc30]; group; rfl
    · simp only [stapleAfter]
      rw [hstep 2 (by decide), hstep 3 (by decide), hstep 0 (by decide)]
      rw [← hc12, hc23, hc30, hc01]; group; rfl
    · simp only [stapleAfter]
      rw [hstep 3 (by decide), hstep 0 (by decide), hstep 1 (by decide)]
      rw [← hc23, hc30, hc01, hc12]; group; rfl
    · simp only [stapleAfter]
      rw [hstep 0 (by decide), hstep 1 (by decide), hstep 2 (by decide)]
      rw [← hc30, hc01, hc12, hc23]; group; rfl
  unfold stapleCenter
  cases hinv : ((G.model.plaq pid).links idx).inverse
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hs : signedSrc G.src G.dst ((G.model.plaq pid).links idx) = G.src e := by
      simp [signedSrc, hinv, he]
    have hd : signedDst G.src G.dst ((G.model.plaq pid).links idx) = G.dst e := by
      simp [signedDst, hinv, he]
    rw [hW, hs, hd]
    have hh1 : h (G.src e) = g := by simp [h, singleVertexGauge]
    have hh2 : h (G.dst e) = 1 := by simp [h, singleVertexGauge, hno.symm]
    rw [hh1, hh2, one_mul, mul_inv_rev, inv_inv]
  · simp only [↓reduceIte]
    have hs : signedSrc G.src G.dst ((G.model.plaq pid).links idx) = G.dst e := by
      simp [signedSrc, hinv, he]
    have hd : signedDst G.src G.dst ((G.model.plaq pid).links idx) = G.src e := by
      simp [signedDst, hinv, he]
    rw [hW, hs, hd]
    have hh1 : h (G.src e) = g := by simp [h, singleVertexGauge]
    have hh2 : h (G.dst e) = 1 := by simp [h, singleVertexGauge, hno.symm]
    rw [hh1, hh2, inv_one, mul_one]

private theorem bessel_sun_integral {d : ℕ} (φ : Fin d → SUN N → ℂ)
    (hcont : ∀ k, Continuous (φ k))
    (horth : ∀ k l, ∫ u : SUN N, star (φ k u) * φ l u ∂sunHaar N = if k = l then 1 else 0)
    {F : SUN N → ℂ} (hF : Integrable F (sunHaar N)) (hF2 : Integrable (fun u => ‖F u‖ ^ 2) (sunHaar N)) :
    ∑ k : Fin d, ‖∫ u : SUN N, star (φ k u) * F u ∂sunHaar N‖ ^ 2 ≤
      ∫ u : SUN N, ‖F u‖ ^ 2 ∂sunHaar N := by
  let c : Fin d → ℂ := fun k => ∫ u : SUN N, star (φ k u) * F u ∂sunHaar N
  have hnonneg : 0 ≤ ∫ u : SUN N, ‖F u - ∑ k : Fin d, c k * φ k u‖ ^ 2 ∂sunHaar N :=
    integral_nonneg fun _ => sq_nonneg _
  have hrew (u : SUN N) :
      ‖F u - ∑ k : Fin d, c k * φ k u‖ ^ 2 =
        (‖F u‖ ^ 2 - 2 * (∑ k : Fin d, (star (c k) * (star (φ k u) * F u)).re)) +
          ∑ k : Fin d, ∑ l : Fin d, (star (c k) * c l * (star (φ k u) * φ l u)).re := by
    have hnorm (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    rw [hnorm (F u - ∑ k : Fin d, c k * φ k u), hnorm (F u)]
    have hexp : star (F u - ∑ k : Fin d, c k * φ k u) * (F u - ∑ k : Fin d, c k * φ k u) =
        star (F u) * F u -
          (∑ k : Fin d, star (c k) * (star (φ k u) * F u)) -
          (∑ k : Fin d, c k * (star (F u) * φ k u)) +
          ∑ k : Fin d, ∑ l : Fin d, star (c k) * c l * (star (φ k u) * φ l u) := by
      rw [star_sub, star_sum, sub_mul, mul_sub, mul_sub, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      have h1 : ∑ k : Fin d, star (c k * φ k u) * F u =
          ∑ k : Fin d, star (c k) * (star (φ k u) * F u) := by
        apply Finset.sum_congr rfl; intro k _; rw [star_mul]; ring
      have h2 : ∑ k : Fin d, star (F u) * (c k * φ k u) =
          ∑ k : Fin d, c k * (star (F u) * φ k u) := by
        apply Finset.sum_congr rfl; intro k _; ring
      have h3 : ∑ k : Fin d, star (c k * φ k u) * (∑ l : Fin d, c l * φ l u) =
          ∑ k : Fin d, ∑ l : Fin d, star (c k) * c l * (star (φ k u) * φ l u) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; rw [star_mul]; ring
      rw [h1, h2, h3]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      Complex.re_sum]
    have hconj_eq (k : Fin d) :
        (c k * (star (F u) * φ k u)).re = (star (c k) * (star (φ k u) * F u)).re := by
      have h : star (c k * (star (F u) * φ k u)) = star (c k) * (star (φ k u) * F u) := by
        rw [star_mul, star_mul, star_star]; ring
      rw [← Complex.conj_re, ← Complex.star_def, h]
    simp_rw [hconj_eq, Complex.re_sum]
    ring
  have hint_cross (k : Fin d) : Integrable (fun u : SUN N => star (φ k u) * F u) (sunHaar N) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont k).continuousOn
    refine hF.norm.const_mul (max B 0) |>.mono'
      (((hcont k).star.aestronglyMeasurable).mul hF.aestronglyMeasurable)
      (Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right ((hB u (mem_univ u)).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_t1 : Integrable (fun u : SUN N =>
      2 * ∑ k : Fin d, (star (c k) * (star (φ k u) * F u)).re) (sunHaar N) :=
    (integrable_finset_sum _ fun k _ =>
      Complex.reCLM.integrable_comp ((hint_cross k).const_mul (star (c k)))).const_mul 2
  have hint_t2 : Integrable (fun u : SUN N =>
      ∑ k : Fin d, ∑ l : Fin d, (star (c k) * c l * (star (φ k u) * φ l u)).re) (sunHaar N) :=
    cintS (continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ =>
      Complex.continuous_re.comp (continuous_const.mul ((hcont k).star.mul (hcont l))))
  have hint_sub : Integrable (fun u : SUN N =>
      ‖F u‖ ^ 2 - 2 * ∑ k : Fin d, (star (c k) * (star (φ k u) * F u)).re) (sunHaar N) :=
    hF2.sub hint_t1
  simp_rw [hrew] at hnonneg
  rw [integral_add hint_sub hint_t2, integral_sub hF2 hint_t1, integral_const_mul] at hnonneg
  have hterm1 : ∫ u : SUN N, ∑ k : Fin d, (star (c k) * (star (φ k u) * F u)).re ∂sunHaar N =
      ∑ k : Fin d, ‖c k‖ ^ 2 := by
    have hki (k : Fin d) : Integrable (fun u : SUN N =>
        (star (c k) * (star (φ k u) * F u)).re) (sunHaar N) :=
      Complex.reCLM.integrable_comp ((hint_cross k).const_mul (star (c k)))
    rw [integral_finset_sum Finset.univ (fun k _ => hki k)]
    apply Finset.sum_congr rfl; intro k _
    have hre_comm := Complex.reCLM.integral_comp_comm ((hint_cross k).const_mul (star (c k)))
    change ∫ u : SUN N, Complex.reCLM (star (c k) * (star (φ k u) * F u)) ∂sunHaar N = _
    rw [hre_comm, integral_const_mul]
    change (star (c k) * c k).re = ‖c k‖ ^ 2
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hterm2 : ∫ u : SUN N,
      ∑ k : Fin d, ∑ l : Fin d, (star (c k) * c l * (star (φ k u) * φ l u)).re ∂sunHaar N =
      ∑ k : Fin d, ‖c k‖ ^ 2 := by
    have hki (k : Fin d) : Integrable (fun u : SUN N =>
        ∑ l : Fin d, (star (c k) * c l * (star (φ k u) * φ l u)).re) (sunHaar N) :=
      cintS (continuous_finset_sum _ fun l _ =>
        Complex.continuous_re.comp (continuous_const.mul ((hcont k).star.mul (hcont l))))
    rw [integral_finset_sum Finset.univ (fun k _ => hki k)]
    apply Finset.sum_congr rfl; intro k _
    have hli (l : Fin d) : Integrable (fun u : SUN N =>
        (star (c k) * c l * (star (φ k u) * φ l u)).re) (sunHaar N) :=
      cintS (Complex.continuous_re.comp (continuous_const.mul ((hcont k).star.mul (hcont l))))
    rw [integral_finset_sum Finset.univ (fun l _ => hli l)]
    have hinner (l : Fin d) :
        ∫ u : SUN N, (star (c k) * c l * (star (φ k u) * φ l u)).re ∂sunHaar N =
          if k = l then ‖c k‖ ^ 2 else 0 := by
      have hcl : Integrable (fun u : SUN N => star (c k) * c l * (star (φ k u) * φ l u)) (sunHaar N) :=
        cintS (continuous_const.mul ((hcont k).star.mul (hcont l)))
      have hre_comm := Complex.reCLM.integral_comp_comm hcl
      change ∫ u : SUN N, Complex.reCLM (star (c k) * c l * (star (φ k u) * φ l u)) ∂sunHaar N = _
      rw [hre_comm, integral_const_mul, horth k l]
      split_ifs with hkl
      · subst hkl
        simp only [mul_one]
        change (star (c k) * c k).re = ‖c k‖ ^ 2
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      · simp
    simp_rw [hinner]
    simp
  rw [hterm1, hterm2] at hnonneg
  linarith

private theorem cs_complex_integral_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b) :
    ‖∫ x, S.indicator (fun x => a x * b x) x ∂μ‖ ^ 2 ≤
      (∫ x, S.indicator (fun x => ‖a x‖ ^ 2) x ∂μ) *
      (∫ x, S.indicator (fun x => ‖b x‖ ^ 2) x ∂μ) := by
  have h1 : ‖∫ x, S.indicator (fun x => a x * b x) x ∂μ‖ ≤
      ∫ x, S.indicator (fun x => ‖a x‖ * ‖b x‖) x ∂μ := by
    calc
      ‖∫ x, S.indicator (fun x => a x * b x) x ∂μ‖
          ≤ ∫ x, ‖S.indicator (fun x => a x * b x) x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, S.indicator (fun x => ‖a x‖ * ‖b x‖) x ∂μ := by
        congr 1; funext x
        by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  have hA : 0 ≤ ∫ x, S.indicator (fun x => ‖a x‖ ^ 2) x ∂μ :=
    integral_nonneg fun x => by by_cases hx : x ∈ S <;> simp [hx]
  have hC : 0 ≤ ∫ x, S.indicator (fun x => ‖b x‖ ^ 2) x ∂μ :=
    integral_nonneg fun x => by by_cases hx : x ∈ S <;> simp [hx]
  set A := ∫ x, S.indicator (fun x => ‖a x‖ ^ 2) x ∂μ
  set B := ∫ x, S.indicator (fun x => ‖a x‖ * ‖b x‖) x ∂μ
  set C := ∫ x, S.indicator (fun x => ‖b x‖ ^ 2) x ∂μ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    have h0 : 0 ≤ ∫ x, S.indicator (fun x => (t * ‖a x‖ + ‖b x‖) ^ 2) x ∂μ :=
      integral_nonneg fun x => by by_cases hx : x ∈ S <;> simp [hx, sq_nonneg]
    have hexp : (fun x => S.indicator (fun x => (t * ‖a x‖ + ‖b x‖) ^ 2) x) =
        fun x => (t ^ 2 * S.indicator (fun x => ‖a x‖ ^ 2) x +
          2 * t * S.indicator (fun x => ‖a x‖ * ‖b x‖) x) +
          S.indicator (fun x => ‖b x‖ ^ 2) x := by
      funext x; by_cases hx : x ∈ S <;> simp [hx]; ring
    have hi1 : Integrable (fun x => t ^ 2 * S.indicator (fun x => ‖a x‖ ^ 2) x) μ :=
      ((cintS (ha.norm.pow 2)).indicator hS).const_mul _
    have hi2 : Integrable (fun x => 2 * t * S.indicator (fun x => ‖a x‖ * ‖b x‖) x) μ :=
      ((cintS (ha.norm.mul hb.norm)).indicator hS).const_mul _
    have hi12 : Integrable (fun x => t ^ 2 * S.indicator (fun x => ‖a x‖ ^ 2) x +
        2 * t * S.indicator (fun x => ‖a x‖ * ‖b x‖) x) μ := hi1.add hi2
    have hi3 : Integrable (fun x => S.indicator (fun x => ‖b x‖ ^ 2) x) μ :=
      (cintS (hb.norm.pow 2)).indicator hS
    rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hq := hquad (-(C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_add] at hq
        have hc : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad (-B / A)
      have hc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hc] at hq
      have : B ^ 2 / A ≤ C := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at this
  have hnorm_sq : ‖∫ x, S.indicator (fun x => a x * b x) x ∂μ‖ ^ 2 ≤ B ^ 2 := by
    nlinarith [norm_nonneg (∫ x, S.indicator (fun x => a x * b x) x ∂μ)]
  exact hnorm_sq.trans hB2

private theorem integral_cfg_singleton_split {M : ℕ} (e : Fin M) {F : Cfg N M → ℝ}
    (hF : Integrable F (cfgHaar N M)) :
    ∫ x : Cfg N M, F x ∂cfgHaar N M =
      ∫ y : CompCfg N M {e}, ∫ w : SUN N, F (mergeCfg {e} (fun _ => w) y) ∂sunHaar N
      ∂compHaar N M {e} := by
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M => SUN N)
    (fun k => k ∈ ({e} : Finset (Fin M)))
  have hmp : MeasurePreserving eqv (cfgHaar N M) ((subHaar N M {e}).prod (compHaar N M {e})) := by
    unfold cfgHaar subHaar compHaar
    convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M => sunHaar N)
      (fun k => k ∈ ({e} : Finset (Fin M)))
  have h1 : ∫ x : Cfg N M, F x ∂cfgHaar N M =
      ∫ q : SubCfg N M {e} × CompCfg N M {e}, F (mergeCfg {e} q.1 q.2)
      ∂((subHaar N M {e}).prod (compHaar N M {e})) := by
    have hcomp := hmp.integral_comp' (g := fun q => F (eqv.symm q))
    have hsimp : (fun x => F (eqv.symm (eqv x))) = F := by
      funext x; rw [MeasurableEquiv.symm_apply_apply]
    rw [hsimp] at hcomp
    exact hcomp
  rw [h1]
  have hjoint : Integrable (fun q : SubCfg N M {e} × CompCfg N M {e} => F (mergeCfg {e} q.1 q.2))
      ((subHaar N M {e}).prod (compHaar N M {e})) := by
    have hinv : MeasurePreserving eqv.symm ((subHaar N M {e}).prod (compHaar N M {e})) (cfgHaar N M) :=
      hmp.symm
    exact hinv.integrable_comp_emb eqv.symm.measurableEmbedding |>.mpr hF
  rw [MeasureTheory.integral_prod_symm _ hjoint]
  congr 1; funext y
  let e1 : SubCfg N M {e} ≃ᵐ SUN N :=
    MeasurableEquiv.piUnique (fun _ : {k : Fin M // k ∈ ({e} : Finset (Fin M))} => SUN N)
  have hmp1 : MeasurePreserving e1 (subHaar N M {e}) (sunHaar N) := by
    unfold subHaar
    convert MeasureTheory.measurePreserving_piUnique (fun _ => sunHaar N)
  rw [← hmp1.integral_comp' (g := fun w : SUN N => F (mergeCfg {e} (fun _ => w) y))]
  congr 1; funext u
  have hu_eq : (fun _ : {k : Fin M // k ∈ ({e} : Finset (Fin M))} => e1 u) = u := by
    funext ⟨k, hk⟩
    have hke : k = e := Finset.mem_singleton.mp hk
    subst hke; rfl
  rw [hu_eq]

private theorem measurable_cap_trace {d : ℕ} (φ : Fin d → SUN N → ℂ)
    (hφ_cont : ∀ k, Continuous (φ k)) (r : ℝ) :
    Measurable (fun v : SUN N =>
      ∑ k : Fin d, ∫ w : SUN N, (matrixBall v r).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N) := by
  refine Finset.measurable_sum _ fun k _ => ?_
  have hsm : MeasurableSet {q : SUN N × SUN N | ‖q.2.val - q.1.val‖ < r} :=
    (isOpen_lt ((continuous_subtypeVal.comp continuous_snd).sub
      (continuous_subtypeVal.comp continuous_fst)).norm continuous_const).measurableSet
  have hcomp_m : Measurable (fun q : SUN N × SUN N =>
      {s : SUN N × SUN N | ‖s.2.val - s.1.val‖ < r}.indicator (fun s => ‖φ k s.2‖ ^ 2) q) :=
    (((hφ_cont k).comp continuous_snd).norm.pow 2).measurable.indicator hsm
  have hmeas_int : Measurable (fun v : SUN N =>
      ∫ w : SUN N, {s : SUN N × SUN N | ‖s.2.val - s.1.val‖ < r}.indicator
        (fun s => ‖φ k s.2‖ ^ 2) (v, w) ∂sunHaar N) :=
    (hcomp_m.stronglyMeasurable.integral_prod_right' (ν := sunHaar N)).measurable
  have heq : (fun v : SUN N =>
      ∫ w : SUN N, (matrixBall v r).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N) =
      fun v => ∫ w : SUN N, {s : SUN N × SUN N | ‖s.2.val - s.1.val‖ < r}.indicator
        (fun s => ‖φ k s.2‖ ^ 2) (v, w) ∂sunHaar N := by
    funext v
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : ‖w.val - v.val‖ < r <;> simp [matrixBall, hw]
  rw [heq]; exact hmeas_int

private theorem integrable_cap_coeff_sum {M d : ℕ} (e : Fin M) (c : CompCfg N M {e} → SUN N)
    (hc_cont : Continuous c) (r : ℝ) (inside : Bool)
    (φ : Fin d → SUN N → ℂ) (hφ_cont : ∀ k, Continuous (φ k))
    (ψ : Cfg N M → ℂ) (hψ_cont : Continuous ψ) :
    Integrable (fun y : CompCfg N M {e} =>
      ∑ k : Fin d, ‖∫ w : SUN N,
        (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ).indicator
          (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w ∂sunHaar N‖ ^ 2)
      (compHaar N M {e}) := by
  have hpair_meas : MeasurableSet {q : SUN N × CompCfg N M {e} | ‖q.1.val - (c q.2).val‖ < r} :=
    (isOpen_lt ((continuous_subtypeVal.comp continuous_fst).sub
      (continuous_subtypeVal.comp (hc_cont.comp continuous_snd))).norm continuous_const).measurableSet
  have hmerge_pair : Continuous (fun q : SUN N × CompCfg N M {e} => mergeCfg {e} (fun _ => q.1) q.2) :=
    (continuous_mergeCfg {e}).comp ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)
  refine integrable_finset_sum _ fun k _ => ?_
  let Sset : Set (SUN N × CompCfg N M {e}) :=
    if inside then {q | ‖q.1.val - (c q.2).val‖ < r} else {q | ‖q.1.val - (c q.2).val‖ < r}ᶜ
  have hSset_m : MeasurableSet Sset := by cases inside <;> simp [Sset, hpair_meas, hpair_meas.compl]
  have hjoint : Integrable (fun q : SUN N × CompCfg N M {e} =>
      Sset.indicator (fun s => star (φ k s.1) * ψ (mergeCfg {e} (fun _ => s.1) s.2)) q)
      ((sunHaar N).prod (compHaar N M {e})) :=
    (cintS (((hφ_cont k).comp continuous_fst).star.mul (hψ_cont.comp hmerge_pair))).indicator hSset_m
  have ha_meas : AEStronglyMeasurable (fun y : CompCfg N M {e} =>
      ∫ w : SUN N, (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ).indicator
        (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w ∂sunHaar N)
      (compHaar N M {e}) := by
    refine (hjoint.integral_prod_right).aestronglyMeasurable.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    cases inside <;> by_cases hw : ‖w.val - (c y).val‖ < r <;> simp [Sset, matrixBall, hw]
  obtain ⟨B1, hB1⟩ := isCompact_univ.exists_bound_of_continuousOn (hφ_cont k).continuousOn
  obtain ⟨B2, hB2⟩ := isCompact_univ.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine (integrable_const ((max B1 0 * max B2 0) ^ 2)).mono' (ha_meas.norm.pow 2)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hBy_m : MeasurableSet (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ) := by
    have hm : MeasurableSet (matrixBall (c y) r) :=
      (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    cases inside <;> simp [hm, hm.compl]
  have hbd : ‖∫ w : SUN N, (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ).indicator
      (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w ∂sunHaar N‖ ≤
      max B1 0 * max B2 0 := by
    calc
      _ ≤ ∫ w : SUN N, ‖(if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ).indicator
            (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w‖ ∂sunHaar N :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _w : SUN N, max B1 0 * max B2 0 ∂sunHaar N :=
        integral_mono (((cintS ((hφ_cont k).star.mul (hψ_cont.comp ((continuous_mergeCfg {e}).comp
          ((continuous_pi fun _ => continuous_id).prodMk continuous_const))))).indicator hBy_m).norm)
          (integrable_const _) (fun w => by
            by_cases hw : w ∈ (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ)
            · rw [Set.indicator_of_mem hw, norm_mul, norm_star]
              exact mul_le_mul ((hB1 w (mem_univ _)).trans (le_max_left _ _))
                ((hB2 _ (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
            · rw [Set.indicator_of_notMem hw, norm_zero]; positivity)
      _ = max B1 0 * max B2 0 := by simp [integral_const, probReal_univ]
  nlinarith [norm_nonneg (∫ w : SUN N, (if inside then matrixBall (c y) r else (matrixBall (c y) r)ᶜ).indicator
    (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w ∂sunHaar N)]

def singleLinkProjNormSq {M d : ℕ} (e : Fin M) (φ : Fin d → SUN N → ℂ) (ψ : Cfg N M → ℂ) : ℝ :=
  ∫ y : CompCfg N M {e},
    ∑ k : Fin d, ‖∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N‖ ^ 2
    ∂compHaar N M {e}

theorem concrete_single_link_rank_lower_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V M P d : ℕ} (G : GaugeLattice N V M P) (pid : Fin P) (idx : Fin 4)
        (e : Fin M) (_he : ((G.model.plaq pid).links idx).link = e)
        (_hno : G.src e ≠ G.dst e)
        (ψ : Cfg N M → ℂ) (_hψ_cont : Continuous ψ)
        (_hψ_inv : ∀ h x, ψ (gaugeAct G.src G.dst h x) = ψ x)
        (_hψ_norm : ∫ x, ‖ψ x‖ ^ 2 ∂cfgHaar N M = 1)
        (φ : Fin d → SUN N → ℂ) (_hφ_cont : ∀ k, Continuous (φ k))
        (_hφ_orth : ∀ k l, ∫ u : SUN N, star (φ k u) * φ l u ∂sunHaar N = if k = l then 1 else 0)
        (A g η δ : ℝ) (_hA : 0 < A) (_hg : 0 < g) (_hδ : 0 ≤ δ)
        (_hη_pos : 0 ≤ η) (_hη : Real.sqrt δ < η)
        (_hdef : ∫ x, (G.model.plaq pid).deficit x * ‖ψ x‖ ^ 2 ∂cfgHaar N M ≤
          δ * (A * g) ^ 2 / (2 * (N : ℝ)))
        (_hret : η ^ 2 ≤ singleLinkProjNormSq e φ ψ),
        c * (η - Real.sqrt δ) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := HardWall.single_link_rank_lower_bound N
  refine ⟨c, hc, ?_⟩
  intro V M P d G pid idx e he hno ψ hψ_cont hψ_inv hψ_norm φ hφ_cont hφ_orth
    A g η δ hA hg hδ hη_pos hη hdef hret
  apply hlb A g η δ hA hg hδ hη d
  let p := G.model.plaq pid
  let r : ℝ := A * g
  have hr : 0 < r := mul_pos hA hg
  let B : CompCfg N M {e} → Set (SUN N) := fun y => matrixBall (stapleCenter p idx e y) r
  have hB_meas (y : CompCfg N M {e}) : MeasurableSet (B y) :=
    (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
  let aIn : CompCfg N M {e} → Fin d → ℂ := fun y k =>
    ∫ w : SUN N, (B y).indicator (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w
      ∂sunHaar N
  let aOut : CompCfg N M {e} → Fin d → ℂ := fun y k =>
    ∫ w : SUN N, (B y)ᶜ.indicator (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w
      ∂sunHaar N
  have hsplit (y : CompCfg N M {e}) (k : Fin d) :
      (∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N) =
        aIn y k + aOut y k := by
    have hc_k : Continuous (fun w : SUN N => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) :=
      (hφ_cont k).star.mul (hψ_cont.comp ((continuous_mergeCfg {e}).comp
        ((continuous_pi fun _ => continuous_id).prodMk continuous_const)))
    have hadd : (fun w : SUN N => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) =
        fun w => (B y).indicator (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w +
          (B y)ᶜ.indicator (fun w => star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) w := by
      funext w; by_cases hw : w ∈ B y <;> simp [hw]
    conv_lhs => rw [hadd]
    exact integral_add ((cintS hc_k).indicator (hB_meas y)) ((cintS hc_k).indicator (hB_meas y).compl)
  let NIn : CompCfg N M {e} → ℝ := fun y => ∑ k : Fin d, ‖aIn y k‖ ^ 2
  let NOut : CompCfg N M {e} → ℝ := fun y => ∑ k : Fin d, ‖aOut y k‖ ^ 2
  let ψOut : CompCfg N M {e} → ℝ := fun y =>
    ∫ w : SUN N, (B y)ᶜ.indicator (fun w => ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) w ∂sunHaar N
  let Tcap : SUN N → ℝ := fun v =>
    ∑ k : Fin d, ∫ w : SUN N, (matrixBall v r).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N
  let mY : CompCfg N M {e} → ℝ := fun y =>
    ∫ w : SUN N, ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2 ∂sunHaar N
  have hnorm_k (k : Fin d) : ∫ w : SUN N, ‖φ k w‖ ^ 2 ∂sunHaar N = 1 := by
    have h0 := congrArg Complex.re (hφ_orth k k)
    simp only [↓reduceIte, Complex.one_re] at h0
    have hφk_int : Integrable (fun w : SUN N => star (φ k w) * φ k w) (sunHaar N) :=
      cintS ((hφ_cont k).star.mul (hφ_cont k))
    have hcomm := Complex.reCLM.integral_comp_comm hφk_int
    have h0' : ∫ w : SUN N, (star (φ k w) * φ k w).re ∂sunHaar N = 1 := by
      change Complex.reCLM (∫ w : SUN N, star (φ k w) * φ k w ∂sunHaar N) = 1 at h0
      simpa only [Complex.reCLM_apply] using hcomm.trans h0
    have hrew (w : SUN N) : (star (φ k w) * φ k w).re = ‖φ k w‖ ^ 2 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    simpa only [hrew] using h0'
  have hT_le (v : SUN N) : Tcap v ≤ (d : ℝ) := by
    have hm : MeasurableSet (matrixBall v r) :=
      (isOpen_lt (continuous_subtypeVal.sub continuous_const).norm continuous_const).measurableSet
    calc
      Tcap v ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
        have hi : Integrable (fun w : SUN N => (matrixBall v r).indicator (fun w => ‖φ k w‖ ^ 2) w) (sunHaar N) :=
          (cintS ((hφ_cont k).norm.pow 2)).indicator hm
        have hi2 : Integrable (fun w : SUN N => ‖φ k w‖ ^ 2) (sunHaar N) :=
          cintS ((hφ_cont k).norm.pow 2)
        have h1 := integral_mono hi hi2
          (fun w => by by_cases hw : w ∈ matrixBall v r <;> simp [hw])
        linarith [hnorm_k k]
      _ = (d : ℝ) := by simp
  have hm_cont : Continuous mY := by
    have hcp : Continuous (fun q : CompCfg N M {e} × SUN N =>
        ‖ψ (mergeCfg {e} (fun _ => q.2) q.1)‖ ^ 2) :=
      ((hψ_cont.comp ((continuous_mergeCfg {e}).comp
        ((continuous_pi fun _ => continuous_snd).prodMk continuous_fst))).norm.pow 2)
    rw [Metric.continuous_iff]
    intro y ε hε
    have huc : UniformContinuous (fun q : CompCfg N M {e} × SUN N =>
        ‖ψ (mergeCfg {e} (fun _ => q.2) q.1)‖ ^ 2) :=
      CompactSpace.uniformContinuous_of_continuous hcp
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ0, hδ0, hdist⟩ := huc (ε / 2) (by linarith)
    refine ⟨δ0, hδ0, fun y' hy' => ?_⟩
    rw [Real.dist_eq]
    have hi1 : Integrable (fun w : SUN N => ‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2) (sunHaar N) :=
      cintS (hcp.comp ((continuous_const (y := y')).prodMk continuous_id))
    have hi2 : Integrable (fun w : SUN N => ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) (sunHaar N) :=
      cintS (hcp.comp ((continuous_const (y := y)).prodMk continuous_id))
    change |∫ w, ‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 ∂sunHaar N -
      ∫ w, ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2 ∂sunHaar N| < ε
    rw [← integral_sub hi1 hi2]
    have hbd : ‖∫ w : SUN N, (‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 -
        ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) ∂sunHaar N‖ ≤ ε / 2 := by
      calc
        ‖∫ w : SUN N, (‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 -
            ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) ∂sunHaar N‖
            ≤ ∫ w : SUN N, ‖‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 -
                ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2‖ ∂sunHaar N :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _w : SUN N, (ε / 2) ∂sunHaar N := by
          apply integral_mono (hi1.sub hi2).norm (integrable_const _)
          intro w
          have hd : dist (y', w) (y, w) < δ0 := by
            rw [Prod.dist_eq, dist_self]; exact max_lt hy' hδ0
          have hlt := hdist hd
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt
        _ = ε / 2 := by simp [integral_const, probReal_univ]
    have hnorm : |∫ w : SUN N, (‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 -
        ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) ∂sunHaar N| =
        ‖∫ w : SUN N, (‖ψ (mergeCfg {e} (fun _ => w) y')‖ ^ 2 -
        ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) ∂sunHaar N‖ := rfl
    linarith
  have hNOut_le (y : CompCfg N M {e}) : NOut y ≤ ψOut y := by
    have hc_y : Continuous (fun w : SUN N => ψ (mergeCfg {e} (fun _ => w) y)) :=
      hψ_cont.comp ((continuous_mergeCfg {e}).comp
        ((continuous_pi fun _ => continuous_id).prodMk continuous_const))
    have hF2_eq : (fun w : SUN N =>
        ‖(B y)ᶜ.indicator (fun w => ψ (mergeCfg {e} (fun _ => w) y)) w‖ ^ 2) =
        (B y)ᶜ.indicator (fun w => ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) := by
      funext w; by_cases hw : w ∈ (B y)ᶜ <;> simp [hw]
    have hF2_int : Integrable (fun w : SUN N =>
        ‖(B y)ᶜ.indicator (fun w => ψ (mergeCfg {e} (fun _ => w) y)) w‖ ^ 2) (sunHaar N) := by
      rw [hF2_eq]; exact (cintS (hc_y.norm.pow 2)).indicator (hB_meas y).compl
    have hbes := bessel_sun_integral φ hφ_cont hφ_orth
      ((cintS hc_y).indicator (hB_meas y).compl) hF2_int
    have hrew1 (k : Fin d) :
        aOut y k = ∫ w : SUN N, star (φ k w) *
          (B y)ᶜ.indicator (fun w => ψ (mergeCfg {e} (fun _ => w) y)) w ∂sunHaar N := by
      dsimp only [aOut]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ (B y)ᶜ <;> simp [hw]
    dsimp [NOut, ψOut]
    simp_rw [hrew1]
    rw [← hF2_eq]
    exact hbes
  have hNIn_le (y : CompCfg N M {e}) : NIn y ≤ Tcap (stapleCenter p idx e y) * mY y := by
    have hterm (k : Fin d) :
        ‖aIn y k‖ ^ 2 ≤
          (∫ w : SUN N, (B y).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N) * mY y := by
      have hcψ : Continuous (fun w : SUN N => ψ (mergeCfg {e} (fun _ => w) y)) :=
        hψ_cont.comp ((continuous_mergeCfg {e}).comp
          ((continuous_pi fun _ => continuous_id).prodMk continuous_const))
      have hcs := cs_complex_integral_sq (μ := sunHaar N) (hB_meas y) (hφ_cont k).star hcψ
      simp only [Pi.star_apply, norm_star] at hcs
      have hsub_m : ∫ w : SUN N, (B y).indicator (fun w => ‖ψ (mergeCfg {e} (fun _ => w) y)‖ ^ 2) w
          ∂sunHaar N ≤ mY y :=
        integral_mono ((cintS (hcψ.norm.pow 2)).indicator (hB_meas y)) (cintS (hcψ.norm.pow 2))
          (fun w => by by_cases hw : w ∈ B y <;> simp [hw])
      have hnn1 : 0 ≤ ∫ w : SUN N, (B y).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N :=
        integral_nonneg fun w => by by_cases hw : w ∈ B y <;> simp [hw]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub_m hnn1)
    calc
      NIn y ≤ ∑ k : Fin d,
          (∫ w : SUN N, (B y).indicator (fun w => ‖φ k w‖ ^ 2) w ∂sunHaar N) * mY y :=
        Finset.sum_le_sum fun k _ => hterm k
      _ = Tcap (stapleCenter p idx e y) * mY y := by rw [← Finset.sum_mul]
  have hψOut_int : ∫ y : CompCfg N M {e}, ψOut y ∂compHaar N M {e} ≤ δ := by
    let Eout : Set (Cfg N M) := {x : Cfg N M | r ≤ ‖(p.hol x).val - 1‖}
    have hEout_meas : MeasurableSet Eout :=
      (isClosed_le continuous_const ((continuous_subtypeVal.comp (continuous_wordHol p.word)).sub
        continuous_const).norm).measurableSet
    have hcfg_eq : ∫ y : CompCfg N M {e}, ψOut y ∂compHaar N M {e} =
        ∫ x : Cfg N M, Eout.indicator (fun x => ‖ψ x‖ ^ 2) x ∂cfgHaar N M := by
      have hE_int : Integrable (fun x : Cfg N M => Eout.indicator (fun x => ‖ψ x‖ ^ 2) x) (cfgHaar N M) :=
        (cintS (hψ_cont.norm.pow 2)).indicator hEout_meas
      rw [integral_cfg_singleton_split e hE_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [ψOut]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      have hmem_iff : mergeCfg {e} (fun _ => w) y ∈ Eout ↔ w ∈ (B y)ᶜ := by
        change r ≤ ‖(p.hol (mergeCfg {e} (fun _ => w) y)).val - 1‖ ↔
          ¬‖w.val - (stapleCenter p idx e y).val‖ < r
        rw [plaquette_hol_dist_eq_stapleCenter p idx he w y, not_lt]
      by_cases hm : mergeCfg {e} (fun _ => w) y ∈ Eout
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_iff.mp hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem_iff.mpr hm)]
    rw [hcfg_eq]
    have hmarkov : ∀ x : Cfg N M,
        Eout.indicator (fun x => ‖ψ x‖ ^ 2) x ≤
          (2 * (N : ℝ) / r ^ 2) * (p.deficit x * ‖ψ x‖ ^ 2) := by
      intro x
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have h2 : 2 ≤ N := Fact.out; exact_mod_cast (by omega : 0 < N)
      by_cases hx : x ∈ Eout
      · rw [Set.indicator_of_mem hx]
        have hx' : r ≤ ‖(p.hol x).val - 1‖ := hx
        have hsq : r ^ 2 ≤ ‖(p.hol x).val - 1‖ ^ 2 := by nlinarith
        rw [identity_deficit] at hsq
        have h1 : 1 ≤ (2 * (N : ℝ) / r ^ 2) * p.deficit x := by
          unfold Plaquette.deficit
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ψ x‖)
        linarith
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (by positivity) (mul_nonneg (p.deficit_nonneg x) (sq_nonneg _))
    have hi_in : Integrable (fun x : Cfg N M => Eout.indicator (fun x => ‖ψ x‖ ^ 2) x) (cfgHaar N M) :=
      (cintS (μ := cfgHaar N M) (hψ_cont.norm.pow 2)).indicator hEout_meas
    have hi_rhs : Integrable (fun x : Cfg N M => (2 * (N : ℝ) / r ^ 2) * (p.deficit x * ‖ψ x‖ ^ 2)) (cfgHaar N M) :=
      (cintS (μ := cfgHaar N M) (p.continuous_deficit.mul (hψ_cont.norm.pow 2))).const_mul (2 * (N : ℝ) / r ^ 2)
    have hmono := integral_mono hi_in hi_rhs hmarkov
    rw [integral_const_mul] at hmono
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h2 : 2 ≤ N := Fact.out; exact_mod_cast (by omega : 0 < N)
    calc
      ∫ x, Eout.indicator (fun x => ‖ψ x‖ ^ 2) x ∂cfgHaar N M
          ≤ (2 * (N : ℝ) / r ^ 2) * ∫ x, p.deficit x * ‖ψ x‖ ^ 2 ∂cfgHaar N M := hmono
      _ ≤ (2 * (N : ℝ) / r ^ 2) * (δ * r ^ 2 / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hdef (by positivity)
      _ = δ := by field_simp [hNpos.ne', hr.ne']
  have hT_meas : Measurable Tcap := measurable_cap_trace φ hφ_cont r
  have hTcap_avg : ∫ y : CompCfg N M {e}, Tcap (stapleCenter p idx e y) * mY y ∂compHaar N M {e} =
      (d : ℝ) * (sunHaar N).real (matrixCap N r) := by
    have hm_inv (g0 : SUN N) (y : CompCfg N M {e}) :
        mY (compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g0) y) = mY y := by
      dsimp [mY]
      rw [← integral_mul_left_eq_self (μ := sunHaar N)
        (fun w => ‖ψ (mergeCfg {e} (fun _ => w)
          (compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g0) y))‖ ^ 2) g0]
      congr 1; funext w
      rw [← mergeCfg_singleVertexGauge G.src G.dst e hno g0 w y, hψ_inv]
    have hstep (g0 : SUN N) :
        ∫ y : CompCfg N M {e}, Tcap (stapleCenter p idx e y) * mY y ∂compHaar N M {e} =
          ∫ y : CompCfg N M {e}, Tcap (g0 * stapleCenter p idx e y) * mY y ∂compHaar N M {e} := by
      have hmp := measurePreserving_compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g0)
      have hcomp := hmp.integral_comp' (g := fun y => Tcap (stapleCenter p idx e y) * mY y)
      rw [← hcomp]
      congr 1; funext y
      change Tcap (stapleCenter p idx e
        (compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g0) y)) *
        mY (compGaugeActHomeo G.src G.dst e (singleVertexGauge (G.src e) g0) y) = _
      rw [stapleCenter_gaugeAct G pid idx he hno g0 y, hm_inv g0 y]
    have hT_int_pair : Integrable (fun q : SUN N × CompCfg N M {e} =>
        Tcap (q.1 * stapleCenter p idx e q.2) * mY q.2) ((sunHaar N).prod (compHaar N M {e})) := by
      have hmap_meas : Measurable (fun q : SUN N × CompCfg N M {e} =>
          q.1 * stapleCenter p idx e q.2) :=
        continuous_fst.measurable.mul ((continuous_stapleCenter p idx e).comp continuous_snd).measurable
      refine (cintS (hm_cont.comp continuous_snd)).const_mul (d : ℝ) |>.mono'
        ((hT_meas.comp hmap_meas).aestronglyMeasurable.mul (hm_cont.comp continuous_snd).aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [norm_mul]
      have hm_nn : 0 ≤ mY q.2 := integral_nonneg fun _ => sq_nonneg _
      have hT_nn : 0 ≤ Tcap (q.1 * stapleCenter p idx e q.2) :=
        Finset.sum_nonneg fun k _ => integral_nonneg fun w => by
          by_cases hw : w ∈ matrixBall (q.1 * stapleCenter p idx e q.2) r <;> simp [hw]
      rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg hm_nn]
      exact mul_le_mul_of_nonneg_right (hT_le _) hm_nn
    have havg : ∫ y : CompCfg N M {e}, Tcap (stapleCenter p idx e y) * mY y ∂compHaar N M {e} =
        ∫ g0 : SUN N, ∫ y : CompCfg N M {e},
          Tcap (g0 * stapleCenter p idx e y) * mY y ∂compHaar N M {e} ∂sunHaar N := by
      simp_rw [← hstep]
      simp [integral_const, probReal_univ]
    rw [havg, integral_integral_swap hT_int_pair]
    have hinner (y : CompCfg N M {e}) :
        ∫ g0 : SUN N, Tcap (g0 * stapleCenter p idx e y) * mY y ∂sunHaar N =
          ((d : ℝ) * (sunHaar N).real (matrixCap N r)) * mY y := by
      rw [integral_mul_const, integral_mul_right_eq_self (μ := sunHaar N) Tcap (stapleCenter p idx e y)]
      rw [haar_cap_rank_average φ hφ_cont hnorm_k r]
    simp_rw [hinner, integral_const_mul]
    have hm_int : ∫ y : CompCfg N M {e}, mY y ∂compHaar N M {e} = 1 := by
      rw [← hψ_norm]
      exact (integral_cfg_singleton_split e (cintS (hψ_cont.norm.pow 2))).symm
    rw [hm_int, mul_one]
  have hNIn_int : Integrable NIn (compHaar N M {e}) := by
    simpa [NIn, aIn, B] using integrable_cap_coeff_sum e (stapleCenter p idx e)
      (continuous_stapleCenter p idx e) r true φ hφ_cont ψ hψ_cont
  have hNOut_int : Integrable NOut (compHaar N M {e}) := by
    simpa [NOut, aOut, B] using integrable_cap_coeff_sum e (stapleCenter p idx e)
      (continuous_stapleCenter p idx e) r false φ hφ_cont ψ hψ_cont
  have hNIn_int_le : ∫ y : CompCfg N M {e}, NIn y ∂compHaar N M {e} ≤
      (d : ℝ) * (sunHaar N).real (matrixCap N r) := by
    rw [← hTcap_avg]
    have hRHS_int : Integrable (fun y => Tcap (stapleCenter p idx e y) * mY y) (compHaar N M {e}) := by
      refine ((cintS hm_cont).const_mul (d : ℝ)).mono'
        ((hT_meas.comp (continuous_stapleCenter p idx e).measurable).aestronglyMeasurable.mul
          hm_cont.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      have hm_nn : 0 ≤ mY y := integral_nonneg fun _ => sq_nonneg _
      have hT_nn : 0 ≤ Tcap (stapleCenter p idx e y) :=
        Finset.sum_nonneg fun k _ => integral_nonneg fun w => by
          by_cases hw : w ∈ B y <;> simp [B, hw]
      rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg hm_nn]
      exact mul_le_mul_of_nonneg_right (hT_le _) hm_nn
    exact integral_mono hNIn_int hRHS_int hNIn_le
  have hNOut_int_le : ∫ y : CompCfg N M {e}, NOut y ∂compHaar N M {e} ≤ δ := by
    have hpair_meas : MeasurableSet {q : SUN N × CompCfg N M {e} |
        ‖q.1.val - (stapleCenter p idx e q.2).val‖ < r} :=
      (isOpen_lt ((continuous_subtypeVal.comp continuous_fst).sub
        (continuous_subtypeVal.comp ((continuous_stapleCenter p idx e).comp continuous_snd))).norm
        continuous_const).measurableSet
    have hmerge_pair : Continuous (fun q : SUN N × CompCfg N M {e} =>
        mergeCfg {e} (fun _ => q.1) q.2) :=
      (continuous_mergeCfg {e}).comp ((continuous_pi fun _ => continuous_fst).prodMk continuous_snd)
    have hψOut_int' : Integrable ψOut (compHaar N M {e}) := by
      have hjoint : Integrable (fun q : SUN N × CompCfg N M {e} =>
          {s : SUN N × CompCfg N M {e} | ‖s.1.val - (stapleCenter p idx e s.2).val‖ < r}ᶜ.indicator
            (fun s => ‖ψ (mergeCfg {e} (fun _ => s.1) s.2)‖ ^ 2) q)
          ((sunHaar N).prod (compHaar N M {e})) :=
        (cintS ((hψ_cont.comp hmerge_pair).norm.pow 2)).indicator hpair_meas.compl
      refine (hjoint.integral_prod_right).congr (Eventually.of_forall fun y => ?_)
      dsimp only [ψOut]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : ‖w.val - (stapleCenter p idx e y).val‖ < r <;> simp [B, matrixBall, hw]
    exact (integral_mono hNOut_int hψOut_int' hNOut_le).trans hψOut_int
  have hmink : ∀ t : ℝ, 0 < t →
      singleLinkProjNormSq e φ ψ ≤
        (1 + t) * (∫ y, NIn y ∂compHaar N M {e}) +
        (1 + t⁻¹) * (∫ y, NOut y ∂compHaar N M {e}) := by
    intro t ht
    have hpt (y : CompCfg N M {e}) :
        ∑ k : Fin d, ‖∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N‖ ^ 2 ≤
          (1 + t) * NIn y + (1 + t⁻¹) * NOut y := by
      dsimp [NIn, NOut]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro k _
      change ‖∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N‖ ^ 2 ≤ _
      rw [hsplit y k]
      have htri : ‖aIn y k + aOut y k‖ ≤ ‖aIn y k‖ + ‖aOut y k‖ := norm_add_le _ _
      have hsq : ‖aIn y k + aOut y k‖ ^ 2 ≤ (‖aIn y k‖ + ‖aOut y k‖) ^ 2 := by
        nlinarith [norm_nonneg (aIn y k + aOut y k)]
      have ham : 2 * ‖aIn y k‖ * ‖aOut y k‖ ≤ t * ‖aIn y k‖ ^ 2 + t⁻¹ * ‖aOut y k‖ ^ 2 := by
        have h0 : 0 ≤ (Real.sqrt t * ‖aIn y k‖ - (Real.sqrt t)⁻¹ * ‖aOut y k‖) ^ 2 := sq_nonneg _
        have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hsqti : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsqt]
        have hmul : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
        have hexp : (Real.sqrt t * ‖aIn y k‖ - (Real.sqrt t)⁻¹ * ‖aOut y k‖) ^ 2 =
            t * ‖aIn y k‖ ^ 2 + t⁻¹ * ‖aOut y k‖ ^ 2 - 2 * ‖aIn y k‖ * ‖aOut y k‖ := by
          calc
            (Real.sqrt t * ‖aIn y k‖ - (Real.sqrt t)⁻¹ * ‖aOut y k‖) ^ 2
                = Real.sqrt t ^ 2 * ‖aIn y k‖ ^ 2 + ((Real.sqrt t)⁻¹) ^ 2 * ‖aOut y k‖ ^ 2 -
                  2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * ‖aIn y k‖ * ‖aOut y k‖ := by ring
            _ = t * ‖aIn y k‖ ^ 2 + t⁻¹ * ‖aOut y k‖ ^ 2 - 2 * ‖aIn y k‖ * ‖aOut y k‖ := by
              rw [hsqt, hsqti, hmul, mul_one]
        linarith
      nlinarith
    have hL_int : Integrable (fun y : CompCfg N M {e} =>
        ∑ k : Fin d, ‖∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N‖ ^ 2)
        (compHaar N M {e}) := by
      refine integrable_finset_sum _ fun k _ => ?_
      have hc : Continuous (fun y : CompCfg N M {e} =>
          ∫ w : SUN N, star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y) ∂sunHaar N) := by
        have hcp : Continuous (fun q : CompCfg N M {e} × SUN N =>
            star (φ k q.2) * ψ (mergeCfg {e} (fun _ => q.2) q.1)) :=
          ((hφ_cont k).comp continuous_snd).star.mul (hψ_cont.comp ((continuous_mergeCfg {e}).comp
            ((continuous_pi fun _ => continuous_snd).prodMk continuous_fst)))
        rw [Metric.continuous_iff]
        intro y ε hε
        have huc : UniformContinuous (fun q : CompCfg N M {e} × SUN N =>
            star (φ k q.2) * ψ (mergeCfg {e} (fun _ => q.2) q.1)) :=
          CompactSpace.uniformContinuous_of_continuous hcp
        rw [Metric.uniformContinuous_iff] at huc
        obtain ⟨δ0, hδ0, hdist⟩ := huc (ε / 2) (by linarith)
        refine ⟨δ0, hδ0, fun y' hy' => ?_⟩
        rw [dist_eq_norm]
        have hi1 : Integrable (fun w : SUN N =>
            star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y')) (sunHaar N) :=
          cintS (hcp.comp ((continuous_const (y := y')).prodMk continuous_id))
        have hi2 : Integrable (fun w : SUN N =>
            star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) (sunHaar N) :=
          cintS (hcp.comp ((continuous_const (y := y)).prodMk continuous_id))
        rw [← integral_sub hi1 hi2]
        have hbd : ‖∫ w : SUN N, (star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y') -
            star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) ∂sunHaar N‖ ≤ ε / 2 := by
          calc
            ‖∫ w : SUN N, (star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y') -
                star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)) ∂sunHaar N‖
                ≤ ∫ w : SUN N, ‖star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y') -
                    star (φ k w) * ψ (mergeCfg {e} (fun _ => w) y)‖ ∂sunHaar N :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ _w : SUN N, (ε / 2) ∂sunHaar N := by
              apply integral_mono (hi1.sub hi2).norm (integrable_const _)
              intro w
              have hd : dist (y', w) (y, w) < δ0 := by
                rw [Prod.dist_eq, dist_self]; exact max_lt hy' hδ0
              have hlt := hdist hd
              rw [dist_eq_norm] at hlt
              exact le_of_lt hlt
            _ = ε / 2 := by simp [integral_const, probReal_univ]
        linarith
      exact cintS (hc.norm.pow 2)
    have hR1 : Integrable (fun y => (1 + t) * NIn y) (compHaar N M {e}) := hNIn_int.const_mul (1 + t)
    have hR2 : Integrable (fun y => (1 + t⁻¹) * NOut y) (compHaar N M {e}) := hNOut_int.const_mul (1 + t⁻¹)
    have hR : Integrable (fun y => (1 + t) * NIn y + (1 + t⁻¹) * NOut y) (compHaar N M {e}) :=
      hR1.add hR2
    have hmono := integral_mono hL_int hR hpt
    rw [integral_add hR1 hR2, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  set Iin := ∫ y, NIn y ∂compHaar N M {e}
  set Iout := ∫ y, NOut y ∂compHaar N M {e}
  have hIin_nn : 0 ≤ Iin := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIout_nn : 0 ≤ Iout := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hη_gt0 : 0 < η := lt_of_le_of_lt (Real.sqrt_nonneg δ) hη
  have hI_tri : η ≤ Real.sqrt Iin + Real.sqrt Iout := by
    by_cases h1 : Iin = 0
    · by_cases h2 : Iout = 0
      · have h0 := hmink 1 zero_lt_one
        rw [h1, h2] at h0
        have hsq_pos : 0 < η ^ 2 := by positivity
        linarith
      · have h2p : 0 < Iout := lt_of_le_of_ne hIout_nn (Ne.symm h2)
        have hle_out : η ^ 2 ≤ Iout := by
          by_contra hgt; push Not at hgt
          let t : ℝ := 2 * Iout / (η ^ 2 - Iout)
          have ht : 0 < t := div_pos (by positivity) (by linarith)
          have hm := hmink t ht
          rw [h1, mul_zero, zero_add] at hm
          have hcalc : (1 + t⁻¹) * Iout = Iout + (η ^ 2 - Iout) / 2 := by
            dsimp [t]; field_simp [h2p.ne', (show η ^ 2 - Iout ≠ 0 by linarith)]
          linarith
        rw [h1, Real.sqrt_zero, zero_add]
        have hsq : Real.sqrt (η ^ 2) ≤ Real.sqrt Iout := Real.sqrt_le_sqrt hle_out
        rwa [Real.sqrt_sq hη_pos] at hsq
    · have h1p : 0 < Iin := lt_of_le_of_ne hIin_nn (Ne.symm h1)
      by_cases h2 : Iout = 0
      · have hle_in : η ^ 2 ≤ Iin := by
          by_contra hgt; push Not at hgt
          let t : ℝ := (η ^ 2 - Iin) / (2 * Iin)
          have ht : 0 < t := div_pos (by linarith) (by positivity)
          have hm := hmink t ht
          rw [h2, mul_zero, add_zero] at hm
          have hcalc : (1 + t) * Iin = Iin + (η ^ 2 - Iin) / 2 := by
            dsimp [t]; field_simp [h1p.ne']
          linarith
        rw [h2, Real.sqrt_zero, add_zero]
        have hsq : Real.sqrt (η ^ 2) ≤ Real.sqrt Iin := Real.sqrt_le_sqrt hle_in
        rwa [Real.sqrt_sq hη_pos] at hsq
      · have h2p : 0 < Iout := lt_of_le_of_ne hIout_nn (Ne.symm h2)
        set s1 : ℝ := Real.sqrt Iin
        set s2 : ℝ := Real.sqrt Iout
        have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr h1p
        have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr h2p
        let t : ℝ := s2 / s1
        have ht : 0 < t := div_pos hs2_pos hs1_pos
        have hm := hmink t ht
        have hcalc : (1 + t) * Iin + (1 + t⁻¹) * Iout = (s1 + s2) ^ 2 := by
          have hs1 : s1 * s1 = Iin := Real.mul_self_sqrt hIin_nn
          have hs2 : s2 * s2 = Iout := Real.mul_self_sqrt hIout_nn
          have h1t : t * Iin = s2 * s1 := by
            dsimp [t]; rw [← hs1]; field_simp [hs1_pos.ne']
          have h2t : t⁻¹ * Iout = s1 * s2 := by
            dsimp [t]; rw [← hs2]; field_simp [hs2_pos.ne']
          rw [add_mul, one_mul, add_mul, one_mul, h1t, h2t, ← hs1, ← hs2]
          ring
        rw [hcalc] at hm
        have hsq : η ^ 2 ≤ (s1 + s2) ^ 2 := hret.trans hm
        have hsr := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq hη_pos, Real.sqrt_sq (by positivity)] at hsr
        exact hsr
  have hsqrt_out : Real.sqrt Iout ≤ Real.sqrt δ := Real.sqrt_le_sqrt hNOut_int_le
  have hdiff_le : η - Real.sqrt δ ≤ Real.sqrt Iin := by linarith
  have hsq_le : (η - Real.sqrt δ) ^ 2 ≤ Iin := by
    have h1 := mul_le_mul hdiff_le hdiff_le (by linarith) (Real.sqrt_nonneg Iin)
    rw [Real.mul_self_sqrt hIin_nn] at h1
    simpa [sq] using h1
  exact hsq_le.trans hNIn_int_le

theorem concrete_energy_window_rank_lower_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V M P d : ℕ} (G : GaugeLattice N V M P) (pid : Fin P) (idx : Fin 4)
        (e : Fin M) (_he : ((G.model.plaq pid).links idx).link = e)
        (_hno : G.src e ≠ G.dst e)
        (ψ : ComplexMultiState N M)
        (_hψ_inv : ∀ h x, ψ.re.wave (gaugeAct G.src G.dst h x) = ψ.re.wave x ∧
          ψ.im.wave (gaugeAct G.src G.dst h x) = ψ.im.wave x)
        (_hψ_mass : complexMultiMass ψ = 1)
        (φ : Fin d → SUN N → ℂ) (_hφ_cont : ∀ k, Continuous (φ k))
        (_hφ_orth : ∀ k l, ∫ u : SUN N, star (φ k u) * φ l u ∂sunHaar N = if k = l then 1 else 0)
        (A g η Ewin : ℝ) (_hA : 0 < A) (_hg : 0 < g) (_hE : 0 ≤ Ewin)
        (_hη_pos : 0 ≤ η) (_hη : Real.sqrt (2 * (N : ℝ) * Ewin / A ^ 2) < η)
        (_hwin : complexMultiEnergy G.model (g ^ 2) (g ^ 2)⁻¹ ψ ≤ Ewin)
        (_hret : η ^ 2 ≤ singleLinkProjNormSq e φ (fun x => ⟨ψ.re.wave x, ψ.im.wave x⟩)),
        c * (η - Real.sqrt (2 * (N : ℝ) * Ewin / A ^ 2)) ^ 2 * (A * g)⁻¹ ^ (N ^ 2 - 1) ≤ (d : ℝ) := by
  obtain ⟨c, hc, hlb⟩ := concrete_single_link_rank_lower_bound N
  refine ⟨c, hc, ?_⟩
  intro V M P d G pid idx e he hno ψ hψ_inv hψ_mass φ hφ_cont hφ_orth
    A g η Ewin hA hg hE hη_pos hη hwin hret
  let ψC : Cfg N M → ℂ := fun x => ⟨ψ.re.wave x, ψ.im.wave x⟩
  have hψC_cont : Continuous ψC := by
    have hc1 : Continuous (fun x : Cfg N M => (ψ.re.wave x : ℂ) + (ψ.im.wave x : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ψ.re.cont).add
        ((Complex.continuous_ofReal.comp ψ.im.cont).mul (continuous_const (y := Complex.I)))
    refine hc1.congr fun x => ?_
    apply Complex.ext <;> simp [ψC]
  have hψC_inv : ∀ h x, ψC (gaugeAct G.src G.dst h x) = ψC x := fun h x => by
    apply Complex.ext
    · exact (hψ_inv h x).1
    · exact (hψ_inv h x).2
  have hnorm_sq (x : Cfg N M) : ‖ψC x‖ ^ 2 = ψ.re.wave x ^ 2 + ψ.im.wave x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [ψC, sq]
  have hψC_norm : ∫ x, ‖ψC x‖ ^ 2 ∂cfgHaar N M = 1 := by
    simp_rw [hnorm_sq]
    have hre : Integrable (fun x : Cfg N M => ψ.re.wave x ^ 2) (cfgHaar N M) := cintS (ψ.re.cont.pow 2)
    have him : Integrable (fun x : Cfg N M => ψ.im.wave x ^ 2) (cfgHaar N M) := cintS (ψ.im.cont.pow 2)
    rw [integral_add hre him]
    exact hψ_mass
  have hpot_le : (g ^ 2)⁻¹ * (∫ x, G.model.potential x * ‖ψC x‖ ^ 2 ∂cfgHaar N M) ≤ Ewin := by
    have hkin_nn : 0 ≤ g ^ 2 * totalKin ψ.re + g ^ 2 * totalKin ψ.im := by
      have hk1 : 0 ≤ totalKin ψ.re := Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hk2 : 0 ≤ totalKin ψ.im := Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    have hpot_eq : ∫ x, G.model.potential x * ‖ψC x‖ ^ 2 ∂cfgHaar N M =
        (∫ x, G.model.potential x * ψ.re.wave x ^ 2 ∂cfgHaar N M) +
        (∫ x, G.model.potential x * ψ.im.wave x ^ 2 ∂cfgHaar N M) := by
      simp_rw [hnorm_sq, mul_add]
      exact integral_add (cintS (G.model.continuous_potential.mul (ψ.re.cont.pow 2)))
        (cintS (G.model.continuous_potential.mul (ψ.im.cont.pow 2)))
    unfold complexMultiEnergy multiEnergy at hwin
    rw [hpot_eq]
    linarith
  have hdef_le : ∫ x, (G.model.plaq pid).deficit x * ‖ψC x‖ ^ 2 ∂cfgHaar N M ≤
      (2 * (N : ℝ) * Ewin / A ^ 2) * (A * g) ^ 2 / (2 * (N : ℝ)) := by
    have hsingle : ∫ x, (G.model.plaq pid).deficit x * ‖ψC x‖ ^ 2 ∂cfgHaar N M ≤
        ∫ x, G.model.potential x * ‖ψC x‖ ^ 2 ∂cfgHaar N M := by
      refine integral_mono
        (cintS ((G.model.plaq pid).continuous_deficit.mul (hψC_cont.norm.pow 2)))
        (cintS (G.model.continuous_potential.mul (hψC_cont.norm.pow 2))) (fun x => ?_)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Finset.single_le_sum (f := fun q : Fin P => (G.model.plaq q).deficit x)
        (fun q _ => (G.model.plaq q).deficit_nonneg x) (Finset.mem_univ pid)
    have hg2 : ∫ x, G.model.potential x * ‖ψC x‖ ^ 2 ∂cfgHaar N M ≤ g ^ 2 * Ewin := by
      have hm := mul_le_mul_of_nonneg_left hpot_le (sq_nonneg g)
      have hinv : g ^ 2 * (g ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      rw [← mul_assoc, hinv, one_mul] at hm
      exact hm
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h2 : 2 ≤ N := Fact.out; exact_mod_cast (by omega : 0 < N)
    have hsimp : (2 * (N : ℝ) * Ewin / A ^ 2) * (A * g) ^ 2 / (2 * (N : ℝ)) = g ^ 2 * Ewin := by
      field_simp [hNpos.ne', hA.ne']
    rw [hsimp]
    exact hsingle.trans hg2
  exact hlb G pid idx e he hno ψC hψC_cont hψC_inv hψC_norm φ hφ_cont hφ_orth
    A g η (2 * (N : ℝ) * Ewin / A ^ 2) hA hg (by positivity) hη_pos hη hdef_le hret

end ConcreteSingleLinkLowerBound

end Digitization.CoreEquivalence
