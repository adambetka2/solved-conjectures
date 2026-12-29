module

public import Digitization.MultiLinkForm
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open Digitization.MultiLinkForm

namespace Digitization.GaugeGround

variable {N : ℕ} [Fact (2 ≤ N)]

private theorem cint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

abbrev GaugeCfg (N V : ℕ) := Fin V → SUN N

def gaugeHaar (N V : ℕ) : Measure (GaugeCfg N V) := Measure.pi (fun _ => sunHaar N)

instance (N V : ℕ) : IsProbabilityMeasure (gaugeHaar N V) := by
  unfold gaugeHaar; infer_instance

def gaugeAct {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V) (x : Cfg N M) : Cfg N M :=
  fun e => h (src e) * x e * (h (dst e))⁻¹

theorem gaugeAct_mul {V M : ℕ} (src dst : Fin M → Fin V) (h k : GaugeCfg N V) (x : Cfg N M) :
    gaugeAct src dst h (gaugeAct src dst k x) = gaugeAct src dst (fun v => h v * k v) x := by
  funext e
  simp only [gaugeAct, mul_inv_rev, mul_assoc]

theorem continuous_gaugeAct {V M : ℕ} (src dst : Fin M → Fin V) :
    Continuous (fun p : GaugeCfg N V × Cfg N M => gaugeAct src dst p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold gaugeAct
  exact (((continuous_apply (src e)).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (dst e)).comp continuous_fst).inv)

theorem measurePreserving_gaugeAct {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V) :
    MeasurePreserving (gaugeAct src dst h) (cfgHaar N M) (cfgHaar N M) := by
  have h1 : ∀ e : Fin M, MeasurePreserving (fun u : SUN N => h (src e) * u * (h (dst e))⁻¹)
      (sunHaar N) (sunHaar N) := by
    intro e
    have hL : MeasurePreserving (fun u : SUN N => h (src e) * u) (sunHaar N) (sunHaar N) :=
      measurePreserving_mul_left (sunHaar N) (h (src e))
    have hR : MeasurePreserving (fun u : SUN N => u * (h (dst e))⁻¹) (sunHaar N) (sunHaar N) :=
      measurePreserving_mul_right (sunHaar N) (h (dst e))⁻¹
    exact hR.comp hL
  exact MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N) h1

theorem integral_gaugeAct_eq_self {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V)
    (F : Cfg N M → ℝ) :
    ∫ x, F (gaugeAct src dst h x) ∂cfgHaar N M = ∫ x, F x ∂cfgHaar N M := by
  let eqv : Cfg N M ≃ᵐ Cfg N M :=
    (Homeomorph.piCongrRight fun e =>
      (Homeomorph.mulLeft (h (src e))).trans (Homeomorph.mulRight (h (dst e))⁻¹)).toMeasurableEquiv
  have hmp : MeasurePreserving eqv (cfgHaar N M) (cfgHaar N M) :=
    measurePreserving_gaugeAct src dst h
  exact hmp.integral_comp' F

theorem integral_gaugeMul_right_eq_self {V : ℕ} (k : GaugeCfg N V) (F : GaugeCfg N V → ℝ) :
    ∫ h, F (fun v => h v * k v) ∂gaugeHaar N V = ∫ h, F h ∂gaugeHaar N V := by
  let eqv : GaugeCfg N V ≃ᵐ GaugeCfg N V :=
    (Homeomorph.piCongrRight fun v => Homeomorph.mulRight (k v)).toMeasurableEquiv
  have hmp : MeasurePreserving eqv (gaugeHaar N V) (gaugeHaar N V) :=
    MeasureTheory.measurePreserving_pi (fun _ => sunHaar N) (fun _ => sunHaar N)
      (fun v => measurePreserving_mul_right (sunHaar N) (k v))
  exact hmp.integral_comp' F

def signedSrc {V M : ℕ} (src dst : Fin M → Fin V) (s : SignedLink M) : Fin V :=
  if s.inverse then dst s.link else src s.link

def signedDst {V M : ℕ} (src dst : Fin M → Fin V) (s : SignedLink M) : Fin V :=
  if s.inverse then src s.link else dst s.link

theorem signedLink_eval_gaugeAct {V M : ℕ} (src dst : Fin M → Fin V) (s : SignedLink M)
    (h : GaugeCfg N V) (x : Cfg N M) :
    s.eval (gaugeAct src dst h x) =
      h (signedSrc src dst s) * s.eval x * (h (signedDst src dst s))⁻¹ := by
  cases hs : s.inverse
  · simp [SignedLink.eval, signedSrc, signedDst, gaugeAct, hs]
  · simp [SignedLink.eval, signedSrc, signedDst, gaugeAct, hs, mul_inv_rev, mul_assoc]

structure GaugeLattice (N V M P : ℕ) where
  model : PlaquetteModel N M P
  src : Fin M → Fin V
  dst : Fin M → Fin V
  closed01 : ∀ p : Fin P,
    signedDst src dst ((model.plaq p).links 0) = signedSrc src dst ((model.plaq p).links 1)
  closed12 : ∀ p : Fin P,
    signedDst src dst ((model.plaq p).links 1) = signedSrc src dst ((model.plaq p).links 2)
  closed23 : ∀ p : Fin P,
    signedDst src dst ((model.plaq p).links 2) = signedSrc src dst ((model.plaq p).links 3)
  closed30 : ∀ p : Fin P,
    signedDst src dst ((model.plaq p).links 3) = signedSrc src dst ((model.plaq p).links 0)

theorem GaugeLattice.plaq_hol_gaugeAct {V M P : ℕ} (G : GaugeLattice N V M P) (p : Fin P)
    (h : GaugeCfg N V) (x : Cfg N M) :
    (G.model.plaq p).hol (gaugeAct G.src G.dst h x) =
      h (signedSrc G.src G.dst ((G.model.plaq p).links 0)) *
        (G.model.plaq p).hol x *
        (h (signedSrc G.src G.dst ((G.model.plaq p).links 0)))⁻¹ := by
  rw [Plaquette.hol_eq, Plaquette.hol_eq]
  simp only [signedLink_eval_gaugeAct, G.closed01 p, G.closed12 p, G.closed23 p, G.closed30 p]
  group

theorem GaugeLattice.potential_gaugeAct {V M P : ℕ} (G : GaugeLattice N V M P)
    (h : GaugeCfg N V) (x : Cfg N M) :
    G.model.potential (gaugeAct G.src G.dst h x) = G.model.potential x := by
  unfold PlaquetteModel.potential Plaquette.deficit
  apply Finset.sum_congr rfl
  intro p _
  rw [G.plaq_hol_gaugeAct p h x, normTrace_mul_comm (_ * _), ← mul_assoc, inv_mul_cancel, one_mul]

def sunToUnitary (g : SUN N) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨g.val, g.property.1⟩

theorem lieFlow_conj (g : SUN N) (X : sunLieAlgebra N) (t : ℝ) :
    g * lieFlow X t * g⁻¹ = lieFlow (lieConj (sunToUnitary g) X) t := by
  apply Subtype.ext
  change g.val * NormedSpace.exp (t • X.val) * g.valᴴ =
    NormedSpace.exp (t • (g.val * X.val * g.valᴴ))
  have hgu : IsUnit g.val := Unitary.isUnit_coe (U := sunToUnitary g)
  have hinv : g.val⁻¹ = g.valᴴ := Matrix.inv_eq_right_inv (unitary_eq g)
  rw [← hinv, ← Matrix.exp_conj _ _ hgu]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul]

structure SmoothCoreState (N M : ℕ) extends MultiLinkState N M where
  lie_deriv : ∀ (e : Fin M) (X : sunLieAlgebra N) (x : Cfg N M),
    HasDerivAt (fun t : ℝ => wave (Function.update x e (lieFlow X t * x e)))
      (∑ i : Axis N, inner ℝ (sunLieBasis N i) X * grad e i x) 0

def SmoothCoreState.constant (N M : ℕ) : SmoothCoreState N M where
  toMultiLinkState := MultiLinkState.constant N M
  lie_deriv := fun _ _ _ => by simp [MultiLinkState.constant, hasDerivAt_const]

def IsGaugeInvariant {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M) : Prop :=
  ∀ (h : GaugeCfg N V) (x : Cfg N M), f.wave (gaugeAct src dst h x) = f.wave x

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

private theorem lie_inner_smul_right (x y : sunLieAlgebra N) (r : ℝ) :
    inner ℝ x (r • y) = r * inner ℝ x y := by
  change (x.valᴴ * (r • y.val)).trace.re = r * (x.valᴴ * y.val).trace.re
  rw [Matrix.mul_smul, Matrix.trace_smul]
  simp

def gaugeAvgSq {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M) (ε : ℝ)
    (x : Cfg N M) : ℝ :=
  ε ^ 2 + ∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) ^ 2 ∂gaugeHaar N V

def gaugeAvgWave {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M) (ε : ℝ)
    (x : Cfg N M) : ℝ :=
  Real.sqrt (gaugeAvgSq src dst f ε x)

def gaugeAvgDir {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    (e : Fin M) (X : sunLieAlgebra N) (h : GaugeCfg N V) (x : Cfg N M) : ℝ :=
  ∑ j : Axis N,
    inner ℝ (sunLieBasis N j) (lieConj (sunToUnitary (h (src e))) X) *
      f.grad e j (gaugeAct src dst h x)

def gaugeAvgGrad {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M) (ε : ℝ)
    (e : Fin M) (i : Axis N) (x : Cfg N M) : ℝ :=
  (∫ h : GaugeCfg N V,
      f.wave (gaugeAct src dst h x) * gaugeAvgDir src dst f e (sunLieBasis N i) h x
      ∂gaugeHaar N V) / gaugeAvgWave src dst f ε x

private theorem continuous_gaugeAvgDir {V M : ℕ} (src dst : Fin M → Fin V)
    (f : SmoothCoreState N M) (e : Fin M) (X : sunLieAlgebra N) :
    Continuous (fun p : GaugeCfg N V × Cfg N M => gaugeAvgDir src dst f e X p.1 p.2) := by
  unfold gaugeAvgDir
  refine continuous_finset_sum _ fun j _ => ?_
  have hc1 : Continuous (fun p : GaugeCfg N V × Cfg N M =>
      inner ℝ (sunLieBasis N j) (lieConj (sunToUnitary (p.1 (src e))) X)) := by
    have hmat : Continuous (fun p : GaugeCfg N V × Cfg N M =>
        ((sunLieBasis N j).valᴴ * ((p.1 (src e)).val * X.val * (p.1 (src e)).valᴴ)).trace.re) := by
      have hg : Continuous (fun p : GaugeCfg N V × Cfg N M => (p.1 (src e)).val) :=
        continuous_subtypeVal.comp ((continuous_apply (src e)).comp continuous_fst)
      exact (traceRealCLM N).continuous.comp
        (continuous_const.matrix_mul ((hg.matrix_mul continuous_const).matrix_mul
          hg.matrix_conjTranspose))
    exact hmat
  have hc2 := Continuous.comp (f.grad_cont e j) (continuous_gaugeAct src dst)
  exact hc1.mul hc2

theorem continuous_gaugeAvgSq {V M : ℕ} (src dst : Fin M → Fin V)
    (f : SmoothCoreState N M) (ε : ℝ) : Continuous (gaugeAvgSq src dst f ε) := by
  unfold gaugeAvgSq
  refine continuous_const.add ?_
  have hswap := Continuous.comp (continuous_gaugeAct src dst)
    (continuous_swap (X := Cfg N M) (Y := GaugeCfg N V))
  have hc : Continuous (fun p : Cfg N M × GaugeCfg N V =>
      f.wave (gaugeAct src dst p.2 p.1) ^ 2) :=
    (Continuous.comp f.cont hswap).pow 2
  have hx (h : GaugeCfg N V) := Continuous.comp hc (continuous_id.prodMk (continuous_const (y := h)))
  exact MeasureTheory.continuous_of_dominated
    (bound := fun _ => (isCompact_univ.exists_bound_of_continuousOn hc.continuousOn).choose)
    (fun x => (Continuous.comp hc ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun h =>
      (isCompact_univ.exists_bound_of_continuousOn hc.continuousOn).choose_spec (x, h) (mem_univ _))
    (integrable_const _)
    (Eventually.of_forall hx)

theorem gaugeAvgSq_pos {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    {ε : ℝ} (hε : 0 < ε) (x : Cfg N M) : 0 < gaugeAvgSq src dst f ε x := by
  unfold gaugeAvgSq
  have hi : 0 ≤ ∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) ^ 2 ∂gaugeHaar N V :=
    integral_nonneg fun _ => sq_nonneg _
  positivity

theorem continuous_gaugeAvgWave {V M : ℕ} (src dst : Fin M → Fin V)
    (f : SmoothCoreState N M) (ε : ℝ) : Continuous (gaugeAvgWave src dst f ε) :=
  (continuous_gaugeAvgSq src dst f ε).sqrt

theorem continuous_gaugeAvgGrad {V M : ℕ} (src dst : Fin M → Fin V)
    (f : SmoothCoreState N M) {ε : ℝ} (hε : 0 < ε) (e : Fin M) (i : Axis N) :
    Continuous (gaugeAvgGrad src dst f ε e i) := by
  unfold gaugeAvgGrad
  have hsw := continuous_swap (X := Cfg N M) (Y := GaugeCfg N V)
  have hact := Continuous.comp (continuous_gaugeAct src dst) hsw
  have h1 := Continuous.comp f.cont hact
  have h2 := Continuous.comp (continuous_gaugeAvgDir src dst f e (sunLieBasis N i)) hsw
  have hc : Continuous (fun p : Cfg N M × GaugeCfg N V =>
      f.wave (gaugeAct src dst p.2 p.1) * gaugeAvgDir src dst f e (sunLieBasis N i) p.2 p.1) :=
    h1.mul h2
  have hx (h : GaugeCfg N V) := Continuous.comp hc (continuous_id.prodMk (continuous_const (y := h)))
  have hnum : Continuous (fun x : Cfg N M => ∫ h : GaugeCfg N V,
      f.wave (gaugeAct src dst h x) * gaugeAvgDir src dst f e (sunLieBasis N i) h x
      ∂gaugeHaar N V) :=
    MeasureTheory.continuous_of_dominated
      (bound := fun _ => (isCompact_univ.exists_bound_of_continuousOn hc.continuousOn).choose)
      (fun x => (Continuous.comp hc ((continuous_const (y := x)).prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun h =>
        (isCompact_univ.exists_bound_of_continuousOn hc.continuousOn).choose_spec (x, h) (mem_univ _))
      (integrable_const _)
      (Eventually.of_forall hx)
  exact hnum.div (continuous_gaugeAvgWave src dst f ε)
    (fun x => (Real.sqrt_pos.mpr (gaugeAvgSq_pos src dst f hε x)).ne')

theorem gaugeAct_update_lieFlow {V M : ℕ} (src dst : Fin M → Fin V) (h : GaugeCfg N V)
    (x : Cfg N M) (e : Fin M) (X : sunLieAlgebra N) (t : ℝ) :
    gaugeAct src dst h (Function.update x e (lieFlow X t * x e)) =
      Function.update (gaugeAct src dst h x) e
        (lieFlow (lieConj (sunToUnitary (h (src e))) X) t * (gaugeAct src dst h x) e) := by
  funext k
  by_cases hk : k = e
  · subst hk
    simp only [gaugeAct, Function.update_self]
    rw [← lieFlow_conj (h (src k)) X t]
    group
  · simp [gaugeAct, Function.update_of_ne hk]

theorem gaugeAvgSq_hasDeriv {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M) (ε : ℝ)
    (e : Fin M) (X : sunLieAlgebra N) (x : Cfg N M) :
    HasDerivAt (fun t : ℝ => gaugeAvgSq src dst f ε (Function.update x e (lieFlow X t * x e)))
      (2 * ∫ h : GaugeCfg N V,
        f.wave (gaugeAct src dst h x) * gaugeAvgDir src dst f e X h x ∂gaugeHaar N V) 0 := by
  unfold gaugeAvgSq
  have hpt : ∀ (h : GaugeCfg N V) (t : ℝ),
      HasDerivAt (fun s : ℝ => f.wave (gaugeAct src dst h (Function.update x e (lieFlow X s * x e))) ^ 2)
        (2 * (f.wave (gaugeAct src dst h (Function.update x e (lieFlow X t * x e))) *
          gaugeAvgDir src dst f e X h (Function.update x e (lieFlow X t * x e)))) t := by
    intro h t
    let xt := Function.update x e (lieFlow X t * x e)
    have hshift : HasDerivAt
        (fun s : ℝ => f.wave (gaugeAct src dst h (Function.update xt e (lieFlow X (s - t) * xt e))))
        (gaugeAvgDir src dst f e X h xt) t := by
      let g : ℝ → ℝ := fun s => s - t
      have h0 : HasDerivAt
          (fun u : ℝ => f.wave (Function.update (gaugeAct src dst h xt) e
            (lieFlow (lieConj (sunToUnitary (h (src e))) X) u * (gaugeAct src dst h xt) e)))
          (gaugeAvgDir src dst f e X h xt) (g t) := by
        unfold gaugeAvgDir g
        simpa only [sub_self] using
          f.lie_deriv e (lieConj (sunToUnitary (h (src e))) X) (gaugeAct src dst h xt)
      have hsub : HasDerivAt g 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := h0.comp t hsub
      simp only [Function.comp_def, g, mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [gaugeAct_update_lieFlow src dst h xt]
    have heq : (fun s : ℝ => f.wave (gaugeAct src dst h (Function.update xt e (lieFlow X (s - t) * xt e)))) =
        fun s => f.wave (gaugeAct src dst h (Function.update x e (lieFlow X s * x e))) := by
      funext s
      congr 2
      funext k
      by_cases hk : k = e
      · subst hk
        simp only [xt, Function.update_self, ← mul_assoc, ← lieFlow_add, sub_add_cancel]
      · simp [xt, Function.update_of_ne hk]
    rw [heq] at hshift
    have hsq := hshift.pow 2
    apply hsq.congr_deriv
    ring
  have hflow_cont : Continuous (fun t : ℝ => lieFlow X t) := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun t : ℝ => NormedSpace.exp (t • X.val))
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hupd_cont : Continuous (fun t : ℝ => Function.update x e (lieFlow X t * x e)) := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = e
    · subst hk; simp [Function.update_self]; exact hflow_cont.mul continuous_const
    · simp [Function.update_of_ne hk]; exact continuous_const
  have hpair : Continuous (fun p : ℝ × GaugeCfg N V =>
      (p.2, Function.update x e (lieFlow X p.1 * x e))) :=
    continuous_snd.prodMk (Continuous.comp hupd_cont continuous_fst)
  have hact := Continuous.comp (continuous_gaugeAct src dst) hpair
  have hdir := Continuous.comp (continuous_gaugeAvgDir src dst f e X) hpair
  have hder_cont : Continuous (fun p : ℝ × GaugeCfg N V =>
      2 * (f.wave (gaugeAct src dst p.2 (Function.update x e (lieFlow X p.1 * x e))) *
        gaugeAvgDir src dst f e X p.2 (Function.update x e (lieFlow X p.1 * x e)))) :=
    continuous_const.mul ((Continuous.comp f.cont hact).mul hdir)
  have hcomp_set : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ (Set.univ : Set (GaugeCfg N V))) :=
    (isCompact_closedBall 0 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hcomp_set.exists_bound_of_continuousOn hder_cont.continuousOn
  have hF_cont (t : ℝ) : Continuous (fun h : GaugeCfg N V =>
      f.wave (gaugeAct src dst h (Function.update x e (lieFlow X t * x e))) ^ 2) := by
    have hp : Continuous (fun h : GaugeCfg N V => (h, Function.update x e (lieFlow X t * x e))) :=
      continuous_id.prodMk (continuous_const (y := Function.update x e (lieFlow X t * x e)))
    exact (Continuous.comp f.cont (Continuous.comp (continuous_gaugeAct src dst) hp)).pow 2
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaugeHaar N V)
    (F := fun t h => f.wave (gaugeAct src dst h (Function.update x e (lieFlow X t * x e))) ^ 2)
    (F' := fun t h => 2 * (f.wave (gaugeAct src dst h (Function.update x e (lieFlow X t * x e))) *
      gaugeAvgDir src dst f e X h (Function.update x e (lieFlow X t * x e))))
    (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    (cint (hF_cont 0))
    (Continuous.comp hder_cont ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun h t ht =>
      hC (t, h) ⟨Metric.ball_subset_closedBall ht, mem_univ h⟩)
    (integrable_const C)
    (Eventually.of_forall fun h t _ => hpt h t)
  have h0 : Function.update x e (lieFlow X 0 * x e) = x := by
    simp [lieFlow_zero]
  have hres := (hasDerivAt_const (0 : ℝ) (ε ^ 2)).add hdom.2
  simp only [zero_add, h0, integral_const_mul] at hres
  exact hres

def gaugeAverage {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    (ε : ℝ) (hε : 0 < ε) : SmoothCoreState N M where
  wave := gaugeAvgWave src dst f ε
  grad := gaugeAvgGrad src dst f ε
  cont := continuous_gaugeAvgWave src dst f ε
  grad_cont := continuous_gaugeAvgGrad src dst f hε
  deriv_eq := fun e i x => by
    have h0 : Function.update x e (lieFlow (sunLieBasis N i) 0 * x e) = x := by
      simp [lieFlow_zero]
    have hsq := gaugeAvgSq_hasDeriv src dst f ε e (sunLieBasis N i) x
    have hpos : gaugeAvgSq src dst f ε (Function.update x e (lieFlow (sunLieBasis N i) 0 * x e)) ≠ 0 := by
      rw [h0]; exact (gaugeAvgSq_pos src dst f hε x).ne'
    have hd := hsq.sqrt hpos
    apply hd.congr_deriv
    rw [h0]
    unfold gaugeAvgGrad gaugeAvgWave
    field_simp [(Real.sqrt_pos.mpr (gaugeAvgSq_pos src dst f hε x)).ne']
  lie_deriv := fun e X x => by
    have h0 : Function.update x e (lieFlow X 0 * x e) = x := by
      simp [lieFlow_zero]
    have hsq := gaugeAvgSq_hasDeriv src dst f ε e X x
    have hpos : gaugeAvgSq src dst f ε (Function.update x e (lieFlow X 0 * x e)) ≠ 0 := by
      rw [h0]; exact (gaugeAvgSq_pos src dst f hε x).ne'
    have hd := hsq.sqrt hpos
    apply hd.congr_deriv
    rw [h0]
    have hlin : ∀ h : GaugeCfg N V,
        gaugeAvgDir src dst f e X h x =
          ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
            gaugeAvgDir src dst f e (sunLieBasis N i) h x := by
      intro h
      have hX := (sunLieBasis N).sum_repr' X
      unfold gaugeAvgDir
      change ∑ j : Axis N, inner ℝ (sunLieBasis N j) (lieConjIso (sunToUnitary (h (src e))) X) *
          f.grad e j (gaugeAct src dst h x) =
        ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
          ∑ j : Axis N, inner ℝ (sunLieBasis N j)
            (lieConjIso (sunToUnitary (h (src e))) (sunLieBasis N i)) *
            f.grad e j (gaugeAct src dst h x)
      conv_lhs => rw [← hX]
      simp_rw [map_sum, map_smul, inner_sum, lie_inner_smul_right, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hint : (∫ h : GaugeCfg N V,
        f.wave (gaugeAct src dst h x) * gaugeAvgDir src dst f e X h x ∂gaugeHaar N V) =
        ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
          ∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) *
            gaugeAvgDir src dst f e (sunLieBasis N i) h x ∂gaugeHaar N V := by
      simp_rw [hlin, Finset.mul_sum]
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl
        intro i _
        have heq : (fun h : GaugeCfg N V => f.wave (gaugeAct src dst h x) *
            (inner ℝ (sunLieBasis N i) X * gaugeAvgDir src dst f e (sunLieBasis N i) h x)) =
          fun h => inner ℝ (sunLieBasis N i) X *
            (f.wave (gaugeAct src dst h x) * gaugeAvgDir src dst f e (sunLieBasis N i) h x) := by
          funext h; ring
        rw [heq, integral_const_mul]
      · intro i _
        have hpair : Continuous (fun h : GaugeCfg N V => (h, x)) :=
          continuous_id.prodMk (continuous_const (y := x))
        have h1 := Continuous.comp f.cont (Continuous.comp (continuous_gaugeAct src dst) hpair)
        have h2 := Continuous.comp (continuous_gaugeAvgDir src dst f e (sunLieBasis N i)) hpair
        exact cint (h1.mul (continuous_const.mul h2))
    unfold gaugeAvgGrad gaugeAvgWave
    rw [hint]
    have hmul : 2 * (∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
        ∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) *
          gaugeAvgDir src dst f e (sunLieBasis N i) h x ∂gaugeHaar N V) /
        (2 * Real.sqrt (gaugeAvgSq src dst f ε x)) =
        ∑ i : Axis N, inner ℝ (sunLieBasis N i) X *
          ((∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) *
            gaugeAvgDir src dst f e (sunLieBasis N i) h x ∂gaugeHaar N V) /
            Real.sqrt (gaugeAvgSq src dst f ε x)) := by
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    exact hmul

theorem gaugeAverage_invariant {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    (ε : ℝ) (hε : 0 < ε) : IsGaugeInvariant src dst (gaugeAverage src dst f ε hε) := by
  intro k x
  change Real.sqrt (gaugeAvgSq src dst f ε (gaugeAct src dst k x)) =
    Real.sqrt (gaugeAvgSq src dst f ε x)
  congr 1
  unfold gaugeAvgSq
  congr 1
  simp_rw [gaugeAct_mul]
  exact integral_gaugeMul_right_eq_self k (fun h => f.wave (gaugeAct src dst h x) ^ 2)

theorem gaugeAverage_mass {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    (ε : ℝ) (hε : 0 < ε) :
    multiMass (gaugeAverage src dst f ε hε).toMultiLinkState = ε ^ 2 + multiMass f.toMultiLinkState := by
  unfold multiMass
  have hsq : ∀ x : Cfg N M, (gaugeAverage src dst f ε hε).wave x ^ 2 = gaugeAvgSq src dst f ε x :=
    fun x => Real.sq_sqrt (gaugeAvgSq_pos src dst f hε x).le
  simp_rw [hsq]
  unfold gaugeAvgSq
  have hswap := Continuous.comp (continuous_gaugeAct src dst)
    (continuous_swap (X := Cfg N M) (Y := GaugeCfg N V))
  have hjoint : Integrable (fun p : Cfg N M × GaugeCfg N V =>
      f.wave (gaugeAct src dst p.2 p.1) ^ 2) ((cfgHaar N M).prod (gaugeHaar N V)) :=
    cint ((Continuous.comp f.cont hswap).pow 2)
  rw [integral_add (integrable_const _) hjoint.integral_prod_left,
    integral_const, probReal_univ, one_smul, integral_integral_swap hjoint]
  simp_rw [integral_gaugeAct_eq_self src dst _ (fun x => f.wave x ^ 2)]
  simp [integral_const, probReal_univ]

theorem gaugeAverage_linkKin_le {V M : ℕ} (src dst : Fin M → Fin V) (f : SmoothCoreState N M)
    (ε : ℝ) (hε : 0 < ε) (e : Fin M) :
    linkKin e (gaugeAverage src dst f ε hε).toMultiLinkState ≤ linkKin e f.toMultiLinkState := by
  have hparseval (h : GaugeCfg N V) (x : Cfg N M) :
      ∑ i : Axis N, gaugeAvgDir src dst f e (sunLieBasis N i) h x ^ 2 =
        ∑ j : Axis N, f.grad e j (gaugeAct src dst h x) ^ 2 := by
    let b := sunLieBasis N
    let c := b.map (lieConjIso (sunToUnitary (h (src e))))
    let v : sunLieAlgebra N := ∑ j : Axis N, f.grad e j (gaugeAct src dst h x) • b j
    have hv_inner (i : Axis N) :
        inner ℝ (c i) v = gaugeAvgDir src dst f e (b i) h x := by
      unfold gaugeAvgDir
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [lie_inner_smul_right, mul_comm, real_inner_comm]
      rfl
    have hsum_c : ∑ i : Axis N, inner ℝ (c i) v ^ 2 = ‖v‖ ^ 2 := by
      have hh := c.sum_inner_mul_inner v v
      rw [real_inner_self_eq_norm_sq] at hh
      simpa only [sq, real_inner_comm v] using hh
    have hsum_b : ∑ j : Axis N, f.grad e j (gaugeAct src dst h x) ^ 2 = ‖v‖ ^ 2 := by
      have hh := b.sum_inner_mul_inner v v
      rw [real_inner_self_eq_norm_sq] at hh
      have hcoef (j : Axis N) : inner ℝ (b j) v = f.grad e j (gaugeAct src dst h x) := by
        have hv : v = ∑ k : Axis N, f.grad e k (gaugeAct src dst h x) • b k := rfl
        rw [hv, inner_sum, Finset.sum_eq_single j]
        · rw [lie_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
        · intro k _ hkj
          rw [lie_inner_smul_right, b.orthonormal.2 (Ne.symm hkj), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      calc
        ∑ j : Axis N, f.grad e j (gaugeAct src dst h x) ^ 2
            = ∑ j : Axis N, inner ℝ v (b j) * inner ℝ (b j) v := by
              apply Finset.sum_congr rfl; intro j _
              rw [real_inner_comm (b j) v, hcoef j, sq]
        _ = ‖v‖ ^ 2 := hh
    change ∑ i : Axis N, gaugeAvgDir src dst f e (b i) h x ^ 2 = _
    simp_rw [← hv_inner]
    rw [hsum_c, hsum_b]
  have hpt (x : Cfg N M) :
      ∑ i : Axis N, (gaugeAverage src dst f ε hε).grad e i x ^ 2 ≤
        ∫ h : GaugeCfg N V, ∑ j : Axis N, f.grad e j (gaugeAct src dst h x) ^ 2 ∂gaugeHaar N V := by
    have hpair : Continuous (fun h : GaugeCfg N V => (h, x)) :=
      continuous_id.prodMk (continuous_const (y := x))
    have hact_x := Continuous.comp (continuous_gaugeAct src dst) hpair
    have hterm (i : Axis N) :
        (gaugeAverage src dst f ε hε).grad e i x ^ 2 ≤
          ∫ h : GaugeCfg N V, gaugeAvgDir src dst f e (sunLieBasis N i) h x ^ 2 ∂gaugeHaar N V := by
      change (gaugeAvgGrad src dst f ε e i x) ^ 2 ≤ _
      unfold gaugeAvgGrad gaugeAvgWave
      rw [div_pow, Real.sq_sqrt (gaugeAvgSq_pos src dst f hε x).le]
      apply (div_le_iff₀ (gaugeAvgSq_pos src dst f hε x)).2
      have ha_cont := Continuous.comp f.cont hact_x
      have hb_cont := Continuous.comp (continuous_gaugeAvgDir src dst f e (sunLieBasis N i)) hpair
      have hcs := cs_integral_sq (μ := gaugeHaar N V)
        (a := fun h => f.wave (gaugeAct src dst h x))
        (b := fun h => gaugeAvgDir src dst f e (sunLieBasis N i) h x)
        ha_cont hb_cont
      have hsq_le : (∫ h : GaugeCfg N V, f.wave (gaugeAct src dst h x) ^ 2 ∂gaugeHaar N V) ≤
          gaugeAvgSq src dst f ε x := by
        unfold gaugeAvgSq; linarith [sq_nonneg ε]
      have hnn : 0 ≤ ∫ h : GaugeCfg N V,
          gaugeAvgDir src dst f e (sunLieBasis N i) h x ^ 2 ∂gaugeHaar N V :=
        integral_nonneg fun _ => sq_nonneg _
      nlinarith
    calc
      ∑ i : Axis N, (gaugeAverage src dst f ε hε).grad e i x ^ 2
          ≤ ∑ i : Axis N, ∫ h : GaugeCfg N V,
              gaugeAvgDir src dst f e (sunLieBasis N i) h x ^ 2 ∂gaugeHaar N V :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = ∫ h : GaugeCfg N V, ∑ i : Axis N,
            gaugeAvgDir src dst f e (sunLieBasis N i) h x ^ 2 ∂gaugeHaar N V := by
        rw [← integral_finset_sum]
        intro i _
        have hdir_x := Continuous.comp (continuous_gaugeAvgDir src dst f e (sunLieBasis N i)) hpair
        exact cint (hdir_x.pow 2)
      _ = ∫ h : GaugeCfg N V, ∑ j : Axis N,
            f.grad e j (gaugeAct src dst h x) ^ 2 ∂gaugeHaar N V := by
        congr 1; funext h; exact hparseval h x
  have hswap := Continuous.comp (continuous_gaugeAct src dst)
    (continuous_swap (X := Cfg N M) (Y := GaugeCfg N V))
  have hjoint : Integrable (fun p : Cfg N M × GaugeCfg N V =>
      ∑ j : Axis N, f.grad e j (gaugeAct src dst p.2 p.1) ^ 2)
      ((cfgHaar N M).prod (gaugeHaar N V)) :=
    cint (continuous_finset_sum _ fun j _ => (Continuous.comp (f.grad_cont e j) hswap).pow 2)
  have hmono := integral_mono
    (cint (continuous_finset_sum _ fun i _ => ((gaugeAverage src dst f ε hε).grad_cont e i).pow 2))
    hjoint.integral_prod_left hpt
  rw [integral_integral_swap hjoint] at hmono
  simp_rw [integral_gaugeAct_eq_self src dst _ (fun x => ∑ j : Axis N, f.grad e j x ^ 2)] at hmono
  simpa [linkKin, integral_const, probReal_univ] using hmono

theorem gaugeAverage_energy_le {V M P : ℕ} (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (_hJ : 0 ≤ J) (f : SmoothCoreState N M) (ε : ℝ) (hε : 0 < ε) :
    multiEnergy G.model κ J (gaugeAverage G.src G.dst f ε hε).toMultiLinkState ≤
      multiEnergy G.model κ J f.toMultiLinkState +
        ε ^ 2 * J * ∫ x, G.model.potential x ∂cfgHaar N M := by
  have hkin : totalKin (gaugeAverage G.src G.dst f ε hε).toMultiLinkState ≤
      totalKin f.toMultiLinkState :=
    Finset.sum_le_sum fun e _ => gaugeAverage_linkKin_le G.src G.dst f ε hε e
  have hpot : (∫ x, G.model.potential x * (gaugeAverage G.src G.dst f ε hε).wave x ^ 2 ∂cfgHaar N M) =
      ε ^ 2 * (∫ x, G.model.potential x ∂cfgHaar N M) +
        ∫ x, G.model.potential x * f.wave x ^ 2 ∂cfgHaar N M := by
    have hsq : ∀ x : Cfg N M,
        G.model.potential x * (gaugeAverage G.src G.dst f ε hε).wave x ^ 2 =
          ε ^ 2 * G.model.potential x +
            ∫ h : GaugeCfg N V,
              G.model.potential (gaugeAct G.src G.dst h x) *
                f.wave (gaugeAct G.src G.dst h x) ^ 2 ∂gaugeHaar N V := by
      intro x
      change G.model.potential x * Real.sqrt (gaugeAvgSq G.src G.dst f ε x) ^ 2 = _
      rw [Real.sq_sqrt (gaugeAvgSq_pos G.src G.dst f hε x).le]
      unfold gaugeAvgSq
      rw [mul_add, ← integral_const_mul]
      congr 1
      · ring
      · congr 1; funext h; rw [G.potential_gaugeAct]
    simp_rw [hsq]
    have hswap := Continuous.comp (continuous_gaugeAct G.src G.dst)
      (continuous_swap (X := Cfg N M) (Y := GaugeCfg N V))
    have hjoint : Integrable (fun p : Cfg N M × GaugeCfg N V =>
        G.model.potential (gaugeAct G.src G.dst p.2 p.1) *
          f.wave (gaugeAct G.src G.dst p.2 p.1) ^ 2) ((cfgHaar N M).prod (gaugeHaar N V)) :=
      cint ((Continuous.comp G.model.continuous_potential hswap).mul
        ((Continuous.comp f.cont hswap).pow 2))
    have hpot1 : Integrable (fun x => ε ^ 2 * G.model.potential x) (cfgHaar N M) :=
      (cint G.model.continuous_potential).const_mul _
    have hpot2 : Integrable (fun x => ∫ h : GaugeCfg N V,
        G.model.potential (gaugeAct G.src G.dst h x) *
          f.wave (gaugeAct G.src G.dst h x) ^ 2 ∂gaugeHaar N V) (cfgHaar N M) :=
      hjoint.integral_prod_left
    rw [integral_add hpot1 hpot2, integral_const_mul, integral_integral_swap hjoint]
    simp_rw [integral_gaugeAct_eq_self G.src G.dst _ (fun x => G.model.potential x * f.wave x ^ 2)]
    simp [integral_const, probReal_univ]
  unfold multiEnergy
  rw [hpot]
  have hkmul := mul_le_mul_of_nonneg_left hkin hκ
  nlinarith

def coreRayleigh {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : SmoothCoreState N M,
    0 < multiMass f.toMultiLinkState ∧
      v = multiEnergy L κ J f.toMultiLinkState / multiMass f.toMultiLinkState}

def coreBottom {M P : ℕ} (L : PlaquetteModel N M P) (κ J : ℝ) : ℝ :=
  sInf (coreRayleigh L κ J)

def physRayleigh {V M P : ℕ} (G : GaugeLattice N V M P) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : SmoothCoreState N M, IsGaugeInvariant G.src G.dst f ∧
    0 < multiMass f.toMultiLinkState ∧
      v = multiEnergy G.model κ J f.toMultiLinkState / multiMass f.toMultiLinkState}

def physBottom {V M P : ℕ} (G : GaugeLattice N V M P) (κ J : ℝ) : ℝ :=
  sInf (physRayleigh G κ J)

theorem physBottom_eq_coreBottom {V M P : ℕ} (G : GaugeLattice N V M P) {κ J : ℝ}
    (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    physBottom G κ J = coreBottom G.model κ J := by
  have hne_phys : (physRayleigh G κ J).Nonempty := by
    refine ⟨_, SmoothCoreState.constant N M, fun _ _ => rfl, ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N M)
    rw [multiMass_constant]; norm_num
  have hne_core : (coreRayleigh G.model κ J).Nonempty := by
    refine ⟨_, SmoothCoreState.constant N M, ?_, rfl⟩
    change 0 < multiMass (MultiLinkState.constant N M)
    rw [multiMass_constant]; norm_num
  have hbdd_core : BddBelow (coreRayleigh G.model κ J) := by
    use 0
    rintro v ⟨f, hf, rfl⟩
    exact div_nonneg (multiEnergy_nonneg G.model hκ hJ f.toMultiLinkState) hf.le
  have hbdd_phys : BddBelow (physRayleigh G κ J) := by
    use 0
    rintro v ⟨f, _, hf, rfl⟩
    exact div_nonneg (multiEnergy_nonneg G.model hκ hJ f.toMultiLinkState) hf.le
  apply le_antisymm
  · apply le_csInf hne_core
    rintro v ⟨f, hf, rfl⟩
    by_contra hlt
    push Not at hlt
    let δ := physBottom G κ J - multiEnergy G.model κ J f.toMultiLinkState /
      multiMass f.toMultiLinkState
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P0 := J * ∫ x, G.model.potential x ∂cfgHaar N M
    have hP0 : 0 ≤ P0 := mul_nonneg hJ (integral_nonneg fun x => G.model.potential_nonneg x)
    let B := P0 + multiEnergy G.model κ J f.toMultiLinkState / multiMass f.toMultiLinkState + 1
    have hB : 0 < B := by
      have hE : 0 ≤ multiEnergy G.model κ J f.toMultiLinkState / multiMass f.toMultiLinkState :=
        div_nonneg (multiEnergy_nonneg G.model hκ hJ f.toMultiLinkState) hf.le
      linarith
    let ε := Real.sqrt (δ * multiMass f.toMultiLinkState / (2 * B))
    have hε2 : ε ^ 2 = δ * multiMass f.toMultiLinkState / (2 * B) :=
      Real.sq_sqrt (by positivity)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    let F := gaugeAverage G.src G.dst f ε hε
    have hFm : 0 < multiMass F.toMultiLinkState := by
      rw [gaugeAverage_mass]; positivity
    have hle : physBottom G κ J ≤
        multiEnergy G.model κ J F.toMultiLinkState / multiMass F.toMultiLinkState :=
      csInf_le hbdd_phys ⟨F, gaugeAverage_invariant G.src G.dst f ε hε, hFm, rfl⟩
    have hEn := gaugeAverage_energy_le G hκ hJ f ε hε
    have hMa := gaugeAverage_mass G.src G.dst f ε hε
    have hmul := (le_div_iff₀ hFm).mp hle
    rw [hMa] at hmul
    have hmul2 : physBottom G κ J * (ε ^ 2 + multiMass f.toMultiLinkState) ≤
        multiEnergy G.model κ J f.toMultiLinkState + ε ^ 2 * P0 := by
      have : ε ^ 2 * J * ∫ x, G.model.potential x ∂cfgHaar N M = ε ^ 2 * P0 := by ring
      linarith
    have hphys_nn : 0 ≤ physBottom G κ J := le_csInf hne_phys fun w ⟨g, _, hg, hw⟩ => by
      rw [hw]; exact div_nonneg (multiEnergy_nonneg G.model hκ hJ g.toMultiLinkState) hg.le
    have hbound : ε ^ 2 * P0 < δ * multiMass f.toMultiLinkState := by
      rw [hε2]
      have h1 : P0 < 2 * B := by
        have hE : 0 ≤ multiEnergy G.model κ J f.toMultiLinkState / multiMass f.toMultiLinkState :=
          div_nonneg (multiEnergy_nonneg G.model hκ hJ f.toMultiLinkState) hf.le
        linarith
      calc
        δ * multiMass f.toMultiLinkState / (2 * B) * P0
            = (δ * multiMass f.toMultiLinkState) * (P0 / (2 * B)) := by ring
        _ < (δ * multiMass f.toMultiLinkState) * 1 := by
          apply mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr h1) (by positivity)
        _ = δ * multiMass f.toMultiLinkState := mul_one _
    have hEq : δ * multiMass f.toMultiLinkState =
        physBottom G κ J * multiMass f.toMultiLinkState -
          multiEnergy G.model κ J f.toMultiLinkState := by
      dsimp [δ]; field_simp [hf.ne']
    nlinarith [mul_nonneg hphys_nn (sq_nonneg ε)]
  · apply le_csInf hne_phys
    rintro v ⟨f, _, hf, rfl⟩
    exact csInf_le hbdd_core ⟨f, hf, rfl⟩

end Digitization.GaugeGround
