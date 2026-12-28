module

public import MassGap.QuantumRigidity.GraphSmoothing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n : ℕ}

instance restHaar_left : (restHaar N n).IsMulLeftInvariant := by
  unfold restHaar; infer_instance

instance restHaar_right : (restHaar N n).IsMulRightInvariant := by
  unfold restHaar; infer_instance

instance restHaar_inv : (restHaar N n).IsInvInvariant := by
  unfold restHaar; infer_instance

private theorem cont_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def cfgTranslate (f : RestCfg N n → ℝ) (a : RestCfg N n) : ℝ :=
  Real.sqrt (∫ x : RestCfg N n, (f (a*x)-f x)^2 ∂restHaar N n)

private theorem norm_toLp_eq (f : C(RestCfg N n, ℝ)) :
    ‖ContinuousMap.toLp 2 (restHaar N n) ℝ f‖ =
      Real.sqrt (∫ u : RestCfg N n, (f u)^2 ∂restHaar N n) := by
  rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2 (restHaar N n) ℝ f)),
    ← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp [pow_two]

theorem cfgTranslate_continuous (f : RestCfg N n → ℝ) (hf : Continuous f) :
    Continuous (cfgTranslate f) := by
  apply Continuous.sqrt
  have hc : Continuous (Function.uncurry (fun a u : RestCfg N n => (f (a*u)-f u)^2)) := by
    change Continuous (fun z : RestCfg N n × RestCfg N n => (f (z.1*z.2)-f z.2)^2)
    fun_prop
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := restHaar N n) hc
      (s := Set.univ) isCompact_univ)

theorem cfgTranslate_mul (f : RestCfg N n → ℝ) (hf : Continuous f) (a b : RestCfg N n) :
    cfgTranslate f (a*b) ≤ cfgTranslate f a + cfgTranslate f b := by
  let d : C(RestCfg N n,ℝ) := ⟨fun u => f (a*(b*u))-f (b*u), by fun_prop⟩
  let e : C(RestCfg N n,ℝ) := ⟨fun u => f (b*u)-f u, by fun_prop⟩
  have heq : cfgTranslate f (a*b) = ‖ContinuousMap.toLp 2 (restHaar N n) ℝ (d+e)‖ := by
    rw [norm_toLp_eq]
    unfold cfgTranslate
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    change (f ((a*b)*u)-f u)^2 = ((f (a*(b*u))-f (b*u))+(f (b*u)-f u))^2
    rw [mul_assoc]; ring
  have hd : ‖ContinuousMap.toLp 2 (restHaar N n) ℝ d‖ = cfgTranslate f a := by
    rw [norm_toLp_eq]
    unfold cfgTranslate
    congr 1
    exact integral_mul_left_eq_self (μ := restHaar N n) (fun u => (f (a*u)-f u)^2) b
  have he : ‖ContinuousMap.toLp 2 (restHaar N n) ℝ e‖ = cfgTranslate f b := norm_toLp_eq e
  rw [heq, ← hd, ← he, map_add]
  exact norm_add_le _ _

theorem cfgTranslate_one (f : RestCfg N n → ℝ) : cfgTranslate f 1 = 0 := by
  simp [cfgTranslate]

theorem insertNth_continuous (e : Fin (n+1)) :
    Continuous (fun z : SUN N × RestCfg N n => e.insertNth (α := fun _ => SUN N) z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i=e
  · subst i; simpa only [Fin.insertNth_apply_same] using (continuous_fst : Continuous (Prod.fst : SUN N × RestCfg N n → SUN N))
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [Fin.insertNth_apply_succAbove,Function.comp_def] using ((continuous_apply j).comp continuous_snd : Continuous (fun z : SUN N × RestCfg N n => z.2 j))

theorem insertNth_integral (e : Fin (n+1)) (h : RestCfg N (n+1) → ℝ) (hh : Continuous h) :
    (∫ x : RestCfg N (n+1), h x ∂restHaar N (n+1)) =
      ∫ y : RestCfg N n, ∫ u : SUN N, h (e.insertNth (α := fun _ => SUN N) u y) ∂sunHaar N ∂restHaar N n := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => SUN N) e
  have hp : MeasurePreserving q (restHaar N (n+1)) ((sunHaar N).prod (restHaar N n)) :=
    measurePreserving_piFinSuccAbove (fun _ => sunHaar N) e
  rw [← hp.symm.integral_comp' h]
  change (∫ z : SUN N × RestCfg N n, h (e.insertNth (α := fun _ => SUN N) z.1 z.2) ∂(sunHaar N).prod (restHaar N n)) = _
  exact integral_prod_symm _ (cont_integrable (hh.comp (insertNth_continuous e)))

theorem mulSingle_insertNth (e : Fin (n+1)) (a u : SUN N) (y : RestCfg N n) :
    (Pi.mulSingle e a : RestCfg N (n+1)) * e.insertNth (α := fun _ => SUN N) u y = e.insertNth (α := fun _ => SUN N) (a*u) y := by
  funext i
  by_cases hi : i=e
  · subst i; simp [Pi.mulSingle,Fin.insertNth_apply_same]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Pi.mulSingle,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]

theorem rotate_insertNth (e : Fin (n+1)) (i : Axis N) (t : ℝ) (u : SUN N) (y : RestCfg N n) :
    restRotate e i t (e.insertNth (α := fun _ => SUN N) u y) = e.insertNth (α := fun _ => SUN N) (axisPath N i t*u) y := by
  funext j
  by_cases hj : j=e
  · subst j; simp [restRotate,Fin.insertNth_apply_same]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [restRotate,Fin.insertNth_apply_succAbove,Fin.succAbove_ne]

def cfgLinkEnergy (g : Fin (n+1) → Axis N → RestCfg N (n+1) → ℝ) (e : Fin (n+1)) : ℝ :=
  ∑ i, ∫ x : RestCfg N (n+1), (g e i x)^2 ∂restHaar N (n+1)

theorem cfgLinkEnergy_nonneg (g : Fin (n+1) → Axis N → RestCfg N (n+1) → ℝ)
    (e : Fin (n+1)) : 0 ≤ cfgLinkEnergy g e :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem cfgTranslate_single_local (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : RestState N (n+1)) (e : Fin (n+1)) (a : SUN N),
      ‖a.val-1‖ < δ →
      cfgTranslate f.wave (Pi.mulSingle e a) ≤ ε * Real.sqrt (cfgLinkEnergy f.grad e) := by
  obtain ⟨δ,hδ,hloc⟩ := translateNorm_local hN hε
  refine ⟨δ,hδ,?_⟩
  intro f e a ha
  have hpt (y : RestCfg N n) :
      (∫ u : SUN N, (f.wave (e.insertNth (α := fun _ => SUN N) (a*u) y)-f.wave (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N) ≤
        ε^2 * (∑ i, ∫ u : SUN N, (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N) := by
    let F (u : SUN N) := f.wave (e.insertNth (α := fun _ => SUN N) u y)
    let G (i : Axis N) (u : SUN N) := f.grad e i (e.insertNth (α := fun _ => SUN N) u y)
    have hcont : Continuous (fun u : SUN N => e.insertNth (α := fun _ => SUN N) u y) :=
      (insertNth_continuous e).comp (continuous_id.prodMk continuous_const)
    have hd : ∀ i u, HasDerivAt (fun t : ℝ => F (axisPath N i t*u)) (G i u) 0 := by
      intro i u
      have hh := f.deriv_eq e i (e.insertNth (α := fun _ => SUN N) u y)
      simpa only [rotate_insertNth,F,G] using hh
    have h := hloc F G (f.cont.comp hcont) (fun i => (f.grad_cont e i).comp hcont) hd a ha
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ ε * Real.sqrt (axisEnergy G))).mpr h
    change (Real.sqrt (∫ u : SUN N, (F (a*u)-F u)^2 ∂sunHaar N))^2 ≤ _ at hs
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),mul_pow,Real.sq_sqrt (axisEnergy_nonneg G)] at hs
    exact hs
  have hc : Continuous (fun x : RestCfg N (n+1) => (f.wave (Pi.mulSingle e a*x)-f.wave x)^2) := by
    exact ((f.cont.comp (continuous_const.mul continuous_id)).sub f.cont).pow 2
  have heq := insertNth_integral e _ hc
  change (∫ x : RestCfg N (n+1), (f.wave (Pi.mulSingle e a*x)-f.wave x)^2 ∂restHaar N (n+1)) = _ at heq
  simp_rw [mulSingle_insertNth] at heq
  have hleft : Continuous (fun y : RestCfg N n =>
      ∫ u : SUN N, (f.wave (e.insertNth (α := fun _ => SUN N) (a*u) y)-f.wave (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N) := by
    have h : Continuous (Function.uncurry (fun y : RestCfg N n => fun u : SUN N =>
       (f.wave (e.insertNth (α := fun _ => SUN N) (a*u) y)-f.wave (e.insertNth (α := fun _ => SUN N) u y))^2)) := by
      change Continuous (fun z : RestCfg N n × SUN N =>
        (f.wave (e.insertNth (α := fun _ => SUN N) (a*z.2) z.1)-f.wave (e.insertNth (α := fun _ => SUN N) z.2 z.1))^2)
      exact ((f.cont.comp ((insertNth_continuous e).comp
        ((continuous_const.mul continuous_snd).prodMk continuous_fst))).sub
        (f.cont.comp ((insertNth_continuous e).comp (continuous_snd.prodMk continuous_fst)))).pow 2
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar N) h (s := Set.univ) isCompact_univ)
  have hcG (i : Axis N) : Continuous (fun y : RestCfg N n =>
        ∫ u : SUN N, (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N) := by
    have hh : Continuous (Function.uncurry (fun y : RestCfg N n => fun u : SUN N =>
        (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2)) := by
      change Continuous (fun z : RestCfg N n × SUN N => (f.grad e i (e.insertNth (α := fun _ => SUN N) z.2 z.1))^2)
      exact ((f.grad_cont e i).comp ((insertNth_continuous e).comp (continuous_snd.prodMk continuous_fst))).pow 2
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar N) hh (s := Set.univ) isCompact_univ)
  have hright : Continuous (fun y : RestCfg N n =>
        ε^2 * (∑ i, ∫ u : SUN N, (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N)) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => hcG i)
  have h := integral_mono (μ := restHaar N n) (cont_integrable hleft) (cont_integrable hright) hpt
  change (∫ y : RestCfg N n, ∫ u : SUN N,
      (f.wave (e.insertNth (α := fun _ => SUN N) (a*u) y)-f.wave (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N ∂restHaar N n) ≤
      ∫ y : RestCfg N n, ε^2 * (∑ i, ∫ u : SUN N, (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N) ∂restHaar N n at h
  rw [← heq,integral_const_mul,integral_finsetSum _ (fun i _ => cont_integrable (hcG i))] at h
  have hgEq : (∑ i, ∫ y : RestCfg N n, ∫ u : SUN N,
      (f.grad e i (e.insertNth (α := fun _ => SUN N) u y))^2 ∂sunHaar N ∂restHaar N n) =
      cfgLinkEnergy f.grad e := by
    unfold cfgLinkEnergy
    apply Finset.sum_congr rfl
    intro i _
    exact (insertNth_integral e _ ((f.grad_cont e i).pow 2)).symm
  rw [hgEq] at h
  unfold cfgTranslate
  calc
    _ ≤ Real.sqrt (ε^2 * cfgLinkEnergy f.grad e) := Real.sqrt_le_sqrt h
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hε.le]

def cfgMasked (a : RestCfg N n) (s : Finset (Fin n)) : RestCfg N n :=
  fun i => if i ∈ s then a i else 1

theorem cfgMasked_insert (a : RestCfg N n) (s : Finset (Fin n)) (e : Fin n) (he : e ∉ s) :
    cfgMasked a (insert e s) = Pi.mulSingle e (a e) * cfgMasked a s := by
  funext i
  by_cases hi : i=e
  · subst i; simp [cfgMasked, he, Pi.mulSingle]
  · simp [cfgMasked, hi, Pi.mulSingle]

theorem cfgTranslate_masked (f : RestCfg N n → ℝ) (hf : Continuous f) (a : RestCfg N n)
    (s : Finset (Fin n)) :
    cfgTranslate f (cfgMasked a s) ≤ ∑ e ∈ s, cfgTranslate f (Pi.mulSingle e (a e)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : cfgMasked a ∅ = 1 := by funext i; simp [cfgMasked]
    simp [heq,cfgTranslate_one]
  | insert e s he ih =>
    rw [cfgMasked_insert a s e he,Finset.sum_insert he]
    exact (cfgTranslate_mul f hf _ _).trans (add_le_add_right ih _)

theorem cfgTranslate_sum (f : RestCfg N n → ℝ) (hf : Continuous f) (a : RestCfg N n) :
    cfgTranslate f a ≤ ∑ e, cfgTranslate f (Pi.mulSingle e (a e)) := by
  have heq : cfgMasked a Finset.univ = a := by funext i; simp [cfgMasked]
  simpa only [heq] using cfgTranslate_masked f hf a Finset.univ

def cfgAxisEnergy (g : Fin (n+1) → Axis N → RestCfg N (n+1) → ℝ) : ℝ :=
  ∑ e, cfgLinkEnergy g e

theorem cfgAxisEnergy_nonneg (g : Fin (n+1) → Axis N → RestCfg N (n+1) → ℝ) :
    0 ≤ cfgAxisEnergy g :=
  Finset.sum_nonneg fun e _ => cfgLinkEnergy_nonneg g e

theorem cfgTranslate_local (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : RestState N (n+1)) (a : RestCfg N (n+1)),
      (∀ e, ‖(a e).val-1‖ < δ) →
      cfgTranslate f.wave a ≤ ε * Real.sqrt (cfgAxisEnergy f.grad) := by
  have hn : (0:ℝ) < (n+1:ℕ) := by positivity
  obtain ⟨δ,hδ,hloc⟩ := cfgTranslate_single_local (n := n) (N := N) hN
    (show 0 < ε / Real.sqrt (n+1:ℕ) by positivity)
  refine ⟨δ,hδ,?_⟩
  intro f a ha
  have hsum := cfgTranslate_sum f.wave f.cont a
  have hle : (∑ e, cfgTranslate f.wave (Pi.mulSingle e (a e))) ≤
      ∑ e, (ε / Real.sqrt (n+1:ℕ)) * Real.sqrt (cfgLinkEnergy f.grad e) :=
    Finset.sum_le_sum fun e _ => hloc f e (a e) (ha e)
  rw [← Finset.mul_sum] at hle
  let b (e : Fin (n+1)) := Real.sqrt (cfgLinkEnergy f.grad e)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n+1) => (1:ℝ)) b
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hc
  have hb : ∑ e, (b e)^2 = cfgAxisEnergy f.grad := by
    unfold cfgAxisEnergy
    exact Finset.sum_congr rfl fun e _ => Real.sq_sqrt (cfgLinkEnergy_nonneg f.grad e)
  rw [hb] at hc
  have hc' : (∑ e, b e) ≤ Real.sqrt (n+1:ℕ) * Real.sqrt (cfgAxisEnergy f.grad) := by
    have hsq : (∑ e, b e)^2 ≤ (Real.sqrt (n+1:ℕ) * Real.sqrt (cfgAxisEnergy f.grad))^2 := by
      rw [mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt (cfgAxisEnergy_nonneg f.grad)]
      exact hc
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp hsq
  calc
    _ ≤ _ := hsum.trans hle
    _ ≤ (ε / Real.sqrt (n+1:ℕ)) *
        (Real.sqrt (n+1:ℕ) * Real.sqrt (cfgAxisEnergy f.grad)) :=
      mul_le_mul_of_nonneg_left hc' (by positivity)
    _ = _ := by
      rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.2 hn).ne']

end SUNRigidity
end YMMassGap
