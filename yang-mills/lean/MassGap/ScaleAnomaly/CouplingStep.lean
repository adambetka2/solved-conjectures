module

public import MassGap.ScaleAnomaly.ReflectionLayer

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap YMMassGap.Strings YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift

namespace YMMassGap.ScaleAnomaly

section LinkTurn

variable {E : Type*} [Fintype E]

lemma integral_linkFactor {J : Type*} [Fintype J] (link : J → E)
    (hlink : Function.Injective link) (f : J → SU2 → ℝ) :
    ∫ V : E → SU2, ∏ j, f j (V (link j)) ∂piHaar E = ∏ j, ∫ v, f j v ∂su2Haar := by
  classical
  let F : E → SU2 → ℝ := Function.extend link f fun _ _ => 1
  have hF : ∀ j, F (link j) = f j := fun j => hlink.extend_apply _ _ _
  have hF1 : ∀ e, e ∉ Set.range link → F e = fun _ => 1 := fun e he =>
    Function.extend_apply' _ _ _ (by simpa using he)
  have hprod : ∀ V : E → SU2, ∏ j, f j (V (link j)) = ∏ e, F e (V e) := fun V =>
    Fintype.prod_of_injective link hlink _ _ (fun e he => by rw [hF1 e he]) fun j => by rw [hF]
  simp_rw [hprod]
  unfold piHaar
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  exact (Fintype.prod_of_injective link hlink _ _ (fun e he => by rw [hF1 e he]; simp)
    fun j => by rw [hF]).symm

omit [Fintype E] in
def turn (γ : E → ℝ) (h U : E → SU2) : E → SU2 := fun e => h e * rotPath 0 (γ e) * (h e)⁻¹ * U e

omit [Fintype E] in
lemma rotPath_zero_angle : rotPath 0 0 = 1 := by
  apply Subtype.ext; funext k
  change (rotPath 0 0).1 k = SU2.qone k
  fin_cases k <;> simp [rotPath, SU2.qone]

omit [Fintype E] in
lemma turn_off (γ : E → ℝ) (h U : E → SU2) {e : E} (he : γ e = 0) : turn γ h U e = U e := by
  unfold turn
  rw [he, rotPath_zero_angle, mul_one, mul_inv_cancel, one_mul]

omit [Fintype E] in
lemma turn_neg (γ : E → ℝ) (h U : E → SU2) : turn γ h (turn (fun e => -γ e) h U) = U := by
  funext e
  unfold turn
  have hk : rotPath 0 (γ e) * rotPath 0 (-γ e) = 1 := by
    rw [← QuantumRigidity.LoopEquations.rotPath_add, neg_add_cancel, rotPath_zero_angle]
  calc h e * rotPath 0 (γ e) * (h e)⁻¹ * (h e * rotPath 0 (-γ e) * (h e)⁻¹ * U e)
      = h e * (rotPath 0 (γ e) * rotPath 0 (-γ e)) * (h e)⁻¹ * U e := by group
    _ = U e := by rw [hk]; group

omit [Fintype E] in
lemma measurable_turn (γ : E → ℝ) :
    Measurable fun p : (E → SU2) × (E → SU2) => turn γ p.2 p.1 := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold turn
  have h1 : Measurable fun p : (E → SU2) × (E → SU2) => p.2 e := (measurable_pi_apply e).comp measurable_snd
  have h2 : Measurable fun p : (E → SU2) × (E → SU2) => p.1 e := (measurable_pi_apply e).comp measurable_fst
  exact ((h1.mul measurable_const).mul (continuous_inv.measurable.comp h1)).mul h2

omit [Fintype E] in
lemma measurable_turn_swap (γ : E → ℝ) :
    Measurable fun p : (E → SU2) × (E → SU2) => turn γ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun e => ?_
  unfold turn
  have h1 : Measurable fun p : (E → SU2) × (E → SU2) => p.1 e := (measurable_pi_apply e).comp measurable_fst
  have h2 : Measurable fun p : (E → SU2) × (E → SU2) => p.2 e := (measurable_pi_apply e).comp measurable_snd
  exact ((h1.mul measurable_const).mul (continuous_inv.measurable.comp h1)).mul h2

lemma integral_turn (γ : E → ℝ) (h : E → SU2) (f : (E → SU2) → ℝ) :
    ∫ U, f (turn γ h U) ∂piHaar E = ∫ U, f U ∂piHaar E := by
  have hmp := measurePreserving_piHaar_mul (fun e => h e * rotPath 0 (γ e) * (h e)⁻¹) (fun _ : E => 1)
  rw [← hmp.integral_comp' f]
  congr 1; funext U
  congr 1; funext e
  simp [turn, piMulEquiv]

def turnMean (γ : E → ℝ) (H : (E → SU2) → ℝ) (U : E → SU2) : ℝ := ∫ h, H (turn γ h U) ∂piHaar E

lemma measurable_turnMean (γ : E → ℝ) {H : (E → SU2) → ℝ} (hH : Measurable H) : Measurable (turnMean γ H) :=
  ((hH.comp (measurable_turn γ)).stronglyMeasurable.integral_prod_right' (ν := piHaar E)).measurable

lemma abs_turnMean_le (γ : E → ℝ) {H : (E → SU2) → ℝ} {C : ℝ} (hC : ∀ U, |H U| ≤ C) (U : E → SU2) :
    |turnMean γ H U| ≤ C := by
  unfold turnMean
  have h := norm_integral_le_of_norm_le_const (μ := piHaar E) (C := C)
    (f := fun h => H (turn γ h U)) (ae_of_all _ fun h => hC _)
  simpa using h

lemma abs_mul_le_mul {a b C D : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ D) : |a * b| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

lemma integrable_uncurry_of_bound {F : (E → SU2) → (E → SU2) → ℝ} {c : ℝ}
    (hm : Measurable fun (p : (E → SU2) × (E → SU2)) => F p.1 p.2)
    (hb : ∀ (p : (E → SU2) × (E → SU2)), ‖F p.1 p.2‖ ≤ c) :
    Integrable (Function.uncurry F) ((piHaar E).prod (piHaar E)) := by
  have h1 : AEStronglyMeasurable (Function.uncurry F) ((piHaar E).prod (piHaar E)) := hm.aestronglyMeasurable
  exact Integrable.of_bound h1 c (Filter.Eventually.of_forall hb)

lemma integral_turnMean_mul (γ δ : E → ℝ) (hδ : ∀ h U, turn γ h (turn δ h U) = U) {H K C W : (E → SU2) → ℝ} {cH cK cC : ℝ}
    (hH : Measurable H) (hK : Measurable K) (hC : Measurable C)
    (bH : ∀ U, |H U| ≤ cH) (bK : ∀ U, |K U| ≤ cK) (bC : ∀ U, |C U| ≤ cC)
    (hinv : ∀ h U, K (turn δ h U) = K U)
    (hW : ∀ U, ∫ h, C (turn δ h U) ∂piHaar E = W U) :
    ∫ U, turnMean γ H U * (K U * C U) ∂piHaar E = ∫ U, H U * (K U * W U) ∂piHaar E := by
  let F1 : (E → SU2) → (E → SU2) → ℝ := fun U h => H (turn γ h U) * (K U * C U)
  let F2 : (E → SU2) → (E → SU2) → ℝ := fun h U => H U * (K U * C (turn δ h U))
  have k1 : Measurable fun p : (E → SU2) × (E → SU2) => H (turn γ p.2 p.1) := hH.comp (measurable_turn γ)
  have k2 : Measurable fun p : (E → SU2) × (E → SU2) => K p.1 * C p.1 :=
    (hK.comp measurable_fst).mul (hC.comp measurable_fst)
  have k3 : Measurable fun p : (E → SU2) × (E → SU2) => turn δ p.1 p.2 :=
    measurable_turn_swap δ
  have k4 : Measurable fun p : (E → SU2) × (E → SU2) => C (turn δ p.1 p.2) := hC.comp k3
  have k5 : Measurable fun p : (E → SU2) × (E → SU2) => K p.2 := hK.comp measurable_snd
  have k6 : Measurable fun p : (E → SU2) × (E → SU2) => H p.2 := hH.comp measurable_snd
  have hm1 : Measurable fun p : (E → SU2) × (E → SU2) => F1 p.1 p.2 := k1.mul k2
  have hm2 : Measurable fun p : (E → SU2) × (E → SU2) => F2 p.1 p.2 := k6.mul (k5.mul k4)
  have hb1 : ∀ p : (E → SU2) × (E → SU2), ‖F1 p.1 p.2‖ ≤ cH * (cK * cC) := fun p => by
    rw [Real.norm_eq_abs]
    exact abs_mul_le_mul (bH _) (abs_mul_le_mul (bK _) (bC _))
  have hb2 : ∀ p : (E → SU2) × (E → SU2), ‖F2 p.1 p.2‖ ≤ cH * (cK * cC) := fun p => by
    rw [Real.norm_eq_abs]
    exact abs_mul_le_mul (bH _) (abs_mul_le_mul (bK _) (bC _))
  have hi1 : Integrable (Function.uncurry F1) ((piHaar E).prod (piHaar E)) :=
    integrable_uncurry_of_bound hm1 hb1
  have hi2 : Integrable (Function.uncurry F2) ((piHaar E).prod (piHaar E)) :=
    integrable_uncurry_of_bound hm2 hb2
  have s1 : ∀ U, turnMean γ H U * (K U * C U) = ∫ h, F1 U h ∂piHaar E := fun U =>
    (integral_mul_const (K U * C U) fun h => H (turn γ h U)).symm
  have s2 : ∀ h, ∫ U, F1 U h ∂piHaar E = ∫ U, F2 h U ∂piHaar E := fun h => by
    rw [← integral_turn δ h (fun U => F1 U h)]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [F1, F2]
    rw [hδ, hinv]
  have s3 : ∀ U, ∫ h, F2 h U ∂piHaar E = H U * (K U * W U) := fun U => by
    simp only [F2]
    rw [integral_const_mul, integral_const_mul, hW]
  rw [integral_congr_ae (ae_of_all _ s1), integral_integral_swap hi1, integral_congr_ae (ae_of_all _ s2),
    integral_integral_swap hi2, integral_congr_ae (ae_of_all _ s3)]

end LinkTurn

section SequenceBound

lemma first_le_of_log_convex {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (hcs : ∀ n, a (n + 1) ^ 2 ≤ a (n + 2) * a n)
    {B : ℝ} (hB : ∀ n, a n ≤ B) : a 1 ≤ a 0 := by
  by_contra hlt
  push Not at hlt
  have ha1 : 0 < a 1 := lt_of_le_of_lt (h0 0) hlt
  have ha0 : 0 < a 0 := by
    refine lt_of_le_of_ne (h0 0) fun h => ?_
    have h1 := hcs 0
    rw [← h, mul_zero] at h1
    nlinarith
  set ρ : ℝ := a 1 / a 0
  have hρ : 1 < ρ := (one_lt_div ha0).mpr hlt
  have hstep : ∀ n, 0 < a n ∧ ρ * a n ≤ a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨ha0, by simp only [ρ]; rw [div_mul_cancel₀ _ ha0.ne']⟩
    | succ n ih =>
      obtain ⟨hn, hr⟩ := ih
      have hpos : 0 < a (n + 1) := lt_of_lt_of_le (mul_pos (by linarith) hn) hr
      refine ⟨hpos, ?_⟩
      have h1 := hcs n
      have h2 : ρ * a (n + 1) * a n ≤ a (n + 2) * a n := by
        calc ρ * a (n + 1) * a n = (ρ * a n) * a (n + 1) := by ring
          _ ≤ a (n + 1) * a (n + 1) := mul_le_mul_of_nonneg_right hr hpos.le
          _ = a (n + 1) ^ 2 := by ring
          _ ≤ _ := h1
      exact le_of_mul_le_mul_right h2 hn
  have hgrow : ∀ n, ρ ^ n * a 0 ≤ a n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc ρ ^ (n + 1) * a 0 = ρ * (ρ ^ n * a 0) := by ring
        _ ≤ ρ * a n := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := (hstep n).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / a 0) hρ
  have h1 := (hgrow n).trans (hB n)
  rw [div_lt_iff₀ ha0] at hn
  linarith

end SequenceBound

section CouplingStep

variable {L M : ℕ} [NeZero L] [NeZero (2 * M)]

lemma exists_bound {L T : ℕ} {f : Config4 L T → ℝ} (hf : Continuous f) : ∃ C, ∀ U, |f U| ≤ C := by
  obtain ⟨U0, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨|f U0|, fun U => h (Set.mem_univ U)⟩

structure UpperFn (H : Config4 L (2 * M) → ℝ) : Prop where
  meas : Measurable H
  bdd : ∃ C, ∀ U, |H U| ≤ C
  dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → H U = H V
  gauge : ∀ g U, H (gaugeTransform4 g U) = H U

abbrev mirror (hM : 2 ≤ M) : Config4 L (2 * M) → Config4 L (2 * M) :=
  thetaLinkPlane (by omega : 1 ≤ M)

lemma mirror_mp (hM : 2 ≤ M) : MeasurePreserving (linkTimeReflectEquiv (L := L)
    (thetaLinkTime (by omega : 1 ≤ M)) (thetaLinkTime_involutive (by omega : 1 ≤ M))
    (thetaLinkTime_step (by omega : 1 ≤ M))) (configHaar4 L (2 * M)) (configHaar4 L (2 * M)) :=
  measurePreserving_linkTimeReflect _ _ _

lemma mirror_meas (hM : 2 ≤ M) : Measurable (mirror (L := L) hM) :=
  (linkTimeReflectEquiv (thetaLinkTime (by omega : 1 ≤ M)) (thetaLinkTime_involutive (by omega : 1 ≤ M))
    (thetaLinkTime_step (by omega : 1 ≤ M))).measurable

lemma mirror_mirror (hM : 2 ≤ M) (U : Config4 L (2 * M)) : mirror hM (mirror hM U) = U :=
  linkTimeReflect_involutive (thetaLinkTime_involutive _) (thetaLinkTime_step _) U

lemma integral_mirror (hM : 2 ≤ M) (f : Config4 L (2 * M) → ℝ) :
    ∫ U, f (mirror hM U) ∂configHaar4 L (2 * M) = ∫ U, f U ∂configHaar4 L (2 * M) :=
  (mirror_mp hM).integral_comp' f

lemma UpperFn.mirror_congr (hM : 2 ≤ M) {H : Config4 L (2 * M) → ℝ} (hH : UpperFn H)
    {U V : Config4 L (2 * M)} (h : ∀ e, ¬isCrossLink e → U e = V e) :
    H (mirror hM U) = H (mirror hM V) := hH.dep _ _ (theta_congr hM h)

def crossWeight (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) (U : Config4 L (2 * M)) : ℝ :=
  ∏ j, classFn β (w j) (plaqTrace (crossPlaq hM j) U)

lemma continuous_crossWeight (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) :
    Continuous (crossWeight (L := L) hM β w) :=
  continuous_finsetProd _ fun _ _ => (continuous_classFn _ _).comp (continuous_plaqTrace _)

lemma crossWeight_mirror (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) (U : Config4 L (2 * M)) :
    crossWeight hM β w (mirror hM U) = crossWeight hM β w U := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [plaqTrace_theta, reflPlaq_cross hM (crossPlaq_isCr hM j)]

def upWeight (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) (U : Config4 L (2 * M)) : ℝ :=
  ∏ a ∈ Finset.univ.filter isUp, classFn β (α a) (plaqTrace a U)

lemma continuous_upWeight (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) : Continuous (upWeight (L := L) (M := M) β α) :=
  continuous_finsetProd _ fun _ _ => (continuous_classFn _ _).comp (continuous_plaqTrace _)

lemma upWeight_pos (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) (U : Config4 L (2 * M)) : 0 < upWeight β α U :=
  Finset.prod_pos fun _ _ => classFn_pos _ _ _

lemma upWeight_upper (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) : UpperFn (upWeight (L := L) (M := M) β α) :=
  ⟨(continuous_upWeight β α).measurable, exists_bound (continuous_upWeight β α),
    fun U V h => Finset.prod_congr rfl fun a ha => by rw [isUp_dep (Finset.mem_filter.mp ha).2 h],
    fun g U => Finset.prod_congr rfl fun a _ => by rw [plaqTrace_gauge]⟩

lemma angleWeight_split (hM : 2 ≤ M) (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) (U : Config4 L (2 * M)) :
    angleWeight β α U = upWeight β α U * upWeight β (α ∘ reflPlaq (by omega : 1 ≤ M)) (mirror hM U) *
      crossWeight hM β (fun j => α (crossPlaq hM j)) U := by
  unfold angleWeight
  rw [prod_plaq_split hM, prod_cross hM]
  congr 2
  exact Finset.prod_congr rfl fun a _ => by rw [plaqTrace_theta]; rfl

def layerForm (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) (H K : Config4 L (2 * M) → ℝ) : ℝ :=
  ∫ U, H U * K (mirror hM U) * crossWeight hM β w U ∂configHaar4 L (2 * M)

lemma layerForm_comm (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) (H K : Config4 L (2 * M) → ℝ) :
    layerForm hM β w H K = layerForm hM β w K H := by
  unfold layerForm
  rw [← integral_mirror hM]
  congr 1; funext U
  rw [mirror_mirror, crossWeight_mirror]; ring

lemma layerForm_cs (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {H K : Config4 L (2 * M) → ℝ}
    (hH : UpperFn H) (hK : UpperFn K) :
    layerForm hM β (fun _ => 0) H K ^ 2 ≤
      layerForm hM β (fun _ => 0) H H * layerForm hM β (fun _ => 0) K K := by
  let W : Config4 L (2 * M) → ℝ := upWeight β fun _ => 0
  have hWpos : ∀ U, 0 < W U := upWeight_pos β _
  have hWup : UpperFn W := upWeight_upper β _
  have hWc : Continuous fun U => (W U)⁻¹ := (continuous_upWeight β _).inv₀ fun U => (hWpos U).ne'
  have hdiv : ∀ {H : Config4 L (2 * M) → ℝ}, UpperFn H → UpperFn (fun U => H U * (W U)⁻¹) := by
    intro H hH
    obtain ⟨C, hC⟩ := hH.bdd
    obtain ⟨D, hD⟩ := exists_bound hWc
    exact ⟨hH.meas.mul hWc.measurable, ⟨C * D, fun U => abs_mul_le_mul (hC U) (hD U)⟩,
      fun U V h => by rw [hH.dep U V h, hWup.dep U V h], fun g U => by rw [hH.gauge g U, hWup.gauge g U]⟩
  have hform : ∀ H K : Config4 L (2 * M) → ℝ,
      wilsonExpect4 L (2 * M) β (fun U => H U * (W U)⁻¹ * (K (mirror hM U) * (W (mirror hM U))⁻¹)) =
      (wilsonPartition4 L (2 * M) β)⁻¹ * layerForm hM β (fun _ => 0) H K := by
    intro H K
    unfold wilsonExpect4 layerForm
    congr 2; funext U
    beta_reduce
    rw [wilsonWeight4_eq_angle, angleWeight_split hM]
    have e1 : W U ≠ 0 := (hWpos U).ne'
    have e2 : W (mirror hM U) ≠ 0 := (hWpos _).ne'
    change _ * (W U * W (mirror hM U) * _) = _
    field_simp
  have hH' := hdiv hH
  have hK' := hdiv hK
  have h := wilson4D_periodic_link_rp_cauchy_schwarz L M hM hβ hH'.meas hH'.bdd hH'.dep hH'.gauge
    hK'.meas hK'.bdd hK'.dep hK'.gauge
  have hZ : 0 < (wilsonPartition4 L (2 * M) β)⁻¹ := inv_pos.mpr (wilsonPartition4_pos _ _ β)
  have h1 := hform H K
  have h2 := hform H H
  have h3 := hform K K
  rw [h1, h2, h3] at h
  refine le_of_mul_le_mul_left ?_ (pow_pos hZ 2)
  nlinarith [h]

lemma layerForm_self_nonneg (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {H : Config4 L (2 * M) → ℝ}
    (hH : UpperFn H) : 0 ≤ layerForm hM β (fun _ => 0) H H := by
  have hone : UpperFn (fun _ : Config4 L (2 * M) => (1 : ℝ)) :=
    ⟨measurable_const, ⟨1, fun _ => by simp⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have h1 := layerForm_cs hM hβ hH hone
  have h2 : 0 < layerForm hM β (fun _ => 0) (fun _ : Config4 L (2 * M) => (1 : ℝ)) (fun _ => 1) := by
    unfold layerForm
    simp only [one_mul]
    exact integral_config_pos (continuous_crossWeight hM β _) fun U => Finset.prod_pos fun _ _ => classFn_pos _ _ _
  by_contra hneg
  push Not at hneg
  nlinarith [sq_nonneg (layerForm hM β (fun _ => 0) H (fun _ => 1)), mul_neg_of_neg_of_pos hneg h2]

def linkAngle (hM : 2 ≤ M) (w : CrossIdx L → ℝ) : Link4 L (2 * M) → ℝ :=
  Function.extend (crossLink hM) w fun _ => 0

lemma linkAngle_cross (hM : 2 ≤ M) (w : CrossIdx L → ℝ) (j : CrossIdx L) :
    linkAngle hM w (crossLink hM j) = w j := (crossLink_injective hM).extend_apply _ _ _

lemma linkAngle_off (hM : 2 ≤ M) (w : CrossIdx L → ℝ) {e : Link4 L (2 * M)} (he : ¬isCrossLink e) :
    linkAngle hM w e = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact he (crossLink_mem hM j))

lemma UpperFn.turnMean (γ : Link4 L (2 * M) → ℝ) {H : Config4 L (2 * M) → ℝ} (hH : UpperFn H) :
    UpperFn (turnMean γ H) := by
  obtain ⟨C, hC⟩ := hH.bdd
  refine ⟨measurable_turnMean γ hH.meas, ⟨C, abs_turnMean_le γ hC⟩, fun U V h => ?_, fun g U => ?_⟩
  · unfold ScaleAnomaly.turnMean
    congr 1; funext k
    refine hH.dep _ _ fun e he => ?_
    unfold turn
    rw [h e he]
  · unfold ScaleAnomaly.turnMean
    have hmp := measurePreserving_piHaar_mul (fun e : Link4 L (2 * M) => g e.1) (fun _ => 1)
    rw [← hmp.integral_comp' (fun k => H (turn γ k (gaugeTransform4 g U)))]
    congr 1; funext k
    rw [← hH.gauge g (turn γ k U)]
    congr 1; funext e
    simp only [turn, gaugeTransform4, piMulEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_one]
    group

lemma integral_crossWeight_turn (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) (U : Config4 L (2 * M)) :
    ∫ h, crossWeight hM β (fun _ => 0) (turn (fun e => -linkAngle hM w e) h U) ∂piHaar (Link4 L (2 * M)) =
      crossWeight hM β w U := by
  let f : CrossIdx L → SU2 → ℝ := fun j v =>
    Real.exp (β * SU2.normTrace (v * rotPath 0 (-w j) * v⁻¹ * (U (crossLink hM j) * crossStaple hM j U)))
  have hpt : ∀ h : Link4 L (2 * M) → SU2,
      crossWeight hM β (fun _ => 0) (turn (fun e => -linkAngle hM w e) h U) = ∏ j, f j (h (crossLink hM j)) := by
    intro h
    have hoff : ∀ e, ¬isCrossLink e → turn (fun e => -linkAngle hM w e) h U e = U e := fun e he =>
      turn_off _ h U (by rw [linkAngle_off hM w he, neg_zero])
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [classFn_zero, plaqTrace_cross, crossStaple_congr hM j hoff]
    unfold turn
    beta_reduce
    rw [linkAngle_cross, mul_assoc]
  simp_rw [hpt]
  rw [integral_linkFactor (crossLink hM) (crossLink_injective hM) f]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [f]
  rw [class_integral, classFn_neg, plaqTrace_cross]

lemma layerForm_turnMean (hM : 2 ≤ M) (β : ℝ) (w : CrossIdx L → ℝ) {H K : Config4 L (2 * M) → ℝ}
    (hH : UpperFn H) (hK : UpperFn K) :
    layerForm hM β (fun _ => 0) (turnMean (linkAngle hM w) H) K = layerForm hM β w H K := by
  obtain ⟨CH, hCH⟩ := hH.bdd
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨CC, hCC⟩ := exists_bound (continuous_crossWeight (L := L) hM β fun _ => 0)
  have h := integral_turnMean_mul (linkAngle hM w) (fun e => -linkAngle hM w e) (turn_neg _) (K := fun U => K (mirror hM U)) hH.meas
    (hK.meas.comp (mirror_meas hM)) (continuous_crossWeight hM β fun _ => 0).measurable hCH
    (fun U => hCK _) hCC
    (fun h U => hK.mirror_congr hM fun e he => turn_off _ h U (by rw [linkAngle_off hM w he, neg_zero]))
    (integral_crossWeight_turn hM β w)
  unfold layerForm
  simp_rw [mul_assoc]
  exact h

lemma layerForm_contract (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) (w : CrossIdx L → ℝ)
    {H : Config4 L (2 * M) → ℝ} (hH : UpperFn H) :
    layerForm hM β (fun _ => 0) (turnMean (linkAngle hM w) H) (turnMean (linkAngle hM w) H) ≤
      layerForm hM β (fun _ => 0) H H := by
  let T := turnMean (linkAngle (L := L) hM w)
  let Q := layerForm (L := L) hM β fun _ => 0
  obtain ⟨C, hC⟩ := hH.bdd
  obtain ⟨D, hD⟩ := exists_bound (continuous_crossWeight (L := L) hM β fun _ => 0)
  have hiter : ∀ n, UpperFn (T^[n] H) ∧ ∀ U, |T^[n] H U| ≤ C := by
    intro n
    induction n with
    | zero => exact ⟨hH, hC⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.1.turnMean _, abs_turnMean_le _ ih.2⟩
  have hsa : ∀ {F K : Config4 L (2 * M) → ℝ}, UpperFn F → UpperFn K → Q (T F) K = Q (T K) F := by
    intro F K hF hK
    change layerForm hM β (fun _ => 0) (turnMean _ F) K = layerForm hM β (fun _ => 0) (turnMean _ K) F
    rw [layerForm_turnMean hM β w hF hK, layerForm_turnMean hM β w hK hF, layerForm_comm]
  refine first_le_of_log_convex (a := fun n => Q (T^[n] H) (T^[n] H)) (B := C * C * D)
    (fun n => layerForm_self_nonneg hM hβ (hiter n).1) (fun n => ?_) fun n => ?_
  · have hF := (hiter n).1
    have h1 : Q (T^[n + 1] H) (T^[n + 1] H) = Q (T^[n + 2] H) (T^[n] H) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hsa hF (hF.turnMean _)
    change Q (T^[n + 1] H) (T^[n + 1] H) ^ 2 ≤ _
    rw [h1]
    exact layerForm_cs hM hβ (hiter (n + 2)).1 hF
  · have h := norm_integral_le_of_norm_le_const (μ := configHaar4 L (2 * M)) (C := C * C * D)
      (f := fun U => T^[n] H U * T^[n] H (mirror hM U) * crossWeight hM β (fun _ => 0) U)
      (ae_of_all _ fun U => abs_mul_le_mul (abs_mul_le_mul ((hiter n).2 U) ((hiter n).2 _)) (hD U))
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h

def symUp {ι : Type*} (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) (a : Plaq4 L (2 * M)) : ι :=
  if isCr a then o else if isUp a then q a else q (reflPlaq (by omega : 1 ≤ M) a)

def reflPattern {ι : Type*} (hM : 2 ≤ M) (q : Plaq4 L (2 * M) → ι) : Plaq4 L (2 * M) → ι :=
  q ∘ reflPlaq (by omega : 1 ≤ M)

lemma symUp_up {ι : Type*} (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) {a : Plaq4 L (2 * M)}
    (h : isUp a) : symUp hM o q a = q a := by
  have h1 : ¬isCr a := fun hc => not_isUp_of_isCr hM hc h
  simp [symUp, h1, h]

lemma symUp_refl {ι : Type*} (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) {a : Plaq4 L (2 * M)}
    (h : isUp a) : symUp hM o q (reflPlaq (by omega : 1 ≤ M) a) = q a := by
  have h2 := (isUp_refl hM (reflPlaq (by omega : 1 ≤ M) a)).mp (by rwa [reflPlaq_involutive])
  simp [symUp, h2.1, h2.2, reflPlaq_involutive]

lemma symUp_cr {ι : Type*} (hM : 2 ≤ M) (o : ι) (q : Plaq4 L (2 * M) → ι) {a : Plaq4 L (2 * M)}
    (h : isCr a) : symUp hM o q a = o := by simp [symUp, h]

lemma anglePartition_symUp (hM : 2 ≤ M) (β : ℝ) (α : Plaq4 L (2 * M) → ℝ) :
    anglePartition β (symUp hM 0 α) = layerForm hM β (fun _ => 0) (upWeight β α) (upWeight β α) := by
  have h1 : ∀ U : Config4 L (2 * M), upWeight β (symUp hM 0 α) U = upWeight β α U := fun U =>
    Finset.prod_congr rfl fun a ha => by rw [symUp_up hM 0 α (Finset.mem_filter.mp ha).2]
  have h2 : ∀ U : Config4 L (2 * M),
      upWeight β (symUp hM 0 α ∘ reflPlaq (by omega : 1 ≤ M)) U = upWeight β α U := fun U =>
    Finset.prod_congr rfl fun a ha => by
      rw [Function.comp_apply, symUp_refl hM 0 α (Finset.mem_filter.mp ha).2]
  have h3 : (fun j => symUp hM 0 α (crossPlaq hM j)) = fun _ : CrossIdx L => (0 : ℝ) := by
    funext j; exact symUp_cr hM 0 α (crossPlaq_isCr hM j)
  unfold anglePartition layerForm
  congr 1; funext U
  rw [angleWeight_split hM, h1, h2, h3]

theorem angle_reflection_step (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) (α : Plaq4 L (2 * M) → ℝ) :
    anglePartition β α ^ 2 ≤
      anglePartition β (symUp hM 0 α) * anglePartition β (symUp hM 0 (reflPattern hM α)) := by
  let w : CrossIdx L → ℝ := fun j => α (crossPlaq hM j)
  have hA : UpperFn (upWeight (L := L) (M := M) β α) := upWeight_upper β α
  have hA' : UpperFn (upWeight (L := L) (M := M) β (reflPattern hM α)) := upWeight_upper β _
  have hZ : anglePartition β α = layerForm hM β (fun _ => 0)
      (turnMean (linkAngle hM w) (upWeight β α)) (upWeight β (reflPattern hM α)) := by
    rw [layerForm_turnMean hM β w hA hA']
    unfold anglePartition layerForm
    congr 1; funext U
    rw [angleWeight_split hM]; rfl
  rw [hZ]
  refine (layerForm_cs hM hβ (hA.turnMean _) hA').trans ?_
  rw [anglePartition_symUp, anglePartition_symUp]
  exact mul_le_mul_of_nonneg_right (layerForm_contract hM hβ w hA) (layerForm_self_nonneg hM hβ hA')

end CouplingStep

end YMMassGap.ScaleAnomaly
