module

public import MassGap.Strings.Loops
public import MassGap.PlaquetteDecay.AllBetaPositivity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Filter MeasureTheory Topology
open YMMassGap

namespace YMMassGap.ScaleAnomaly

def wilsonAction4Wrap {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) : ℝ :=
  β * ∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
    SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) ⟨μ.val, by omega⟩ 3)

lemma wilsonAction4_periodic_split {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) (U : Config4 L (2 * M)) :
    wilsonAction4 β U =
      wilsonOpenAction4Upper β U +
      wilsonOpenAction4Upper β (thetaLinkPlane hM U) +
      (wilsonOpenAction4Cross hM β U + wilsonAction4Wrap hM β U) := by
  have hopen := wilsonOpenAction4_split hM β U
  have hdiff : wilsonAction4 β U = wilsonOpenAction4 β U + wilsonAction4Wrap hM β U := by
    unfold wilsonAction4 wilsonOpenAction4 wilsonAction4Wrap
    rw [← mul_add]
    congr 1
    have hwrap_eq :
        (∑ s : Fin L × Fin L × Fin L, ∑ μ : Fin 3,
          SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩)
            ⟨μ.val, by omega⟩ 3)) =
        ∑ x : Site4 L (2 * M), ∑ p ∈ plaqPairs4,
          if ¬(p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1) then
            SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      have hinner : ∀ (μ : Fin 4),
          (∑ x : Site4 L (2 * M),
            if x.2.2.2.val = 2 * M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
          ∑ s : Fin L × Fin L × Fin L,
            SU2.normTrace (plaquetteHol4 U (s.1, s.2.1, s.2.2, ⟨2 * M - 1, by omega⟩) μ 3) := by
        intro μ
        let tLast : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
        have hif : ∀ x : Site4 L (2 * M),
            (if x.2.2.2.val = 2 * M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
            if x.2.2.2 = tLast then SU2.normTrace (plaquetteHol4 U x μ 3) else 0 := fun x =>
          if_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ rfl rfl
        simp_rw [hif]
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [Finset.sum_ite_eq', tLast]
      have hplaq_list : plaqPairs4 =
          {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hplaq_list]
      have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
      have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
        Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton]
      have hcond_eq : ∀ (x : Site4 L (2 * M)) (μ : Fin 4),
          (if ¬((3 : Fin 4).val < 3 ∨ x.2.2.2.val < 2 * M - 1) then
              SU2.normTrace (plaquetteHol4 U x μ 3) else 0) =
          (if x.2.2.2.val = 2 * M - 1 then SU2.normTrace (plaquetteHol4 U x μ 3) else 0) := by
        intro x μ
        have hxt := x.2.2.2.isLt
        have h3 : ¬((3 : Fin 4).val < 3) := by decide
        have hiff : ¬((3 : Fin 4).val < 3 ∨ x.2.2.2.val < 2 * M - 1) ↔ x.2.2.2.val = 2 * M - 1 := by
          simp only [h3, false_or]; omega
        exact if_congr hiff rfl rfl
      have h01 : ((1 : Fin 4).val < 3) := by decide
      have h02 : ((2 : Fin 4).val < 3) := by decide
      simp only [h01, h02, true_or, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, zero_add,
        hcond_eq, hinner]
      rw [Finset.sum_comm, Fin.sum_univ_three]
      have h0 : (⟨(0 : Fin 3).val, by omega⟩ : Fin 4) = 0 := rfl
      have h1 : (⟨(1 : Fin 3).val, by omega⟩ : Fin 4) = 1 := rfl
      have h2 : (⟨(2 : Fin 3).val, by omega⟩ : Fin 4) = 2 := rfl
      simp only [h0, h1, h2]
      ring
    rw [hwrap_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : p.2.val < 3 ∨ x.2.2.2.val < 2 * M - 1 <;> simp [hc]
  linarith

lemma wilson4D_site_rp_cauchy_schwarz (L M : ℕ) [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (β : ℝ) {F G : Config4 L (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → F U = F V)
    (hG_meas : Measurable G) (hG_bd : ∃ C, ∀ U, |G U| ≤ C)
    (hG_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → G U = G V) :
    (wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkSite hM U))) ^ 2 ≤
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkSite hM U)) *
      wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkSite hM U)) := by
  have hθ_mp : MeasurePreserving (linkTimeReflectEquiv (thetaSite hM)
      (thetaSite_involutive hM) (thetaSite_step hM)) (configHaar4 L (2 * M)) (configHaar4 L (2 * M)) :=
    measurePreserving_linkTimeReflect (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)
  have hθ_meas : Measurable (thetaLinkSite (L := L) hM) :=
    (linkTimeReflectEquiv (thetaSite hM) (thetaSite_involutive hM) (thetaSite_step hM)).measurable
  have hθ_inv : ∀ U : Config4 L (2 * M), thetaLinkSite hM (thetaLinkSite hM U) = U :=
    linkTimeReflect_involutive (thetaSite_involutive hM) (thetaSite_step hM)
  have hθ_act : ∀ U : Config4 L (2 * M), wilsonWeight4 β (thetaLinkSite hM U) = wilsonWeight4 β U := fun U => by
    unfold wilsonWeight4
    rw [thetaLinkSite, wilsonAction4_linkTimeReflect (thetaSite_involutive hM) (thetaSite_step hM)]
  have hsymm : wilsonExpect4 L (2 * M) β (fun U => G U * F (thetaLinkSite hM U)) =
      wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkSite hM U)) := by
    unfold wilsonExpect4
    congr 1
    rw [← hθ_mp.integral_comp' (fun U => G U * F (thetaLinkSite hM U) * wilsonWeight4 β U)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change G (thetaLinkSite hM U) * F (thetaLinkSite hM (thetaLinkSite hM U)) *
        wilsonWeight4 β (thetaLinkSite hM U) = _
    rw [hθ_inv, hθ_act]; ring
  rcases hF_bd with ⟨CF, hCF⟩; rcases hG_bd with ⟨CG, hCG⟩
  have hWcont : Continuous (wilsonWeight4 (L := L) (T := 2 * M) β) := by
    unfold wilsonWeight4 wilsonAction4
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
      continuous_finsetSum plaqPairs4 fun p _ => SU2.continuous_normTrace.comp
        (continuous_plaquetteHol4 (L := L) (T := 2 * M) x p.1 p.2)))
  obtain ⟨U0, _, hWmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcont.continuousOn
  have hInt : ∀ (A B : Config4 L (2 * M) → ℝ) (CA CB : ℝ),
      Measurable A → (∀ U, |A U| ≤ CA) → Measurable B → (∀ U, |B U| ≤ CB) →
      Integrable (fun U => A U * B (thetaLinkSite hM U) * wilsonWeight4 β U) (configHaar4 L (2 * M)) := by
    intro A B CA CB hAm hAb hBm hBb
    refine Integrable.of_bound ((hAm.mul (hBm.comp hθ_meas)).mul hWcont.measurable).aestronglyMeasurable
      (max CA 0 * max CB 0 * wilsonWeight4 β U0) (ae_of_all _ fun U => ?_)
    have hWpos : 0 < wilsonWeight4 β U := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hWpos]
    have h1 : |A U| * |B (thetaLinkSite hM U)| ≤ max CA 0 * max CB 0 :=
      mul_le_mul ((hAb U).trans (le_max_left CA 0)) ((hBb (thetaLinkSite hM U)).trans (le_max_left CB 0))
        (abs_nonneg _) (le_max_right CA 0)
    exact mul_le_mul h1 (hWmax (Set.mem_univ U)) hWpos.le (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hquad : ∀ t : ℝ, 0 ≤
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkSite hM U)) +
      2 * t * wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkSite hM U)) +
      t ^ 2 * wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkSite hM U)) := by
    intro t
    have hrp := wilson4D_site_reflection_positive L M hM β (F := fun U => F U + t * G U)
      (hF_meas.add (measurable_const.mul hG_meas))
      ⟨max CF 0 + |t| * max CG 0, fun U => by
        calc |F U + t * G U| ≤ |F U| + |t * G U| := abs_add_le _ _
          _ = |F U| + |t| * |G U| := by rw [abs_mul]
          _ ≤ max CF 0 + |t| * max CG 0 :=
              add_le_add ((hCF U).trans (le_max_left _ _))
                (mul_le_mul_of_nonneg_left ((hCG U).trans (le_max_left _ _)) (abs_nonneg t))⟩
      (fun U V hUV => by rw [hF_dep U V hUV, hG_dep U V hUV])
    have hexpand : wilsonExpect4 L (2 * M) β
        (fun U => (F U + t * G U) * (F (thetaLinkSite hM U) + t * G (thetaLinkSite hM U))) =
        wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkSite hM U)) +
        t * wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkSite hM U)) +
        t * wilsonExpect4 L (2 * M) β (fun U => G U * F (thetaLinkSite hM U)) +
        t ^ 2 * wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkSite hM U)) := by
      unfold wilsonExpect4
      have hFF := hInt F F CF CF hF_meas hCF hF_meas hCF
      have hFG := hInt F G CF CG hF_meas hCF hG_meas hCG
      have hGF := hInt G F CG CF hG_meas hCG hF_meas hCF
      have hGG := hInt G G CG CG hG_meas hCG hG_meas hCG
      have hpt : (fun U => (F U + t * G U) * (F (thetaLinkSite hM U) + t * G (thetaLinkSite hM U)) *
            wilsonWeight4 β U) =
          fun U => (F U * F (thetaLinkSite hM U) * wilsonWeight4 β U +
            t * (F U * G (thetaLinkSite hM U) * wilsonWeight4 β U)) +
            (t * (G U * F (thetaLinkSite hM U) * wilsonWeight4 β U) +
            t ^ 2 * (G U * G (thetaLinkSite hM U) * wilsonWeight4 β U)) := by funext U; ring
      have ha1 := integral_add hFF (hFG.const_mul t)
      have ha2 := integral_add (hGF.const_mul t) (hGG.const_mul (t ^ 2))
      have ha3 := integral_add (hFF.add (hFG.const_mul t)) ((hGF.const_mul t).add (hGG.const_mul (t ^ 2)))
      dsimp only [Pi.add_apply] at ha1 ha2 ha3
      rw [hpt, ha3, ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hexpand, hsymm] at hrp
    linarith
  set a := wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkSite hM U))
  set b := wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkSite hM U))
  set c := wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkSite hM U))
  have ha : 0 ≤ a := wilson4D_site_reflection_positive L M hM β hF_meas ⟨CF, hCF⟩ hF_dep
  have hc : 0 ≤ c := wilson4D_site_reflection_positive L M hM β hG_meas ⟨CG, hCG⟩ hG_dep
  by_cases hc0 : c = 0
  · rw [hc0]
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [hc0] at h1
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    simp [hb0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hquad (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hcpos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨h3, _⟩ | ⟨_, h4⟩ <;> linarith

lemma wilson4D_periodic_link_rp_cauchy_schwarz (L M : ℕ) [NeZero L] (hM2 : 2 ≤ M)
    [NeZero (2 * M)] {β : ℝ} (hβ : 0 ≤ β) {F G : Config4 L (2 * M) → ℝ}
    (hF_meas : Measurable F) (hF_bd : ∃ C, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → F U = F V)
    (hF_ginv : ∀ g U, F (gaugeTransform4 g U) = F U)
    (hG_meas : Measurable G) (hG_bd : ∃ C, ∀ U, |G U| ≤ C)
    (hG_dep : ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → G U = G V)
    (hG_ginv : ∀ g U, G (gaugeTransform4 g U) = G U) :
    (wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkPlane (by omega : 1 ≤ M) U))) ^ 2 ≤
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane (by omega : 1 ≤ M) U)) *
      wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkPlane (by omega : 1 ≤ M) U)) := by
  have hM : 1 ≤ M := by omega
  have hθ_mp : MeasurePreserving (linkTimeReflectEquiv (thetaLinkTime hM)
      (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)) (configHaar4 L (2 * M)) (configHaar4 L (2 * M)) :=
    measurePreserving_linkTimeReflect (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)
  have hθ_meas : Measurable (thetaLinkPlane (L := L) hM) :=
    (linkTimeReflectEquiv (thetaLinkTime hM) (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)).measurable
  have hθ_inv : ∀ U : Config4 L (2 * M), thetaLinkPlane hM (thetaLinkPlane hM U) = U :=
    linkTimeReflect_involutive (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)
  have hθ_act : ∀ U : Config4 L (2 * M), wilsonWeight4 β (thetaLinkPlane hM U) = wilsonWeight4 β U := fun U => by
    unfold wilsonWeight4
    rw [thetaLinkPlane, wilsonAction4_linkTimeReflect (thetaLinkTime_involutive hM) (thetaLinkTime_step hM)]
  have hsymm : wilsonExpect4 L (2 * M) β (fun U => G U * F (thetaLinkPlane hM U)) =
      wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkPlane hM U)) := by
    unfold wilsonExpect4
    congr 1
    rw [← hθ_mp.integral_comp' (fun U => G U * F (thetaLinkPlane hM U) * wilsonWeight4 β U)]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change G (thetaLinkPlane hM U) * F (thetaLinkPlane hM (thetaLinkPlane hM U)) *
        wilsonWeight4 β (thetaLinkPlane hM U) = _
    rw [hθ_inv, hθ_act]; ring
  rcases hF_bd with ⟨CF, hCF⟩; rcases hG_bd with ⟨CG, hCG⟩
  have hWcont : Continuous (wilsonWeight4 (L := L) (T := 2 * M) β) := by
    unfold wilsonWeight4 wilsonAction4
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum Finset.univ fun x _ =>
      continuous_finsetSum plaqPairs4 fun p _ => SU2.continuous_normTrace.comp
        (continuous_plaquetteHol4 (L := L) (T := 2 * M) x p.1 p.2)))
  obtain ⟨U0, _, hWmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hWcont.continuousOn
  have hInt : ∀ (A B : Config4 L (2 * M) → ℝ) (CA CB : ℝ),
      Measurable A → (∀ U, |A U| ≤ CA) → Measurable B → (∀ U, |B U| ≤ CB) →
      Integrable (fun U => A U * B (thetaLinkPlane hM U) * wilsonWeight4 β U) (configHaar4 L (2 * M)) := by
    intro A B CA CB hAm hAb hBm hBb
    refine Integrable.of_bound ((hAm.mul (hBm.comp hθ_meas)).mul hWcont.measurable).aestronglyMeasurable
      (max CA 0 * max CB 0 * wilsonWeight4 β U0) (ae_of_all _ fun U => ?_)
    have hWpos : 0 < wilsonWeight4 β U := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hWpos]
    have h1 : |A U| * |B (thetaLinkPlane hM U)| ≤ max CA 0 * max CB 0 :=
      mul_le_mul ((hAb U).trans (le_max_left CA 0)) ((hBb (thetaLinkPlane hM U)).trans (le_max_left CB 0))
        (abs_nonneg _) (le_max_right CA 0)
    exact mul_le_mul h1 (hWmax (Set.mem_univ U)) hWpos.le (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hquad : ∀ t : ℝ, 0 ≤
      wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U)) +
      2 * t * wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkPlane hM U)) +
      t ^ 2 * wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkPlane hM U)) := by
    intro t
    have hrp := PlaquetteDecay.wilson4D_periodic_link_reflection_positive L M hM2 hβ (F := fun U => F U + t * G U)
      (hF_meas.add (measurable_const.mul hG_meas))
      ⟨max CF 0 + |t| * max CG 0, fun U => by
        calc |F U + t * G U| ≤ |F U| + |t * G U| := abs_add_le _ _
          _ = |F U| + |t| * |G U| := by rw [abs_mul]
          _ ≤ max CF 0 + |t| * max CG 0 :=
              add_le_add ((hCF U).trans (le_max_left _ _))
                (mul_le_mul_of_nonneg_left ((hCG U).trans (le_max_left _ _)) (abs_nonneg t))⟩
      (fun U V hUV => by rw [hF_dep U V hUV, hG_dep U V hUV])
      (fun g U => by rw [hF_ginv g U, hG_ginv g U])
    have hexpand : wilsonExpect4 L (2 * M) β
        (fun U => (F U + t * G U) * (F (thetaLinkPlane hM U) + t * G (thetaLinkPlane hM U))) =
        wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U)) +
        t * wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkPlane hM U)) +
        t * wilsonExpect4 L (2 * M) β (fun U => G U * F (thetaLinkPlane hM U)) +
        t ^ 2 * wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkPlane hM U)) := by
      unfold wilsonExpect4
      have hFF := hInt F F CF CF hF_meas hCF hF_meas hCF
      have hFG := hInt F G CF CG hF_meas hCF hG_meas hCG
      have hGF := hInt G F CG CF hG_meas hCG hF_meas hCF
      have hGG := hInt G G CG CG hG_meas hCG hG_meas hCG
      have hpt : (fun U => (F U + t * G U) * (F (thetaLinkPlane hM U) + t * G (thetaLinkPlane hM U)) *
            wilsonWeight4 β U) =
          fun U => (F U * F (thetaLinkPlane hM U) * wilsonWeight4 β U +
            t * (F U * G (thetaLinkPlane hM U) * wilsonWeight4 β U)) +
            (t * (G U * F (thetaLinkPlane hM U) * wilsonWeight4 β U) +
            t ^ 2 * (G U * G (thetaLinkPlane hM U) * wilsonWeight4 β U)) := by funext U; ring
      have ha1 := integral_add hFF (hFG.const_mul t)
      have ha2 := integral_add (hGF.const_mul t) (hGG.const_mul (t ^ 2))
      have ha3 := integral_add (hFF.add (hFG.const_mul t)) ((hGF.const_mul t).add (hGG.const_mul (t ^ 2)))
      dsimp only [Pi.add_apply] at ha1 ha2 ha3
      rw [hpt, ha3, ha1, ha2, integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hexpand, hsymm] at hrp
    linarith
  set a := wilsonExpect4 L (2 * M) β (fun U => F U * F (thetaLinkPlane hM U))
  set b := wilsonExpect4 L (2 * M) β (fun U => F U * G (thetaLinkPlane hM U))
  set c := wilsonExpect4 L (2 * M) β (fun U => G U * G (thetaLinkPlane hM U))
  have ha : 0 ≤ a := PlaquetteDecay.wilson4D_periodic_link_reflection_positive L M hM2 hβ hF_meas ⟨CF, hCF⟩ hF_dep hF_ginv
  have hc : 0 ≤ c := PlaquetteDecay.wilson4D_periodic_link_reflection_positive L M hM2 hβ hG_meas ⟨CG, hCG⟩ hG_dep hG_ginv
  by_cases hc0 : c = 0
  · rw [hc0]
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [hc0] at h1
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    simp [hb0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hquad (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
      field_simp [hcpos.ne']; ring
    rw [h2, div_nonneg_iff] at h1
    rcases h1 with ⟨h3, _⟩ | ⟨_, h4⟩ <;> linarith

def reflHiTuple {M : ℕ} (a : Fin (2 * M) → Fin (2 * M)) : Fin (2 * M) → Fin (2 * M) :=
  fun t => if M ≤ t.val then a t else a ⟨2 * M - 1 - t.val, by omega⟩

def reflLoTuple {M : ℕ} (a : Fin (2 * M) → Fin (2 * M)) : Fin (2 * M) → Fin (2 * M) :=
  fun t => if t.val < M then a t else a ⟨2 * M - 1 - t.val, by omega⟩

def shiftTuple {M : ℕ} [NeZero (2 * M)] (k : ℕ) (a : Fin (2 * M) → Fin (2 * M)) :
    Fin (2 * M) → Fin (2 * M) :=
  fun t => a ⟨(t.val + k) % (2 * M), Nat.mod_lt _ (NeZero.pos (2 * M))⟩

private def leadRun {M : ℕ} (hM : 1 ≤ M) (a : Fin (2 * M) → Fin (2 * M)) : ℕ :=
  ((Finset.range (2 * M + 1)).filter fun r =>
    ∀ j : ℕ, (hj : j < r) → (hjb : j < 2 * M) → a ⟨j, hjb⟩ = a ⟨0, by omega⟩).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj hjb => by
      have hj0 : j = 0 := by omega
      subst hj0; rfl⟩⟩

private lemma leadRun_spec {M : ℕ} (hM : 1 ≤ M) (a : Fin (2 * M) → Fin (2 * M)) :
    1 ≤ leadRun hM a ∧ leadRun hM a ≤ 2 * M ∧
    (∀ j : ℕ, j < leadRun hM a → (hjb : j < 2 * M) → a ⟨j, hjb⟩ = a ⟨0, by omega⟩) := by
  have h1mem : 1 ∈ (Finset.range (2 * M + 1)).filter fun r =>
      ∀ j : ℕ, (hj : j < r) → (hjb : j < 2 * M) → a ⟨j, hjb⟩ = a ⟨0, by omega⟩ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj hjb => by
      congr 1; exact Fin.ext (by dsimp only; omega)⟩
  have hmem := Finset.max'_mem _ ⟨1, h1mem⟩
  have hge1 : 1 ≤ leadRun hM a := Finset.le_max' _ 1 h1mem
  have hfilt := Finset.mem_filter.mp hmem
  exact ⟨hge1, Nat.lt_succ_iff.mp (Finset.mem_range.mp hfilt.1), fun j hj hjb => hfilt.2 j hj hjb⟩

private lemma le_leadRun {M : ℕ} (hM : 1 ≤ M) (a : Fin (2 * M) → Fin (2 * M)) {r : ℕ}
    (hr : r ≤ 2 * M) (h : ∀ j : ℕ, j < r → (hjb : j < 2 * M) → a ⟨j, hjb⟩ = a ⟨0, by omega⟩) :
    r ≤ leadRun hM a :=
  Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj hjb => h j hj hjb⟩)

private lemma prod_reflHi_mul_reflLo {M : ℕ} (f : Fin (2 * M) → ℝ) (a : Fin (2 * M) → Fin (2 * M)) :
    (∏ t : Fin (2 * M), f (reflHiTuple a t)) * (∏ t : Fin (2 * M), f (reflLoTuple a t)) =
      (∏ t : Fin (2 * M), f (a t)) ^ 2 := by
  let rev : Fin (2 * M) ≃ Fin (2 * M) :=
    { toFun := fun t => ⟨2 * M - 1 - t.val, by omega⟩
      invFun := fun t => ⟨2 * M - 1 - t.val, by omega⟩
      left_inv := fun t => Fin.ext (by have := t.isLt; dsimp only; omega)
      right_inv := fun t => Fin.ext (by have := t.isLt; dsimp only; omega) }
  have hsplit : ∀ g : Fin (2 * M) → ℝ,
      (∏ t : Fin (2 * M), g t) =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => M ≤ t.val), g t) *
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => ¬M ≤ t.val), g t) := fun g =>
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (2 * M) => M ≤ t.val) g).symm
  have hhi_neg :
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => ¬M ≤ t.val), f (reflHiTuple a t)) =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => M ≤ t.val), f (a t)) := by
    refine Finset.prod_nbij (fun t => rev t) ?_ ?_ ?_ ?_
    · intro t ht
      have hlt : t.val < M := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change M ≤ 2 * M - 1 - t.val; omega⟩
    · intro x _ y _ hxy; exact rev.injective hxy
    · intro y hy
      have hge : M ≤ y.val := (Finset.mem_filter.mp hy).2
      have hyl := y.isLt
      refine ⟨rev y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change ¬M ≤ 2 * M - 1 - y.val; omega⟩, rev.apply_symm_apply y⟩
    · intro t ht
      have hn : ¬M ≤ t.val := (Finset.mem_filter.mp ht).2
      simp [reflHiTuple, hn, rev]
  have hhi_pos :
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => M ≤ t.val), f (reflHiTuple a t)) =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => M ≤ t.val), f (a t)) :=
    Finset.prod_congr rfl fun t ht => by simp [reflHiTuple, (Finset.mem_filter.mp ht).2]
  have hlo_pos :
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => M ≤ t.val), f (reflLoTuple a t)) =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => ¬M ≤ t.val), f (a t)) := by
    refine Finset.prod_nbij (fun t => rev t) ?_ ?_ ?_ ?_
    · intro t ht
      have hge : M ≤ t.val := (Finset.mem_filter.mp ht).2
      have htl := t.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬M ≤ 2 * M - 1 - t.val; omega⟩
    · intro x _ y _ hxy; exact rev.injective hxy
    · intro y hy
      have hlt : y.val < M := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
      refine ⟨rev y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change M ≤ 2 * M - 1 - y.val; omega⟩, rev.apply_symm_apply y⟩
    · intro t ht
      have hge : M ≤ t.val := (Finset.mem_filter.mp ht).2
      have hnlt : ¬t.val < M := by omega
      simp [reflLoTuple, hnlt, rev]
  have hlo_neg :
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => ¬M ≤ t.val), f (reflLoTuple a t)) =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (2 * M) => ¬M ≤ t.val), f (a t)) :=
    Finset.prod_congr rfl fun t ht => by
      have hlt : t.val < M := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
      simp [reflLoTuple, hlt]
  rw [hsplit (fun t => f (reflHiTuple a t)), hhi_pos, hhi_neg,
    hsplit (fun t => f (reflLoTuple a t)), hlo_pos, hlo_neg,
    hsplit (fun t => f (a t))]
  ring

theorem abstract_periodic_chessboard_1d {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)]
    (Φ : (Fin (2 * M) → Fin (2 * M)) → ℝ)
    (hnn : ∀ a, 0 ≤ Φ a)
    (hshift : ∀ (k : ℕ) (a : Fin (2 * M) → Fin (2 * M)), Φ (shiftTuple k a) = Φ a)
    (hcs : ∀ a, Φ a ^ 2 ≤ Φ (reflHiTuple a) * Φ (reflLoTuple a)) :
    Φ id ^ (2 * M) ≤ ∏ i : Fin (2 * M), Φ (fun _ => i) := by
  let Z : Fin (2 * M) → ℝ := fun i => Φ (fun _ => i)
  have hZnn : ∀ i, 0 ≤ Z i := fun i => hnn _

  have hEps : ∀ ε : ℝ, 0 < ε → Φ id ^ (2 * M) ≤ ∏ i : Fin (2 * M), (Z i + ε) := by
    intro ε hε
    let D : (Fin (2 * M) → Fin (2 * M)) → ℝ := fun a =>
      ∏ t : Fin (2 * M), (Z (a t) + ε) ^ ((1 : ℝ) / (2 * M : ℝ))
    have hD_pos : ∀ a, 0 < D a := fun a =>
      Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (by linarith [hZnn (a t)]) _
    let Ψ : (Fin (2 * M) → Fin (2 * M)) → ℝ := fun a => Φ a / D a
    have hΨ_nn : ∀ a, 0 ≤ Ψ a := fun a => div_nonneg (hnn a) (hD_pos a).le
    have hΨ_shift : ∀ k a, Ψ (shiftTuple k a) = Ψ a := by
      intro k a
      dsimp only [Ψ, D]
      rw [hshift k a]
      congr 1
      let σ : Fin (2 * M) ≃ Fin (2 * M) :=
        { toFun := fun t => ⟨(t.val + k) % (2 * M), Nat.mod_lt _ (NeZero.pos (2 * M))⟩
          invFun := fun t => ⟨(t.val + (2 * M - k % (2 * M))) % (2 * M), Nat.mod_lt _ (NeZero.pos (2 * M))⟩
          left_inv := fun t => Fin.ext (by
            have ht := t.isLt
            have hk : k % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
            change ((t.val + k) % (2 * M) + (2 * M - k % (2 * M))) % (2 * M) = t.val
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : t.val + k + (2 * M - k % (2 * M)) = t.val + (k / (2 * M) + 1) * (2 * M) := by
              have hdiv := Nat.div_add_mod' k (2 * M)
              rw [add_mul, one_mul]; omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht])
          right_inv := fun t => Fin.ext (by
            have ht := t.isLt
            have hk : k % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
            change ((t.val + (2 * M - k % (2 * M))) % (2 * M) + k) % (2 * M) = t.val
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have h1 : t.val + (2 * M - k % (2 * M)) + k = t.val + (k / (2 * M) + 1) * (2 * M) := by
              have hdiv := Nat.div_add_mod' k (2 * M)
              rw [add_mul, one_mul]; omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]) }
      exact Fintype.prod_equiv σ _ _ fun _ => rfl
    have hΨ_cs : ∀ a, Ψ a ^ 2 ≤ Ψ (reflHiTuple a) * Ψ (reflLoTuple a) := by
      intro a
      dsimp only [Ψ]
      rw [div_pow, div_mul_div_comm]
      have hden := prod_reflHi_mul_reflLo (fun i => (Z i + ε) ^ ((1 : ℝ) / (2 * M : ℝ))) a
      change Φ a ^ 2 / D a ^ 2 ≤ (Φ (reflHiTuple a) * Φ (reflLoTuple a)) / (D (reflHiTuple a) * D (reflLoTuple a))
      rw [show D (reflHiTuple a) * D (reflLoTuple a) = D a ^ 2 from hden]
      exact div_le_div_of_nonneg_right (hcs a) (sq_nonneg _)
    have hΨ_const : ∀ c : Fin (2 * M), Ψ (fun _ => c) ≤ 1 := by
      intro c
      dsimp only [Ψ, D]
      have hDc : ∏ _t : Fin (2 * M), (Z c + ε) ^ ((1 : ℝ) / (2 * M : ℝ)) = Z c + ε := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith [hZnn c])]
        have h2M : (2 * M : ℝ) ≠ 0 := by positivity
        have hexp : (1 : ℝ) / (2 * M : ℝ) * ((2 * M : ℕ) : ℝ) = 1 := by
          push_cast; field_simp [h2M]
        rw [hexp, Real.rpow_one]
      rw [hDc, div_le_one (by linarith [hZnn c])]
      change Z c ≤ Z c + ε; linarith

    obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 * M) → Fin (2 * M))) Ψ
      ⟨id, Finset.mem_univ _⟩
    set M_max := Ψ a₀
    have hle_max : ∀ a, Ψ a ≤ M_max := fun a => ha₀_max a (Finset.mem_univ a)
    have hM_le1 : M_max ≤ 1 := by
      by_cases hM0 : M_max ≤ 0
      · linarith
      · push Not at hM0

        let S_max := Finset.univ.filter fun a : Fin (2 * M) → Fin (2 * M) => Ψ a = M_max
        have hS_ne : S_max.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        obtain ⟨a, ha_mem, ha_run⟩ := Finset.exists_max_image S_max (leadRun hM) hS_ne
        have ha_val : Ψ a = M_max := (Finset.mem_filter.mp ha_mem).2
        set r := leadRun hM a
        have hr_spec := leadRun_spec hM a
        by_cases hr_full : r = 2 * M
        · have hconst : a = fun _ => a ⟨0, by omega⟩ := by
            funext t; exact hr_spec.2.2 t.val (by omega) t.isLt
          rw [← ha_val, hconst]; exact hΨ_const _
        · exfalso
          by_cases hrM : r ≤ M
          ·
            let k : ℕ := 2 * M - (M - r)
            let b := shiftTuple k a
            have hb_val : Ψ b = M_max := by rw [hΨ_shift, ha_val]
            have hcs_b := hΨ_cs b
            rw [hb_val] at hcs_b
            have hlo_eq : Ψ (reflLoTuple b) = M_max := by
              have h1 := hle_max (reflHiTuple b)
              have h2 := hle_max (reflLoTuple b)
              nlinarith [hΨ_nn (reflHiTuple b), hΨ_nn (reflLoTuple b)]

            let b' := shiftTuple (M - r) (reflLoTuple b)
            have hb'_mem : b' ∈ S_max :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hΨ_shift, hlo_eq]⟩
            have hrun_ge : 2 * r ≤ leadRun hM b' := by
              refine le_leadRun hM b' (by omega) fun j hj hjb => ?_
              have hval_b' : ∀ m : ℕ, m < 2 * r → (hmb : m < 2 * M) →
                  b' ⟨m, hmb⟩ = a ⟨0, by omega⟩ := by
                intro m hm hmb
                dsimp only [b', shiftTuple, reflLoTuple, b]
                have hidx_lt : m + (M - r) < 2 * M := by omega
                have hidx_mod : (m + (M - r)) % (2 * M) = m + (M - r) := Nat.mod_eq_of_lt hidx_lt
                by_cases hm_lo : m + (M - r) < M
                · have hcond : (m + (M - r)) % (2 * M) < M := by rw [hidx_mod]; exact hm_lo
                  simp only [hcond, ↓reduceIte]
                  have hmod : ((m + (M - r)) % (2 * M) + (2 * M - (M - r))) % (2 * M) = m := by
                    rw [hidx_mod]
                    have hsum : m + (M - r) + (2 * M - (M - r)) = m + 1 * (2 * M) := by omega
                    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  have hfin : (⟨((m + (M - r)) % (2 * M) + (2 * M - (M - r))) % (2 * M),
                      Nat.mod_lt _ (NeZero.pos (2 * M))⟩ : Fin (2 * M)) = ⟨m, by omega⟩ :=
                    Fin.ext hmod
                  rw [hfin]; exact hr_spec.2.2 m (by omega) (by omega)
                · have hcond : ¬(m + (M - r)) % (2 * M) < M := by rw [hidx_mod]; exact hm_lo
                  simp only [hcond, ↓reduceIte]
                  set q := 2 * M - 1 - (m + (M - r))
                  have hq_lo : M - r ≤ q ∧ q < M := by omega
                  have hmod : (2 * M - 1 - (m + (M - r)) % (2 * M) + (2 * M - (M - r))) % (2 * M) =
                      q - (M - r) := by
                    rw [hidx_mod]
                    have hsum : 2 * M - 1 - (m + (M - r)) + (2 * M - (M - r)) =
                        (q - (M - r)) + 1 * (2 * M) := by dsimp only [q]; omega
                    rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  have hfin : (⟨(2 * M - 1 - (m + (M - r)) % (2 * M) + (2 * M - (M - r))) % (2 * M),
                      Nat.mod_lt _ (NeZero.pos (2 * M))⟩ : Fin (2 * M)) = ⟨q - (M - r), by omega⟩ :=
                    Fin.ext hmod
                  rw [hfin]; exact hr_spec.2.2 (q - (M - r)) (by omega) (by omega)
              rw [hval_b' j hj hjb, hval_b' 0 (by omega) (by omega)]
            have hle := ha_run b' hb'_mem
            omega
          ·
            have hcs_a := hΨ_cs a
            rw [ha_val] at hcs_a
            have hlo_eq : Ψ (reflLoTuple a) = M_max := by
              have h1 := hle_max (reflHiTuple a)
              have h2 := hle_max (reflLoTuple a)
              nlinarith [hΨ_nn (reflHiTuple a), hΨ_nn (reflLoTuple a)]
            have hlo_mem : reflLoTuple a ∈ S_max :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo_eq⟩
            have hrun_full : 2 * M ≤ leadRun hM (reflLoTuple a) := by
              refine le_leadRun hM (reflLoTuple a) le_rfl fun j hj hjb => ?_
              have h0lt : (0 : ℕ) < M := by omega
              dsimp only [reflLoTuple]
              simp only [h0lt, ↓reduceIte]
              by_cases hjM : j < M
              · simp only [hjM, ↓reduceIte]
                exact hr_spec.2.2 j (by omega) hjb
              · simp only [hjM, ↓reduceIte]
                exact hr_spec.2.2 (2 * M - 1 - j) (by omega) (by omega)
            have hle := ha_run (reflLoTuple a) hlo_mem
            omega
    have hid_le : Ψ id ≤ 1 := (hle_max id).trans hM_le1
    have hphi_le : Φ id ≤ D id := (div_le_one (hD_pos id)).mp hid_le
    have hpow := pow_le_pow_left₀ (hnn id) hphi_le (2 * M)
    refine hpow.trans_eq ?_
    dsimp only [D]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by change 0 ≤ Z i + ε; linarith [hZnn i])]
    have h2M : (2 * M : ℝ) ≠ 0 := by positivity
    have hexp : (1 : ℝ) / (2 * M : ℝ) * ((2 * M : ℕ) : ℝ) = 1 := by push_cast; field_simp [h2M]
    rw [hexp, Real.rpow_one]; rfl

  have hcont : Continuous (fun ε : ℝ => ∏ i : Fin (2 * M), (Z i + ε)) := by
    have hgen : ∀ S : Finset (Fin (2 * M)), Continuous (fun ε : ℝ => ∏ i ∈ S, (Z i + ε)) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp; exact continuous_const
      | @insert a s ha ih =>
        have h : (fun ε : ℝ => ∏ i ∈ insert a s, (Z i + ε)) =
            fun ε => (Z a + ε) * ∏ i ∈ s, (Z i + ε) := funext fun ε => Finset.prod_insert ha
        rw [h]; exact (continuous_const.add continuous_id).mul ih
    exact hgen Finset.univ
  have htend : Tendsto (fun n : ℕ => ∏ i : Fin (2 * M), (Z i + (1 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 (∏ i : Fin (2 * M), Z i)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hc := (hcont.tendsto 0).comp h0
    have hzero : (∏ i : Fin (2 * M), (Z i + (0 : ℝ))) = ∏ i : Fin (2 * M), Z i := by
      simp_rw [add_zero]
    rw [hzero] at hc
    exact hc
  exact ge_of_tendsto htend (Eventually.of_forall fun n => hEps _ (by positivity))

def symSiteCoord {N : ℕ} (x : Site4 N N) (μ : Fin 4) : Fin N :=
  match μ with
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | ⟨2, _⟩ => x.2.2.1
  | ⟨3, _⟩ => x.2.2.2

def symSiteOf {N : ℕ} (f : Fin 4 → Fin N) : Site4 N N :=
  (f 0, f 1, f 2, f 3)

private lemma symSiteCoord_symSiteOf {N : ℕ} (f : Fin 4 → Fin N) (μ : Fin 4) :
    symSiteCoord (symSiteOf f) μ = f μ := by
  fin_cases μ <;> rfl

private lemma symSiteOf_symSiteCoord {N : ℕ} (x : Site4 N N) :
    symSiteOf (symSiteCoord x) = x := by
  rcases x with ⟨a, b, c, d⟩; rfl

private lemma symSiteCoord_stepSite4 {N : ℕ} [NeZero N] (x : Site4 N N) (μ ν : Fin 4) :
    symSiteCoord (stepSite4 x μ) ν = if ν = μ then finSuccMod (symSiteCoord x ν) else symSiteCoord x ν := by
  fin_cases μ <;> fin_cases ν <;> rfl

def permSite4 {N : ℕ} (perm : Equiv.Perm (Fin 4)) (x : Site4 N N) : Site4 N N :=
  symSiteOf fun ν => symSiteCoord x (perm.symm ν)

def permLink4 {N : ℕ} (perm : Equiv.Perm (Fin 4)) : Link4 N N ≃ Link4 N N where
  toFun e := (permSite4 perm e.1, perm e.2)
  invFun e := (permSite4 perm.symm e.1, perm.symm e.2)
  left_inv := fun ⟨x, μ⟩ => by
    refine Prod.ext ?_ (by simp)
    change permSite4 perm.symm (permSite4 perm x) = x
    conv_rhs => rw [← symSiteOf_symSiteCoord x]
    unfold permSite4
    congr 1; funext ν; simp [symSiteCoord_symSiteOf]
  right_inv := fun ⟨x, μ⟩ => by
    refine Prod.ext ?_ (by simp)
    change permSite4 perm (permSite4 perm.symm x) = x
    conv_rhs => rw [← symSiteOf_symSiteCoord x]
    unfold permSite4
    congr 1; funext ν; simp [symSiteCoord_symSiteOf]

def permConfig4 {N : ℕ} (perm : Equiv.Perm (Fin 4)) (U : Config4 N N) : Config4 N N :=
  fun e => U (permLink4 perm e)

private lemma permSite4_stepSite4 {N : ℕ} [NeZero N] (perm : Equiv.Perm (Fin 4))
    (x : Site4 N N) (μ : Fin 4) :
    permSite4 perm (stepSite4 x μ) = stepSite4 (permSite4 perm x) (perm μ) := by
  rw [← symSiteOf_symSiteCoord (stepSite4 (permSite4 perm x) (perm μ))]
  unfold permSite4
  congr 1; funext ν
  rw [symSiteCoord_stepSite4, symSiteCoord_stepSite4, symSiteCoord_symSiteOf]
  by_cases h : ν = perm μ
  · subst h; simp
  · have h' : perm.symm ν ≠ μ := fun heq => h (by rw [← heq, perm.apply_symm_apply])
    simp [h, h']

lemma plaquetteHol4_permConfig4 {N : ℕ} [NeZero N] (perm : Equiv.Perm (Fin 4))
    (U : Config4 N N) (x : Site4 N N) (μ ν : Fin 4) :
    plaquetteHol4 (permConfig4 perm U) x μ ν = plaquetteHol4 U (permSite4 perm x) (perm μ) (perm ν) := by
  simp only [plaquetteHol4, permConfig4, permLink4, Equiv.coe_fn_mk, permSite4_stepSite4]

lemma wilsonAction4_permConfig4 {N : ℕ} [NeZero N] (perm : Equiv.Perm (Fin 4))
    (β : ℝ) (U : Config4 N N) :
    wilsonAction4 β (permConfig4 perm U) = wilsonAction4 β U := by
  unfold wilsonAction4
  congr 1
  let eSite : Site4 N N ≃ Site4 N N :=
    { toFun := permSite4 perm
      invFun := permSite4 perm.symm
      left_inv := fun x => by
        rw [← symSiteOf_symSiteCoord x]; unfold permSite4; congr 1; funext ν; simp [symSiteCoord_symSiteOf]
      right_inv := fun x => by
        rw [← symSiteOf_symSiteCoord x]; unfold permSite4; congr 1; funext ν; simp [symSiteCoord_symSiteOf] }
  let ePlaq : { p : Fin 4 × Fin 4 // p ∈ plaqPairs4 } ≃ { p : Fin 4 × Fin 4 // p ∈ plaqPairs4 } :=
    { toFun := fun ⟨⟨μ, ν⟩, hp⟩ =>
        if h : perm μ < perm ν then ⟨(perm μ, perm ν), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        else ⟨(perm ν, perm μ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt : μ < ν := (Finset.mem_filter.mp hp).2
          have hne : perm μ ≠ perm ν := fun heq => hlt.ne (perm.injective heq)
          exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩⟩
      invFun := fun ⟨⟨μ, ν⟩, hp⟩ =>
        if h : perm.symm μ < perm.symm ν then ⟨(perm.symm μ, perm.symm ν), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        else ⟨(perm.symm ν, perm.symm μ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hlt : μ < ν := (Finset.mem_filter.mp hp).2
          have hne : perm.symm μ ≠ perm.symm ν := fun heq => hlt.ne (perm.symm.injective heq)
          exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩⟩
      left_inv := fun ⟨⟨μ, ν⟩, hp⟩ => by
        have hlt : μ < ν := (Finset.mem_filter.mp hp).2
        dsimp only; split_ifs with h1 h2 h3
        · simp
        · exfalso; exact h2 (by simpa using hlt)
        · exfalso; exact absurd (by simpa using h3 : ν < μ) hlt.asymm
        · simp
      right_inv := fun ⟨⟨μ, ν⟩, hp⟩ => by
        have hlt : μ < ν := (Finset.mem_filter.mp hp).2
        dsimp only; split_ifs with h1 h2 h3
        · simp
        · exfalso; exact h2 (by simpa using hlt)
        · exfalso; exact absurd (by simpa using h3 : ν < μ) hlt.asymm
        · simp }
  simp_rw [plaquetteHol4_permConfig4]
  conv_rhs => rw [← eSite.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_attach plaqPairs4, ← Finset.sum_attach plaqPairs4]
  refine Fintype.sum_equiv ePlaq _ _ fun ⟨⟨μ, ν⟩, hp⟩ => ?_
  by_cases h : perm μ < perm ν
  · have he : (ePlaq ⟨(μ, ν), hp⟩).1 = (perm μ, perm ν) := by dsimp only [ePlaq]; simp [h]
    change SU2.normTrace (plaquetteHol4 U (permSite4 perm x) (perm μ) (perm ν)) =
      SU2.normTrace (plaquetteHol4 U (permSite4 perm x) (ePlaq ⟨(μ, ν), hp⟩).1.1 (ePlaq ⟨(μ, ν), hp⟩).1.2)
    rw [he]
  · have he : (ePlaq ⟨(μ, ν), hp⟩).1 = (perm ν, perm μ) := by dsimp only [ePlaq]; simp [h]
    change SU2.normTrace (plaquetteHol4 U (permSite4 perm x) (perm μ) (perm ν)) =
      SU2.normTrace (plaquetteHol4 U (permSite4 perm x) (ePlaq ⟨(μ, ν), hp⟩).1.1 (ePlaq ⟨(μ, ν), hp⟩).1.2)
    rw [he, ← SU2.normTrace_inv]
    congr 1
    simp only [plaquetteHol4]
    group

lemma wilsonExpect4_permConfig4 {N : ℕ} [NeZero N] (perm : Equiv.Perm (Fin 4))
    (β : ℝ) (F : Config4 N N → ℝ) :
    wilsonExpect4 N N β (fun U => F (permConfig4 perm U)) = wilsonExpect4 N N β F := by
  unfold wilsonExpect4
  congr 1
  have hmp : MeasurePreserving (piPermEquiv (permLink4 perm)) (configHaar4 N N) (configHaar4 N N) :=
    measurePreserving_piHaar_perm (permLink4 perm)
  have hrew : (fun U => F (permConfig4 perm U) * wilsonWeight4 β U) =
      fun U => (fun V => F V * wilsonWeight4 β V) (piPermEquiv (permLink4 perm) U) := by
    funext U
    change F (permConfig4 perm U) * Real.exp (wilsonAction4 β U) =
      F (permConfig4 perm U) * Real.exp (wilsonAction4 β (permConfig4 perm U))
    rw [wilsonAction4_permConfig4]
  rw [hrew]
  exact hmp.integral_comp' (fun V => F V * wilsonWeight4 β V)

def timeShiftSite4 {L T : ℕ} [NeZero T] (k : ℕ) (x : Site4 L T) : Site4 L T :=
  (x.1, x.2.1, x.2.2.1, ⟨(x.2.2.2.val + k) % T, Nat.mod_lt _ (NeZero.pos T)⟩)

lemma timeShiftFin_left_inv {T : ℕ} [NeZero T] (k : ℕ) (t : Fin T) :
    ((t.val + k) % T + (T - k % T)) % T = t.val := by
  have ht := t.isLt
  have hT : 0 < T := NeZero.pos T
  have hk : k % T < T := Nat.mod_lt _ hT
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : t.val + k + (T - k % T) = t.val + (k / T + 1) * T := by
    have hdiv := Nat.div_add_mod' k T
    rw [add_mul, one_mul]; omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

lemma timeShiftFin_right_inv {T : ℕ} [NeZero T] (k : ℕ) (t : Fin T) :
    ((t.val + (T - k % T)) % T + k) % T = t.val := by
  have ht := t.isLt
  have hT : 0 < T := NeZero.pos T
  have hk : k % T < T := Nat.mod_lt _ hT
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : t.val + (T - k % T) + k = t.val + (k / T + 1) * T := by
    have hdiv := Nat.div_add_mod' k T
    rw [add_mul, one_mul]; omega
  rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

def timeShiftLink4 {L T : ℕ} [NeZero T] (k : ℕ) : Link4 L T ≃ Link4 L T where
  toFun e := (timeShiftSite4 k e.1, e.2)
  invFun e := (timeShiftSite4 (T - k % T) e.1, e.2)
  left_inv := fun ⟨⟨_, _, _, t⟩, _⟩ =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_left_inv k t))))) rfl
  right_inv := fun ⟨⟨_, _, _, t⟩, _⟩ =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_right_inv k t))))) rfl

def timeShiftConfig4 {L T : ℕ} [NeZero T] (k : ℕ) (U : Config4 L T) : Config4 L T :=
  fun e => U (timeShiftLink4 k e)

private lemma timeShiftSite4_stepSite4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℕ) (x : Site4 L T) (μ : Fin 4) :
    timeShiftSite4 k (stepSite4 x μ) = stepSite4 (timeShiftSite4 k x) μ := by
  fin_cases μ
  · rfl
  · rfl
  · rfl
  · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
    change ((x.2.2.2.val + 1) % T + k) % T = ((x.2.2.2.val + k) % T + 1) % T
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((x.2.2.2.val + k) % T),
      Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

lemma plaquetteHol4_timeShiftConfig4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℕ) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    plaquetteHol4 (timeShiftConfig4 k U) x μ ν = plaquetteHol4 U (timeShiftSite4 k x) μ ν := by
  simp only [plaquetteHol4, timeShiftConfig4, timeShiftLink4, Equiv.coe_fn_mk, timeShiftSite4_stepSite4]

lemma wilsonAction4_timeShiftConfig4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℕ) (β : ℝ) (U : Config4 L T) :
    wilsonAction4 β (timeShiftConfig4 k U) = wilsonAction4 β U := by
  unfold wilsonAction4
  congr 1
  let eSite : Site4 L T ≃ Site4 L T :=
    { toFun := timeShiftSite4 k
      invFun := timeShiftSite4 (T - k % T)
      left_inv := fun ⟨_, _, _, t⟩ =>
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_left_inv k t))))
      right_inv := fun ⟨_, _, _, t⟩ =>
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext (timeShiftFin_right_inv k t)))) }
  simp_rw [plaquetteHol4_timeShiftConfig4]
  exact eSite.sum_comp (fun x => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2))

lemma wilsonExpect4_timeShiftConfig4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℕ) (β : ℝ) (F : Config4 L T → ℝ) :
    wilsonExpect4 L T β (fun U => F (timeShiftConfig4 k U)) = wilsonExpect4 L T β F := by
  unfold wilsonExpect4
  congr 1
  have hmp : MeasurePreserving (piPermEquiv (timeShiftLink4 k)) (configHaar4 L T) (configHaar4 L T) :=
    measurePreserving_piHaar_perm (timeShiftLink4 k)
  have hrew : (fun U => F (timeShiftConfig4 k U) * wilsonWeight4 β U) =
      fun U => (fun V => F V * wilsonWeight4 β V) (piPermEquiv (timeShiftLink4 k) U) := by
    funext U
    change F (timeShiftConfig4 k U) * Real.exp (wilsonAction4 β U) =
      F (timeShiftConfig4 k U) * Real.exp (wilsonAction4 β (timeShiftConfig4 k U))
    rw [wilsonAction4_timeShiftConfig4]
  rw [hrew]
  exact hmp.integral_comp' (fun V => F V * wilsonWeight4 β V)

def plaqFun4 {L T : ℕ} [NeZero L] [NeZero T]
    (g : ℝ → ℝ) (μ ν : Fin 4) (x : Site4 L T) (U : Config4 L T) : ℝ :=
  g (SU2.normTrace (plaquetteHol4 U x μ ν))

lemma plaqFun4_measurable {L T : ℕ} [NeZero L] [NeZero T]
    {g : ℝ → ℝ} (hg : Measurable g) (μ ν : Fin 4) (x : Site4 L T) :
    Measurable (plaqFun4 g μ ν x) :=
  hg.comp (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x μ ν)).measurable

lemma plaqFun4_gaugeTransform {L T : ℕ} [NeZero L] [NeZero T]
    (g : ℝ → ℝ) (μ ν : Fin 4) (x : Site4 L T) (h : Site4 L T → SU2) (U : Config4 L T) :
    plaqFun4 g μ ν x (gaugeTransform4 h U) = plaqFun4 g μ ν x U := by
  unfold plaqFun4
  rw [plaquetteHol4_gaugeTransform, SU2.normTrace_conj]

def roughStep (η : ℝ) (s : ℝ) : ℝ := if η ≤ 1 - s then 1 else 0

lemma roughStep_nonneg (η s : ℝ) : 0 ≤ roughStep η s := by
  unfold roughStep; split_ifs <;> norm_num

lemma roughStep_le_one (η s : ℝ) : roughStep η s ≤ 1 := by
  unfold roughStep; split_ifs <;> norm_num

lemma roughStep_measurable (η : ℝ) : Measurable (roughStep η) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.sub measurable_id))
    measurable_const measurable_const

def plaqDefInd4 {L T : ℕ} [NeZero L] [NeZero T]
    (η : ℝ) (μ ν : Fin 4) (x : Site4 L T) (U : Config4 L T) : ℝ :=
  plaqFun4 (roughStep η) μ ν x U

lemma plaqDefInd4_nonneg {L T : ℕ} [NeZero L] [NeZero T]
    (η : ℝ) (μ ν : Fin 4) (x : Site4 L T) (U : Config4 L T) :
    0 ≤ plaqDefInd4 η μ ν x U := roughStep_nonneg _ _

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha1 ht1 ht0 (ha0.trans ha1)

lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∏ i ∈ t, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith [h0 a (Finset.mem_insert_self a t)]

private lemma chessboard_axis3_spatial {L : ℕ} (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 ≤ β) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1)
    (S : Fin (2 * L) → Finset (Fin (2 * L) × Fin (2 * L) × Fin (2 * L))) :
    (wilsonExpect4 (2 * L) (2 * L) β (fun U =>
      ∏ t : Fin (2 * L), ∏ s ∈ S t, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t) U)) ^ (2 * L) ≤
    ∏ i : Fin (2 * L), wilsonExpect4 (2 * L) (2 * L) β (fun U =>
      ∏ t : Fin (2 * L), ∏ s ∈ S i, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t) U) := by
  have hL1 : 1 ≤ L := by omega
  let sliceF : Fin (2 * L) → Fin (2 * L) → Config4 (2 * L) (2 * L) → ℝ := fun i t U =>
    ∏ s ∈ S i, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t) U
  let Φ : (Fin (2 * L) → Fin (2 * L)) → ℝ := fun a =>
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ t : Fin (2 * L), sliceF (a t) t U)
  have hslice_nn : ∀ i t U, 0 ≤ sliceF i t U := fun i t U =>
    Finset.prod_nonneg fun _ _ => hg0 _
  have hslice_bd : ∀ i t U, |sliceF i t U| ≤ 1 := fun i t U => by
    rw [abs_of_nonneg (hslice_nn i t U)]
    exact prod_le_one_real _ _ (fun _ _ => hg0 _)
      (fun s _ => hg1 _)
  have hslice_meas : ∀ i t, Measurable (sliceF i t) := fun i t =>
    Finset.measurable_prod _ fun s _ => plaqFun4_measurable hg 0 1 _
  have hslice_ginv : ∀ i t h U, sliceF i t (gaugeTransform4 h U) = sliceF i t U := fun i t h U =>
    Finset.prod_congr rfl fun s _ => plaqFun4_gaugeTransform g 0 1 _ h U
  have hslice_dep_hi : ∀ i (t : Fin (2 * L)), L ≤ t.val →
      ∀ U V, (∀ e, isOpenUpperLink e → U e = V e) → sliceF i t U = sliceF i t V := by
    intro i t ht U V hUV
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4 plaquetteHol4
    have h0 : ((0 : Fin 4).val < 3) := by decide
    have h1 : ((1 : Fin 4).val < 3) := by decide
    have hu1 : isOpenUpperLink ((s.1, s.2.1, s.2.2, t), 0) := Or.inl ⟨h0, ht⟩
    have hu2 : isOpenUpperLink (stepSite4 (s.1, s.2.1, s.2.2, t) 0, 1) := Or.inl ⟨h1, ht⟩
    have hu3 : isOpenUpperLink (stepSite4 (s.1, s.2.1, s.2.2, t) 1, 0) := Or.inl ⟨h0, ht⟩
    have hu4 : isOpenUpperLink ((s.1, s.2.1, s.2.2, t), 1) := Or.inl ⟨h1, ht⟩
    rw [hUV _ hu1, hUV _ hu2, hUV _ hu3, hUV _ hu4]
  have hslice_theta : ∀ i (t : Fin (2 * L)) U,
      sliceF i t (thetaLinkPlane hL1 U) = sliceF i ⟨2 * L - 1 - t.val, by omega⟩ U := by
    intro i t U
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4
    rw [thetaLinkPlane, plaquetteHol4_linkTimeReflect_spatial (thetaLinkTime hL1) U _ (by decide) (by decide)]
    rfl
  refine abstract_periodic_chessboard_1d hL1 Φ ?_ ?_ ?_
  · intro a
    unfold Φ wilsonExpect4
    exact mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos _ _ β).le)
      (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun t _ => hslice_nn _ t U) (Real.exp_pos _).le)
  · intro k a
    dsimp only [Φ]
    rw [← wilsonExpect4_timeShiftConfig4 k β (fun U => ∏ t : Fin (2 * L), sliceF (shiftTuple k a t) t U)]
    congr 1; funext U
    let σ : Fin (2 * L) ≃ Fin (2 * L) :=
      { toFun := fun t => ⟨(t.val + k) % (2 * L), Nat.mod_lt _ (NeZero.pos (2 * L))⟩
        invFun := fun t => ⟨(t.val + (2 * L - k % (2 * L))) % (2 * L), Nat.mod_lt _ (NeZero.pos (2 * L))⟩
        left_inv := fun t => Fin.ext (timeShiftFin_left_inv k t)
        right_inv := fun t => Fin.ext (timeShiftFin_right_inv k t) }
    refine Fintype.prod_equiv σ _ _ fun t => ?_
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4
    rw [plaquetteHol4_timeShiftConfig4]
    rfl
  · intro a
    let F : Config4 (2 * L) (2 * L) → ℝ := fun U =>
      ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => L ≤ t.val), sliceF (a t) t U
    let G : Config4 (2 * L) (2 * L) → ℝ := fun U =>
      ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => L ≤ t.val),
        sliceF (a ⟨2 * L - 1 - t.val, by omega⟩) t U
    have hFG_prod : ∀ U, F U * G (thetaLinkPlane hL1 U) = ∏ t : Fin (2 * L), sliceF (a t) t U := by
      intro U
      have hGth : G (thetaLinkPlane hL1 U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬L ≤ t.val), sliceF (a t) t U := by
        dsimp only [G]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have htl := t.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬L ≤ 2 * L - 1 - t.val; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hlt : y.val < L := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change L ≤ 2 * L - 1 - y.val; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t _; exact hslice_theta _ t U
      rw [hGth, Finset.prod_filter_mul_prod_filter_not]
    have hFF_prod : ∀ U, F U * F (thetaLinkPlane hL1 U) =
        ∏ t : Fin (2 * L), sliceF (reflHiTuple a t) t U := by
      intro U
      have hFth : F (thetaLinkPlane hL1 U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬L ≤ t.val), sliceF (reflHiTuple a t) t U := by
        dsimp only [F]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have htl := t.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬L ≤ 2 * L - 1 - t.val; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hlt : y.val < L := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change L ≤ 2 * L - 1 - y.val; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have htl := t.isLt
          have hnot : ¬L ≤ (⟨2 * L - 1 - t.val, by omega⟩ : Fin (2 * L)).val := by dsimp only; omega
          rw [hslice_theta (a t) t U]
          dsimp only [reflHiTuple]; simp only [hnot, ↓reduceIte]
          have hrev : (⟨2 * L - 1 - (2 * L - 1 - t.val), by omega⟩ : Fin (2 * L)) = t :=
            Fin.ext (by dsimp only; omega)
          rw [hrev]
      have hFhi : F U =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => L ≤ t.val), sliceF (reflHiTuple a t) t U :=
        Finset.prod_congr rfl fun t ht => by simp [reflHiTuple, (Finset.mem_filter.mp ht).2]
      rw [hFhi, hFth, Finset.prod_filter_mul_prod_filter_not]
    have hGG_prod : ∀ U, G U * G (thetaLinkPlane hL1 U) =
        ∏ t : Fin (2 * L), sliceF (reflLoTuple a t) t U := by
      intro U
      have hGth : G (thetaLinkPlane hL1 U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬L ≤ t.val), sliceF (reflLoTuple a t) t U := by
        dsimp only [G]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have htl := t.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬L ≤ 2 * L - 1 - t.val; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hlt : y.val < L := Nat.lt_of_not_ge (Finset.mem_filter.mp hy).2
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change L ≤ 2 * L - 1 - y.val; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have htl := t.isLt
          have hlt' : (⟨2 * L - 1 - t.val, by omega⟩ : Fin (2 * L)).val < L := by dsimp only; omega
          rw [hslice_theta _ t U]
          simp [reflLoTuple, hlt']
      have hGlo : G U =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => L ≤ t.val), sliceF (reflLoTuple a t) t U :=
        Finset.prod_congr rfl fun t ht => by
          have hge : L ≤ t.val := (Finset.mem_filter.mp ht).2
          have hnlt : ¬t.val < L := by omega
          simp [reflLoTuple, hnlt]
      rw [hGlo, hGth, Finset.prod_filter_mul_prod_filter_not]
    dsimp only [Φ]
    simp_rw [← hFG_prod, ← hFF_prod, ← hGG_prod]
    refine wilson4D_periodic_link_rp_cauchy_schwarz (2 * L) L hL hβ
      (Finset.measurable_prod _ fun t _ => hslice_meas _ t)
      ⟨1, fun U => by
        rw [Finset.abs_prod]
        exact prod_le_one_real _ _ (fun _ _ => abs_nonneg _) (fun t _ => hslice_bd _ t U)⟩
      (fun U V hUV => Finset.prod_congr rfl fun t ht => hslice_dep_hi _ t (Finset.mem_filter.mp ht).2 U V hUV)
      (fun h U => Finset.prod_congr rfl fun t _ => hslice_ginv _ t h U)
      (Finset.measurable_prod _ fun t _ => hslice_meas _ t)
      ⟨1, fun U => by
        rw [Finset.abs_prod]
        exact prod_le_one_real _ _ (fun _ _ => abs_nonneg _) (fun t _ => hslice_bd _ t U)⟩
      (fun U V hUV => Finset.prod_congr rfl fun t ht => hslice_dep_hi _ t (Finset.mem_filter.mp ht).2 U V hUV)
      (fun h U => Finset.prod_congr rfl fun t _ => hslice_ginv _ t h U)

private lemma chessboard_axis3_temporal {L : ℕ} (hL : 1 ≤ L) [NeZero (2 * L)]
    (β : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1)
    (S : Fin (2 * L) → Finset (Fin (2 * L) × Fin (2 * L) × Fin (2 * L))) :
    (wilsonExpect4 (2 * L) (2 * L) β (fun U =>
      ∏ t : Fin (2 * L), ∏ s ∈ S t, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, t) U)) ^ (2 * L) ≤
    ∏ i : Fin (2 * L), wilsonExpect4 (2 * L) (2 * L) β (fun U =>
      ∏ t : Fin (2 * L), ∏ s ∈ S i, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, t) U) := by
  let slabF : Fin (2 * L) → Fin (2 * L) → Config4 (2 * L) (2 * L) → ℝ := fun i t U =>
    ∏ s ∈ S i, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, t) U
  let Φ : (Fin (2 * L) → Fin (2 * L)) → ℝ := fun a =>
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ t : Fin (2 * L), slabF (a t) t U)
  have hslab_nn : ∀ i t U, 0 ≤ slabF i t U := fun i t U =>
    Finset.prod_nonneg fun _ _ => hg0 _
  have hslab_bd : ∀ i t U, |slabF i t U| ≤ 1 := fun i t U => by
    rw [abs_of_nonneg (hslab_nn i t U)]
    exact prod_le_one_real _ _ (fun _ _ => hg0 _)
      (fun s _ => hg1 _)
  have hslab_meas : ∀ i t, Measurable (slabF i t) := fun i t =>
    Finset.measurable_prod _ fun s _ => plaqFun4_measurable hg 0 3 _
  have hslab_dep_lo : ∀ i (t : Fin (2 * L)), t.val < L →
      ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → slabF i t U = slabF i t V := by
    intro i t ht U V hUV
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4 plaquetteHol4
    have h0 : ((0 : Fin 4).val < 3) := by decide
    have hx3_le : (stepSite4 (s.1, s.2.1, s.2.2, t) 3).2.2.2.val ≤ L := by
      change (t.val + 1) % (2 * L) ≤ L
      rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * L)]; omega
    have h1 : ¬isSiteNegLink ((s.1, s.2.1, s.2.2, t), 0) := by unfold isSiteNegLink; dsimp only; omega
    have h2 : ¬isSiteNegLink (stepSite4 (s.1, s.2.1, s.2.2, t) 0, 3) := by
      unfold isSiteNegLink; dsimp only [stepSite4]; omega
    have h3 : ¬isSiteNegLink (stepSite4 (s.1, s.2.1, s.2.2, t) 3, 0) := by
      unfold isSiteNegLink; dsimp only; omega
    have h4 : ¬isSiteNegLink ((s.1, s.2.1, s.2.2, t), 3) := by unfold isSiteNegLink; dsimp only; omega
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  have hslab_theta : ∀ i (t : Fin (2 * L)) U,
      slabF i t (thetaLinkSite hL U) = slabF i ⟨2 * L - 1 - t.val, by omega⟩ U := by
    intro i t U
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4
    rw [thetaLinkSite, normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaSite_step hL) U _ (by decide)]
    have htime : (siteTimeReflect (thetaSite hL) (stepSite4 (s.1, s.2.1, s.2.2, t) 3)) =
        (s.1, s.2.1, s.2.2, ⟨2 * L - 1 - t.val, by omega⟩) := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Fin.ext ?_)))
      have ht := t.isLt
      change (2 * L - (t.val + 1) % (2 * L)) % (2 * L) = 2 * L - 1 - t.val
      by_cases hlast : t.val + 1 = 2 * L
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * L),
          Nat.mod_eq_of_lt (by omega : 2 * L - (t.val + 1) < 2 * L)]; omega
    rw [htime]
  refine abstract_periodic_chessboard_1d hL Φ ?_ ?_ ?_
  · intro a
    unfold Φ wilsonExpect4
    exact mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos _ _ β).le)
      (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun t _ => hslab_nn _ t U) (Real.exp_pos _).le)
  · intro k a
    dsimp only [Φ]
    rw [← wilsonExpect4_timeShiftConfig4 k β (fun U => ∏ t : Fin (2 * L), slabF (shiftTuple k a t) t U)]
    congr 1; funext U
    let σ : Fin (2 * L) ≃ Fin (2 * L) :=
      { toFun := fun t => ⟨(t.val + k) % (2 * L), Nat.mod_lt _ (NeZero.pos (2 * L))⟩
        invFun := fun t => ⟨(t.val + (2 * L - k % (2 * L))) % (2 * L), Nat.mod_lt _ (NeZero.pos (2 * L))⟩
        left_inv := fun t => Fin.ext (timeShiftFin_left_inv k t)
        right_inv := fun t => Fin.ext (timeShiftFin_right_inv k t) }
    refine Fintype.prod_equiv σ _ _ fun t => ?_
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold plaqFun4; rw [plaquetteHol4_timeShiftConfig4]; rfl
  · intro a
    let F : Config4 (2 * L) (2 * L) → ℝ := fun U =>
      ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => t.val < L), slabF (a t) t U
    let G : Config4 (2 * L) (2 * L) → ℝ := fun U =>
      ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => t.val < L),
        slabF (a ⟨2 * L - 1 - t.val, by omega⟩) t U
    have hFG_prod : ∀ U, F U * G (thetaLinkSite hL U) = ∏ t : Fin (2 * L), slabF (a t) t U := by
      intro U
      have hGth : G (thetaLinkSite hL U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬t.val < L), slabF (a t) t U := by
        dsimp only [G]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬2 * L - 1 - t.val < L; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hge : L ≤ y.val := Nat.le_of_not_lt (Finset.mem_filter.mp hy).2
          have hyl := y.isLt
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 2 * L - 1 - y.val < L; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t _; exact hslab_theta _ t U
      rw [hGth, Finset.prod_filter_mul_prod_filter_not]
    have hFF_prod : ∀ U, F U * F (thetaLinkSite hL U) =
        ∏ t : Fin (2 * L), slabF (reflLoTuple a t) t U := by
      intro U
      have hFth : F (thetaLinkSite hL U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬t.val < L), slabF (reflLoTuple a t) t U := by
        dsimp only [F]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬2 * L - 1 - t.val < L; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hge : L ≤ y.val := Nat.le_of_not_lt (Finset.mem_filter.mp hy).2
          have hyl := y.isLt
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 2 * L - 1 - y.val < L; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          have hnot : ¬(⟨2 * L - 1 - t.val, by omega⟩ : Fin (2 * L)).val < L := by dsimp only; omega
          rw [hslab_theta (a t) t U]
          dsimp only [reflLoTuple]; simp only [hnot, ↓reduceIte]
          have hrev : (⟨2 * L - 1 - (2 * L - 1 - t.val), by omega⟩ : Fin (2 * L)) = t :=
            Fin.ext (by dsimp only; omega)
          rw [hrev]
      have hFlo : F U =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => t.val < L), slabF (reflLoTuple a t) t U :=
        Finset.prod_congr rfl fun t ht => by simp [reflLoTuple, (Finset.mem_filter.mp ht).2]
      rw [hFlo, hFth, Finset.prod_filter_mul_prod_filter_not]
    have hGG_prod : ∀ U, G U * G (thetaLinkSite hL U) =
        ∏ t : Fin (2 * L), slabF (reflHiTuple a t) t U := by
      intro U
      have hGth : G (thetaLinkSite hL U) =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => ¬t.val < L), slabF (reflHiTuple a t) t U := by
        dsimp only [G]
        refine Finset.prod_nbij (fun t => ⟨2 * L - 1 - t.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro t ht
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change ¬2 * L - 1 - t.val < L; omega⟩
        · intro x _ y _ hxy
          have hv := congrArg Fin.val hxy; dsimp only at hv
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        · intro y hy
          have hge : L ≤ y.val := Nat.le_of_not_lt (Finset.mem_filter.mp hy).2
          have hyl := y.isLt
          refine ⟨⟨2 * L - 1 - y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change 2 * L - 1 - y.val < L; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro t ht
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          have hge' : L ≤ (⟨2 * L - 1 - t.val, by omega⟩ : Fin (2 * L)).val := by dsimp only; omega
          rw [hslab_theta _ t U]
          simp [reflHiTuple, hge']
      have hGhi : G U =
          ∏ t ∈ Finset.univ.filter (fun t : Fin (2 * L) => t.val < L), slabF (reflHiTuple a t) t U :=
        Finset.prod_congr rfl fun t ht => by
          have hlt : t.val < L := (Finset.mem_filter.mp ht).2
          have hnge : ¬L ≤ t.val := by omega
          simp [reflHiTuple, hnge]
      rw [hGhi, hGth, Finset.prod_filter_mul_prod_filter_not]
    dsimp only [Φ]
    simp_rw [← hFG_prod, ← hFF_prod, ← hGG_prod]
    rw [mul_comm (wilsonExpect4 (2 * L) (2 * L) β (fun U => G U * G (thetaLinkSite hL U)))]
    refine wilson4D_site_rp_cauchy_schwarz (2 * L) L hL β
      (Finset.measurable_prod _ fun t _ => hslab_meas _ t)
      ⟨1, fun U => by
        rw [Finset.abs_prod]
        exact prod_le_one_real _ _ (fun _ _ => abs_nonneg _) (fun t _ => hslab_bd _ t U)⟩
      (fun U V hUV => Finset.prod_congr rfl fun t ht => hslab_dep_lo _ t (Finset.mem_filter.mp ht).2 U V hUV)
      (Finset.measurable_prod _ fun t _ => hslab_meas _ t)
      ⟨1, fun U => by
        rw [Finset.abs_prod]
        exact prod_le_one_real _ _ (fun _ _ => abs_nonneg _) (fun t _ => hslab_bd _ t U)⟩
      (fun U V hUV => Finset.prod_congr rfl fun t ht => hslab_dep_lo _ t (Finset.mem_filter.mp ht).2 U V hUV)

lemma exists_perm_orientation {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∃ perm : Equiv.Perm (Fin 4), perm 0 = μ ∧ perm 1 = ν := by
  let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 μ
  let σ2 : Equiv.Perm (Fin 4) := Equiv.swap (σ1 1) ν
  refine ⟨σ1.trans σ2, ?_, ?_⟩
  · dsimp only [Equiv.trans_apply, σ1, σ2]
    rw [Equiv.swap_apply_left]
    have hne1 : μ ≠ Equiv.swap (0 : Fin 4) μ 1 := by fin_cases μ <;> decide
    exact Equiv.swap_apply_of_ne_of_ne hne1 hμν
  · dsimp only [Equiv.trans_apply, σ2]
    exact Equiv.swap_apply_left _ _

def permSite4Equiv {N : ℕ} (perm : Equiv.Perm (Fin 4)) : Site4 N N ≃ Site4 N N where
  toFun := permSite4 perm
  invFun := permSite4 perm.symm
  left_inv := fun x => by
    rw [← symSiteOf_symSiteCoord x]; unfold permSite4; congr 1; funext k; simp [symSiteCoord_symSiteOf]
  right_inv := fun x => by
    rw [← symSiteOf_symSiteCoord x]; unfold permSite4; congr 1; funext k; simp [symSiteCoord_symSiteOf]

lemma wilsonExpect4_prod_orientation {N : ℕ} [NeZero N] (β : ℝ) (g : ℝ → ℝ)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g μ ν y U) =
      wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) := by
  obtain ⟨perm, hπ0, hπ1⟩ := exists_perm_orientation hμν
  rw [← wilsonExpect4_permConfig4 perm β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U)]
  congr 1; funext U
  have hcomp : ∀ y, plaqFun4 g 0 1 y (permConfig4 perm U) =
      plaqFun4 g μ ν (permSite4Equiv perm y) U := fun y => by
    unfold plaqFun4; rw [plaquetteHol4_permConfig4, hπ0, hπ1]; rfl
  simp_rw [hcomp]
  exact (Fintype.prod_equiv (permSite4Equiv perm) _ _ fun _ => rfl).symm

theorem wilson4D_chessboard (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 ≤ β) {g : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s) (hg1 : ∀ s, g s ≤ 1) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) :
    (wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqFun4 g μ ν x U)) ^ ((2 * L) ^ 4) ≤
      (wilsonExpect4 (2 * L) (2 * L) β
        (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqFun4 g μ ν y U)) ^ A.card := by
  have hL1 : 1 ≤ L := by omega

  have h01 : ∀ (B : Finset (Site4 (2 * L) (2 * L))),
      (wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U)) ^ ((2 * L) ^ 4) ≤
      (wilsonExpect4 (2 * L) (2 * L) β
        (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqFun4 g 0 1 y U)) ^ B.card := by
    intro B
    let N := 2 * L
    have hE_nn : ∀ (F : Config4 N N → ℝ), (∀ U, 0 ≤ F U) → 0 ≤ wilsonExpect4 N N β F := fun F hF => by
      unfold wilsonExpect4
      exact mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos N N β).le)
        (integral_nonneg fun U => mul_nonneg (hF U) (Real.exp_pos _).le)

    let S3 : Fin N → Finset (Fin N × Fin N × Fin N) := fun t3 =>
      Finset.univ.filter fun s => (s.1, s.2.1, s.2.2, t3) ∈ B
    have hB_eq1 : ∀ U, (∏ x ∈ B, plaqFun4 g 0 1 x U) =
        ∏ t3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t3) U := by
      intro U
      have h1 : (∏ x ∈ B, plaqFun4 g 0 1 x U) =
          ∏ x : Site4 N N, if x ∈ B then plaqFun4 g 0 1 x U else 1 := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1]
      let e : Site4 N N ≃ Fin N × (Fin N × Fin N × Fin N) :=
        { toFun := fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1))
          invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Fintype.prod_equiv e _ (fun p => if (p.2.1, p.2.2.1, p.2.2.2, p.1) ∈ B then
          plaqFun4 g 0 1 (p.2.1, p.2.2.1, p.2.2.2, p.1) U else 1) (fun ⟨_, _, _, _⟩ => rfl),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun t3 _ => (Finset.prod_filter _ _).symm
    have hstep1 : (wilsonExpect4 N N β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U)) ^ N ≤
        ∏ t3 : Fin N, wilsonExpect4 N N β (fun U =>
          ∏ y3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, y3) U) := by
      simp_rw [hB_eq1]
      exact chessboard_axis3_spatial hL hβ hg hg0 hg1 S3

    have hstep2 : ∀ t3 : Fin N,
        (wilsonExpect4 N N β (fun U =>
          ∏ y3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, y3) U)) ^ N ≤
        ∏ t2 : Fin N, wilsonExpect4 N N β (fun U =>
          ∏ y2 : Fin N, ∏ y3 : Fin N,
            ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
              plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U) := by
      intro t3
      let π23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
      let S2 : Fin N → Finset (Fin N × Fin N × Fin N) := fun t2 =>
        Finset.univ.filter fun s => (s.1, s.2.1, t2, t3) ∈ B
      have hLHS : wilsonExpect4 N N β (fun U =>
            ∏ y3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, y3) U) =
          wilsonExpect4 N N β (fun U =>
            ∏ t2 : Fin N, ∏ s ∈ S2 t2, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t2) U) := by
        rw [← wilsonExpect4_permConfig4 π23 β]
        congr 1; funext U
        have hp : ∀ a b c d : Fin N,
            plaqFun4 g 0 1 (a, b, c, d) (permConfig4 π23 U) = plaqFun4 g 0 1 (a, b, d, c) U := by
          intro a b c d; unfold plaqFun4; rw [plaquetteHol4_permConfig4]; rfl
        simp_rw [hp]
        have hL_f : (∏ y3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, y3, s.2.2) U) =
            ∏ p : Fin N × (Fin N × Fin N × Fin N),
              if (p.2.1, p.2.2.1, p.2.2.2, t3) ∈ B then plaqFun4 g 0 1 (p.2.1, p.2.2.1, p.1, p.2.2.2) U else 1 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun y3 _ => Finset.prod_filter _ _
        have hR_f : (∏ t2 : Fin N, ∏ s ∈ S2 t2, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, t2) U) =
            ∏ p : Fin N × (Fin N × Fin N × Fin N),
              if (p.2.1, p.2.2.1, p.1, t3) ∈ B then plaqFun4 g 0 1 (p.2.1, p.2.2.1, p.2.2.2, p.1) U else 1 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun t2 _ => Finset.prod_filter _ _
        rw [hL_f, hR_f]
        let e : Fin N × (Fin N × Fin N × Fin N) ≃ Fin N × (Fin N × Fin N × Fin N) :=
          { toFun := fun p => (p.2.2.2, (p.2.1, p.2.2.1, p.1))
            invFun := fun p => (p.2.2.2, (p.2.1, p.2.2.1, p.1))
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
        exact Fintype.prod_equiv e _ _ fun ⟨_, _, _, _⟩ => rfl
      have hRHS : ∀ t2 : Fin N,
          wilsonExpect4 N N β (fun U =>
            ∏ y2 : Fin N, ∏ s ∈ S2 t2, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, y2) U) =
          wilsonExpect4 N N β (fun U =>
            ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U) := by
        intro t2
        rw [← wilsonExpect4_permConfig4 π23 β]
        congr 1; funext U
        have hp : ∀ a b c d : Fin N,
            plaqFun4 g 0 1 (a, b, c, d) (permConfig4 π23 U) = plaqFun4 g 0 1 (a, b, d, c) U := by
          intro a b c d; unfold plaqFun4; rw [plaquetteHol4_permConfig4]; rfl
        simp_rw [hp]
        refine Finset.prod_congr rfl fun y2 _ => ?_
        rw [Finset.prod_filter]
        let e : (Fin N × Fin N × Fin N) ≃ Fin N × (Fin N × Fin N) :=
          { toFun := fun s => (s.2.2, (s.1, s.2.1))
            invFun := fun p => (p.2.1, p.2.2, p.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Fintype.prod_equiv e _ (fun p => if (p.2.1, p.2.2, t2, t3) ∈ B then
            plaqFun4 g 0 1 (p.2.1, p.2.2, y2, p.1) U else 1) (fun ⟨_, _, _⟩ => rfl),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun y3 _ => (Finset.prod_filter _ _).symm
      rw [hLHS]
      simp_rw [← hRHS]
      exact chessboard_axis3_spatial hL hβ hg hg0 hg1 S2

    have hstep3 : ∀ (t3 t2 : Fin N),
        (wilsonExpect4 N N β (fun U =>
          ∏ y2 : Fin N, ∏ y3 : Fin N,
            ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
              plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U)) ^ N ≤
        ∏ t1 : Fin N, wilsonExpect4 N N β (fun U =>
          ∏ y1 : Fin N, ∏ y2 : Fin N, ∏ y3 : Fin N,
            ∏ s0 ∈ Finset.univ.filter (fun x0 : Fin N => (x0, t1, t2, t3) ∈ B),
              plaqFun4 g 0 1 (s0, y1, y2, y3) U) := by
      intro t3 t2
      let π13 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
      let S1 : Fin N → Finset (Fin N × Fin N × Fin N) := fun t1 =>
        Finset.univ.filter fun s => (s.1, t1, t2, t3) ∈ B
      have hLHS : wilsonExpect4 N N β (fun U =>
            ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U) =
          wilsonExpect4 N N β (fun U =>
            ∏ t1 : Fin N, ∏ s ∈ S1 t1, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, t1) U) := by
        conv_rhs => rw [← wilsonExpect4_permConfig4 π13 β]
        congr 1; funext U
        have hp : ∀ a b c d : Fin N,
            plaqFun4 g 0 3 (a, b, c, d) (permConfig4 π13 U) = plaqFun4 g 0 1 (a, d, c, b) U := by
          intro a b c d; unfold plaqFun4; rw [plaquetteHol4_permConfig4]; rfl
        simp_rw [hp]
        have hL_f : (∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U) =
            ∏ q : (Fin N × Fin N) × (Fin N × Fin N),
              if (q.2.1, q.2.2, t2, t3) ∈ B then plaqFun4 g 0 1 (q.2.1, q.2.2, q.1.1, q.1.2) U else 1 := by
          rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun y2 _ => Finset.prod_congr rfl fun y3 _ => Finset.prod_filter _ _
        have hR_f : (∏ t1 : Fin N, ∏ s ∈ S1 t1, plaqFun4 g 0 1 (s.1, t1, s.2.2, s.2.1) U) =
            ∏ q : Fin N × (Fin N × Fin N × Fin N),
              if (q.2.1, q.1, t2, t3) ∈ B then plaqFun4 g 0 1 (q.2.1, q.1, q.2.2.2, q.2.2.1) U else 1 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun t1 _ => Finset.prod_filter _ _
        rw [hL_f, hR_f]
        let e : (Fin N × Fin N) × (Fin N × Fin N) ≃ Fin N × (Fin N × Fin N × Fin N) :=
          { toFun := fun q => (q.2.2, (q.2.1, q.1.2, q.1.1))
            invFun := fun q => ((q.2.2.2, q.2.2.1), (q.2.1, q.1))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
        exact Fintype.prod_equiv e _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      have hRHS : ∀ t1 : Fin N,
          wilsonExpect4 N N β (fun U =>
            ∏ y1 : Fin N, ∏ s ∈ S1 t1, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, y1) U) =
          wilsonExpect4 N N β (fun U =>
            ∏ y1 : Fin N, ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s0 ∈ Finset.univ.filter (fun x0 : Fin N => (x0, t1, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s0, y1, y2, y3) U) := by
        intro t1
        rw [← wilsonExpect4_permConfig4 π13 β]
        congr 1; funext U
        have hp : ∀ a b c d : Fin N,
            plaqFun4 g 0 3 (a, b, c, d) (permConfig4 π13 U) = plaqFun4 g 0 1 (a, d, c, b) U := by
          intro a b c d; unfold plaqFun4; rw [plaquetteHol4_permConfig4]; rfl
        simp_rw [hp]
        refine Finset.prod_congr rfl fun y1 _ => ?_
        rw [Finset.prod_filter]
        let e : (Fin N × Fin N × Fin N) ≃ Fin N × Fin N × Fin N :=
          { toFun := fun s => (s.2.2, s.2.1, s.1)
            invFun := fun s => (s.2.2, s.2.1, s.1)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [Fintype.prod_equiv e _ (fun s => if (s.2.2, t1, t2, t3) ∈ B then
            plaqFun4 g 0 1 (s.2.2, y1, s.1, s.2.1) U else 1) (fun ⟨_, _, _⟩ => rfl),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun y2 _ => ?_
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun y3 _ => (Finset.prod_filter _ _).symm
      rw [hLHS]
      simp_rw [← hRHS]
      exact chessboard_axis3_temporal hL1 β hg hg0 hg1 S1

    have hstep4 : ∀ (t3 t2 t1 : Fin N),
        (wilsonExpect4 N N β (fun U =>
          ∏ y1 : Fin N, ∏ y2 : Fin N, ∏ y3 : Fin N,
            ∏ s0 ∈ Finset.univ.filter (fun x0 : Fin N => (x0, t1, t2, t3) ∈ B),
              plaqFun4 g 0 1 (s0, y1, y2, y3) U)) ^ N ≤
        ∏ t0 : Fin N, if (t0, t1, t2, t3) ∈ B then
          wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) else 1 := by
      intro t3 t2 t1
      let π0 : Equiv.Perm (Fin 4) := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 0 3)

      let S0 : Fin N → Finset (Fin N × Fin N × Fin N) := fun t0 =>
        if (t0, t1, t2, t3) ∈ B then Finset.univ else ∅
      have hLHS : wilsonExpect4 N N β (fun U =>
            ∏ y1 : Fin N, ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s0 ∈ Finset.univ.filter (fun x0 : Fin N => (x0, t1, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s0, y1, y2, y3) U) =
          wilsonExpect4 N N β (fun U =>
            ∏ t0 : Fin N, ∏ s ∈ S0 t0, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, t0) U) := by
        conv_rhs => rw [← wilsonExpect4_permConfig4 π0 β]
        congr 1; funext U
        have hp : ∀ a b c d : Fin N,
            plaqFun4 g 0 3 (a, b, c, d) (permConfig4 π0 U) = plaqFun4 g 0 1 (d, a, c, b) U := by
          intro a b c d
          unfold plaqFun4
          rw [plaquetteHol4_permConfig4]
          have hπ0 : π0 0 = 1 := by decide
          have hπ3 : π0 3 = 0 := by decide
          have hsite : permSite4 π0 (a, b, c, d) = (d, a, c, b) := by
            unfold permSite4 symSiteOf symSiteCoord
            have h0 : π0.symm 0 = 3 := by decide
            have h1 : π0.symm 1 = 0 := by decide
            have h2 : π0.symm 2 = 2 := by decide
            have h3 : π0.symm 3 = 1 := by decide
            simp [h0, h1, h2, h3]
          rw [hπ0, hπ3, hsite]
          exact congrArg g (by
            rw [← SU2.normTrace_inv]; congr 1; simp only [plaquetteHol4]; group)
        simp_rw [hp]
        have hL_f : (∏ y1 : Fin N, ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s0 ∈ Finset.univ.filter (fun x0 : Fin N => (x0, t1, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s0, y1, y2, y3) U) =
            ∏ q : ((Fin N × Fin N) × Fin N) × Fin N,
              if (q.2, t1, t2, t3) ∈ B then plaqFun4 g 0 1 (q.2, q.1.1.1, q.1.1.2, q.1.2) U else 1 := by
          rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun y1 _ => Finset.prod_congr rfl fun y2 _ =>
            Finset.prod_congr rfl fun y3 _ => Finset.prod_filter _ _
        have hR_f : (∏ t0 : Fin N, ∏ s ∈ S0 t0, plaqFun4 g 0 1 (t0, s.1, s.2.2, s.2.1) U) =
            ∏ q : Fin N × (Fin N × Fin N × Fin N),
              if (q.1, t1, t2, t3) ∈ B then plaqFun4 g 0 1 (q.1, q.2.1, q.2.2.2, q.2.2.1) U else 1 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun t0 _ => ?_
          dsimp only [S0]
          by_cases hmem : (t0, t1, t2, t3) ∈ B <;> simp [hmem]
        rw [hL_f, hR_f]
        let e : ((Fin N × Fin N) × Fin N) × Fin N ≃ Fin N × (Fin N × Fin N × Fin N) :=
          { toFun := fun q => (q.2, (q.1.1.1, q.1.2, q.1.1.2))
            invFun := fun q => (((q.2.1, q.2.2.2), q.2.2.1), q.1)
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
        exact Fintype.prod_equiv e _ _ fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      have hRHS : ∀ t0 : Fin N,
          wilsonExpect4 N N β (fun U =>
            ∏ y0 : Fin N, ∏ s ∈ S0 t0, plaqFun4 g 0 3 (s.1, s.2.1, s.2.2, y0) U) =
          if (t0, t1, t2, t3) ∈ B then
            wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U)
          else 1 := by
        intro t0
        dsimp only [S0]
        by_cases hmem : (t0, t1, t2, t3) ∈ B
        · simp only [hmem, ↓reduceIte]
          rw [← wilsonExpect4_permConfig4 π0 β]
          congr 1; funext U
          have hp : ∀ a b c d : Fin N,
              plaqFun4 g 0 3 (a, b, c, d) (permConfig4 π0 U) = plaqFun4 g 0 1 (d, a, c, b) U := by
            intro a b c d
            unfold plaqFun4
            rw [plaquetteHol4_permConfig4]
            have hπ0 : π0 0 = 1 := by decide
            have hπ3 : π0 3 = 0 := by decide
            have hsite : permSite4 π0 (a, b, c, d) = (d, a, c, b) := by
              unfold permSite4 symSiteOf symSiteCoord
              have h0 : π0.symm 0 = 3 := by decide
              have h1 : π0.symm 1 = 0 := by decide
              have h2 : π0.symm 2 = 2 := by decide
              have h3 : π0.symm 3 = 1 := by decide
              simp [h0, h1, h2, h3]
            rw [hπ0, hπ3, hsite]
            exact congrArg g (by
              rw [← SU2.normTrace_inv]; congr 1; simp only [plaquetteHol4]; group)
          simp_rw [hp]
          let e : Fin N × (Fin N × Fin N × Fin N) ≃ Site4 N N :=
            { toFun := fun q => (q.1, q.2.1, q.2.2.2, q.2.2.1)
              invFun := fun y => (y.1, (y.2.1, y.2.2.2, y.2.2.1))
              left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl
              right_inv := fun ⟨_, _, _, _⟩ => rfl }
          rw [← Fintype.prod_prod_type (f := fun q : Fin N × (Fin N × Fin N × Fin N) =>
            plaqFun4 g 0 1 (q.1, q.2.1, q.2.2.2, q.2.2.1) U)]
          exact Fintype.prod_equiv e _ _ fun ⟨_, ⟨_, _, _⟩⟩ => rfl
        · simp only [hmem, ↓reduceIte, Finset.prod_empty, Finset.prod_const_one]
          unfold wilsonExpect4 wilsonPartition4
          simp_rw [one_mul]
          exact inv_mul_cancel₀ (wilsonPartition4_pos N N β).ne'
      rw [hLHS]
      simp_rw [← hRHS]
      exact chessboard_axis3_temporal hL1 β hg hg0 hg1 S0

    have hpow4 : (wilsonExpect4 N N β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U)) ^ (N ^ 4) ≤
        ∏ t3 : Fin N, ∏ t2 : Fin N, ∏ t1 : Fin N, ∏ t0 : Fin N,
          if (t0, t1, t2, t3) ∈ B then
            wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U)
          else 1 := by
      have h1_nn : 0 ≤ wilsonExpect4 N N β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U) :=
        hE_nn _ fun U => Finset.prod_nonneg fun _ _ => hg0 _
      have hc1 := pow_le_pow_left₀ (pow_nonneg h1_nn N) hstep1 (N ^ 3)
      rw [← pow_mul, show N * N ^ 3 = N ^ 4 by ring] at hc1
      refine hc1.trans ?_
      rw [← Finset.prod_pow]
      refine prod_le_prod_real Finset.univ _ _ (fun t3 _ => pow_nonneg
        (hE_nn _ fun U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          hg0 _) _) fun t3 _ => ?_
      have h2_nn : 0 ≤ wilsonExpect4 N N β (fun U =>
            ∏ y3 : Fin N, ∏ s ∈ S3 t3, plaqFun4 g 0 1 (s.1, s.2.1, s.2.2, y3) U) :=
        hE_nn _ fun U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hg0 _
      have hc2 := pow_le_pow_left₀ (pow_nonneg h2_nn N) (hstep2 t3) (N ^ 2)
      rw [← pow_mul, show N * N ^ 2 = N ^ 3 by ring] at hc2
      refine hc2.trans ?_
      rw [← Finset.prod_pow]
      refine prod_le_prod_real Finset.univ _ _ (fun t2 _ => pow_nonneg
        (hE_nn _ fun U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => hg0 _) _) fun t2 _ => ?_
      have h3_nn : 0 ≤ wilsonExpect4 N N β (fun U =>
            ∏ y2 : Fin N, ∏ y3 : Fin N,
              ∏ s01 ∈ Finset.univ.filter (fun p : Fin N × Fin N => (p.1, p.2, t2, t3) ∈ B),
                plaqFun4 g 0 1 (s01.1, s01.2, y2, y3) U) :=
        hE_nn _ fun U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => hg0 _
      have hc3 := pow_le_pow_left₀ (pow_nonneg h3_nn N) (hstep3 t3 t2) N
      rw [← pow_mul, show N * N = N ^ 2 by ring] at hc3
      refine hc3.trans ?_
      rw [← Finset.prod_pow]
      refine prod_le_prod_real Finset.univ _ _ (fun t1 _ => pow_nonneg
        (hE_nn _ fun U => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hg0 _) _)
        fun t1 _ => hstep4 t3 t2 t1
    refine hpow4.trans_eq ?_
    let e4 : ((Fin N × Fin N) × Fin N) × Fin N ≃ Site4 N N :=
      { toFun := fun q => (q.2, q.1.2, q.1.1.2, q.1.1.1)
        invFun := fun x => (((x.2.2.2, x.2.2.1), x.2.1), x.1)
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hprod_B : (∏ t3 : Fin N, ∏ t2 : Fin N, ∏ t1 : Fin N, ∏ t0 : Fin N,
          if (t0, t1, t2, t3) ∈ B then
            wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) else 1) =
        ∏ x : Site4 N N, if x ∈ B then
          wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) else 1 := by
      have hflat : (∏ t3 : Fin N, ∏ t2 : Fin N, ∏ t1 : Fin N, ∏ t0 : Fin N,
            if (t0, t1, t2, t3) ∈ B then
              wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) else 1) =
          ∏ q : ((Fin N × Fin N) × Fin N) × Fin N,
            if (q.2, q.1.2, q.1.1.2, q.1.1.1) ∈ B then
              wilsonExpect4 N N β (fun U => ∏ y : Site4 N N, plaqFun4 g 0 1 y U) else 1 := by
        rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
      rw [hflat]
      exact Fintype.prod_equiv e4 _ _ fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
    rw [hprod_B, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]

  obtain ⟨perm, hπ0, hπ1⟩ := exists_perm_orientation hμν
  let eSite : Site4 (2 * L) (2 * L) ≃ Site4 (2 * L) (2 * L) := permSite4Equiv perm
  let B : Finset (Site4 (2 * L) (2 * L)) := A.map eSite.symm.toEmbedding
  have hBcard : B.card = A.card := Finset.card_map _
  have hLHS_eq : wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqFun4 g μ ν x U) =
      wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U) := by
    rw [← wilsonExpect4_permConfig4 perm β (fun U => ∏ x ∈ B, plaqFun4 g 0 1 x U)]
    congr 1; funext U
    simp_rw [B, Finset.prod_map, Equiv.coe_toEmbedding]
    refine Finset.prod_congr rfl fun x _ => ?_
    unfold plaqFun4
    rw [plaquetteHol4_permConfig4, hπ0, hπ1]
    change g (SU2.normTrace (plaquetteHol4 U x μ ν)) =
      g (SU2.normTrace (plaquetteHol4 U (eSite (eSite.symm x)) μ ν))
    rw [eSite.apply_symm_apply]
  rw [hLHS_eq, wilsonExpect4_prod_orientation β g hμν, ← hBcard]
  exact h01 B

theorem wilson4D_polymer_chessboard_bound (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)]
    {β : ℝ} (hβ : 0 ≤ β) (η : ℝ) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (A : Finset (Site4 (2 * L) (2 * L))) :
    (wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U)) ^ ((2 * L) ^ 4) ≤
      (wilsonExpect4 (2 * L) (2 * L) β
        (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqDefInd4 η μ ν y U)) ^ A.card :=
  wilson4D_chessboard L hL hβ (roughStep_measurable η) (roughStep_nonneg η) (roughStep_le_one η) hμν A

lemma card_site4 (N : ℕ) : Fintype.card (Site4 N N) = N ^ 4 := by
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

theorem wilson4D_peierls_of_all_rough (L : ℕ) (hL : 2 ≤ L) [NeZero (2 * L)] {β : ℝ} (hβ : 0 ≤ β)
    {η r : ℝ} (hr : 0 ≤ r)
    (hall : wilsonExpect4 (2 * L) (2 * L) β
      (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqDefInd4 η 0 1 y U) ≤ r ^ (2 * L) ^ 4)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (A : Finset (Site4 (2 * L) (2 * L))) :
    wilsonExpect4 (2 * L) (2 * L) β (fun U => ∏ x ∈ A, plaqDefInd4 η μ ν x U) ≤ r ^ A.card := by
  have hE_nn : 0 ≤ wilsonExpect4 (2 * L) (2 * L) β
      (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqDefInd4 η 0 1 y U) := by
    unfold wilsonExpect4
    exact mul_nonneg (inv_nonneg.mpr (wilsonPartition4_pos _ _ β).le)
      (integral_nonneg fun U => mul_nonneg (Finset.prod_nonneg fun _ _ => plaqDefInd4_nonneg _ _ _ _ _)
        (Real.exp_pos _).le)
  have hcb := wilson4D_polymer_chessboard_bound L hL hβ η hμν A
  have horient := wilsonExpect4_prod_orientation (N := 2 * L) β (roughStep η) hμν
  change wilsonExpect4 (2 * L) (2 * L) β
      (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqDefInd4 η μ ν y U) =
    wilsonExpect4 (2 * L) (2 * L) β
      (fun U => ∏ y : Site4 (2 * L) (2 * L), plaqDefInd4 η 0 1 y U) at horient
  rw [horient] at hcb
  have hN : (2 * L) ^ 4 ≠ 0 := by have := NeZero.pos (2 * L); positivity
  refine le_of_pow_le_pow_left₀ hN (pow_nonneg hr _) (hcb.trans ?_)
  rw [← pow_mul, mul_comm A.card, pow_mul]
  exact pow_le_pow_left₀ hE_nn hall _

end YMMassGap.ScaleAnomaly
