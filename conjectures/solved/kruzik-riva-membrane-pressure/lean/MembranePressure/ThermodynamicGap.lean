module

public import MembranePressure.LinearAlgebra
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace MembranePressure

def firstTwoCols (F : Mat33) : Mat32 :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => F i 0
    | ⟨1, _⟩ => F i 1

def separableDensity (A : Mat32 → ℝ) (B : (Fin 3 → ℝ) → ℝ) (Φ : ℝ → ℝ) (F : Mat33) : EReal :=
  if 0 < F.det then
    ((A (firstTwoCols F) + B (matCol F 2) + Φ F.det : ℝ) : EReal)
  else
    ⊤

def bulkGibbs (e Φ : ℝ → ℝ) (π : ℝ) : ℝ :=
  sInf ((fun d : ℝ => e d + Φ d + π * d) '' Ioi (0 : ℝ))

def volGibbs (Φ : ℝ → ℝ) (π : ℝ) : ℝ :=
  sInf ((fun d : ℝ => Φ d + π * d) '' Ioi (0 : ℝ))

lemma firstTwoCols_withThirdCol (ξ : Mat32) (a : Fin 3 → ℝ) :
    firstTwoCols (withThirdCol ξ a) = ξ := by
  ext i j
  fin_cases j <;> simp [firstTwoCols, withThirdCol]

lemma matCol_two_withThirdCol (ξ : Mat32) (a : Fin 3 → ℝ) :
    matCol (withThirdCol ξ a) 2 = a := by
  ext i
  simp [matCol, withThirdCol]

lemma exists_lt_of_hasDerivAt_neg {Φ : ℝ → ℝ} {d₀ slope : ℝ}
    (hderiv : HasDerivAt Φ slope d₀) (hneg : slope < 0) :
    ∃ t : ℝ, d₀ < t ∧ Φ t < Φ d₀ := by
  have htend : Tendsto (_root_.slope Φ d₀) (𝓝[>] d₀) (𝓝 slope) := by
    rw [hasDerivAt_iff_tendsto_slope] at hderiv
    have hsub : Ioi d₀ ⊆ ({d₀} : Set ℝ)ᶜ := fun x hx => ne_of_gt hx
    exact hderiv.mono_left (nhdsWithin_mono d₀ hsub)
  have hev : ∀ᶠ t in 𝓝[>] d₀, _root_.slope Φ d₀ t < 0 :=
    htend.eventually (gt_mem_nhds hneg)
  have hgt : ∀ᶠ t in 𝓝[>] d₀, d₀ < t := self_mem_nhdsWithin
  obtain ⟨t, ht_neg, ht_gt⟩ := (hev.and hgt).exists
  rw [slope_def_field] at ht_neg
  refine ⟨t, ht_gt, ?_⟩
  have hpos : 0 < t - d₀ := sub_pos.mpr ht_gt
  have hmul : Φ t - Φ d₀ < 0 := by
    have := mul_neg_of_neg_of_pos ht_neg hpos
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
  linarith

theorem bulkGibbs_sub_lt_volGibbs_sub_of_pos {e Φ : ℝ → ℝ} {π d₀ d_v : ℝ}
    (hπ : 0 < π)
    (he_mono : StrictMonoOn e (Ioi (0 : ℝ)))
    (hd₀_pos : 0 < d₀)
    (hd₀_min : ∀ d : ℝ, 0 < d → e d₀ + Φ d₀ ≤ e d + Φ d)
    (hdv_pos : 0 < d_v)
    (hdv_min : ∀ d : ℝ, 0 < d → Φ d_v + π * d_v ≤ Φ d + π * d)
    (hΦ_bdd : BddBelow (Φ '' Ioi (0 : ℝ)))
    (hΦ_diff : DifferentiableAt ℝ Φ d_v)
    (hbulk_bdd : BddBelow ((fun d : ℝ => e d + Φ d + π * d) '' Ioi (0 : ℝ))) :
    bulkGibbs e Φ π - bulkGibbs e Φ 0 < volGibbs Φ π - volGibbs Φ 0 := by
  have hm0 : bulkGibbs e Φ 0 = e d₀ + Φ d₀ := by
    unfold bulkGibbs
    apply le_antisymm
    · exact csInf_le ⟨e d₀ + Φ d₀, by rintro _ ⟨d, hd, rfl⟩; simpa using hd₀_min d hd⟩
        ⟨d₀, hd₀_pos, by ring⟩
    · refine le_csInf ⟨e d₀ + Φ d₀, ⟨d₀, hd₀_pos, by ring⟩⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      simpa using hd₀_min d hd
  have hvπ : volGibbs Φ π = Φ d_v + π * d_v := by
    unfold volGibbs
    apply le_antisymm
    · exact csInf_le ⟨Φ d_v + π * d_v, by rintro _ ⟨d, hd, rfl⟩; exact hdv_min d hd⟩
        ⟨d_v, hdv_pos, rfl⟩
    · refine le_csInf ⟨Φ d_v + π * d_v, ⟨d_v, hdv_pos, rfl⟩⟩ ?_
      rintro _ ⟨d, hd, rfl⟩
      exact hdv_min d hd
  have hv0_le : ∀ d : ℝ, 0 < d → volGibbs Φ 0 ≤ Φ d := by
    intro d hd
    have hbdd0 : BddBelow ((fun x : ℝ => Φ x + 0 * x) '' Ioi (0 : ℝ)) := by
      simpa using hΦ_bdd
    exact csInf_le hbdd0 ⟨d, hd, by ring⟩
  have hmπ_le : ∀ d : ℝ, 0 < d → bulkGibbs e Φ π ≤ e d + Φ d + π * d := fun d hd =>
    csInf_le hbulk_bdd ⟨d, hd, rfl⟩
  rcases lt_trichotomy d₀ d_v with hlt | heq | hgt
  · have h1 : bulkGibbs e Φ π ≤ e d₀ + Φ d₀ + π * d₀ := hmπ_le d₀ hd₀_pos
    have h2 : volGibbs Φ 0 ≤ Φ d_v := hv0_le d_v hdv_pos
    have h3 : π * d₀ < π * d_v := mul_lt_mul_of_pos_left hlt hπ
    linarith
  · subst heq
    have hmin : IsLocalMin (fun d : ℝ => Φ d + π * d) d₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds hd₀_pos] with d hd
      exact hdv_min d hd
    have hmul : HasDerivAt (fun d : ℝ => π * d) π d₀ := by
      simpa using (hasDerivAt_id d₀).const_mul π
    have hderiv_sum : HasDerivAt (fun d : ℝ => Φ d + π * d) (deriv Φ d₀ + π) d₀ :=
      hΦ_diff.hasDerivAt.add hmul
    have hzero : deriv Φ d₀ + π = 0 := hmin.hasDerivAt_eq_zero hderiv_sum
    have hneg : deriv Φ d₀ < 0 := by linarith
    obtain ⟨t, ht_gt, ht_lt⟩ := exists_lt_of_hasDerivAt_neg hΦ_diff.hasDerivAt hneg
    have h1 : bulkGibbs e Φ π ≤ e d₀ + Φ d₀ + π * d₀ := hmπ_le d₀ hd₀_pos
    have h2 : volGibbs Φ 0 ≤ Φ t := hv0_le t (hd₀_pos.trans ht_gt)
    linarith
  · have h1 : bulkGibbs e Φ π ≤ e d_v + Φ d_v + π * d_v := hmπ_le d_v hdv_pos
    have h2 : volGibbs Φ 0 ≤ Φ d₀ := hv0_le d₀ hd₀_pos
    have h3 : e d_v < e d₀ := he_mono hdv_pos hd₀_pos hgt
    linarith

theorem volGibbs_sub_lt_bulkGibbs_sub_of_neg {e Φ : ℝ → ℝ} {π d_π d_v0 : ℝ}
    (hπ : π < 0)
    (he_mono : StrictMonoOn e (Ioi (0 : ℝ)))
    (hdπ_pos : 0 < d_π)
    (hdπ_min : ∀ d : ℝ, 0 < d → e d_π + Φ d_π + π * d_π ≤ e d + Φ d + π * d)
    (hdv0_pos : 0 < d_v0)
    (hdv0_min : ∀ d : ℝ, 0 < d → Φ d_v0 ≤ Φ d)
    (hΦπ_bdd : BddBelow ((fun d : ℝ => Φ d + π * d) '' Ioi (0 : ℝ)))
    (hΦ_diff : DifferentiableAt ℝ Φ d_v0)
    (hbulk0_bdd : BddBelow ((fun d : ℝ => e d + Φ d) '' Ioi (0 : ℝ))) :
    volGibbs Φ π - volGibbs Φ 0 < bulkGibbs e Φ π - bulkGibbs e Φ 0 := by
  let Φ' : ℝ → ℝ := fun d => Φ d + π * d
  have hpos : 0 < -π := neg_pos.mpr hπ
  have hdiff' : DifferentiableAt ℝ Φ' d_v0 :=
    hΦ_diff.add ((differentiableAt_const π).mul differentiableAt_id)
  have hbulk'_bdd : BddBelow ((fun d : ℝ => e d + Φ' d + -π * d) '' Ioi (0 : ℝ)) := by
    obtain ⟨m, hm⟩ := hbulk0_bdd
    refine ⟨m, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    have h1 := hm ⟨d, hd, rfl⟩
    dsimp only [Φ']
    linarith
  have hmain :=
    bulkGibbs_sub_lt_volGibbs_sub_of_pos (e := e) (Φ := Φ') (π := -π)
      (d₀ := d_π) (d_v := d_v0) hpos he_mono hdπ_pos
      (fun d hd => by simp only [Φ']; linarith [hdπ_min d hd])
      hdv0_pos
      (fun d hd => by simp only [Φ']; linarith [hdv0_min d hd])
      hΦπ_bdd hdiff' hbulk'_bdd
  have hb1 : bulkGibbs e Φ' (-π) = bulkGibbs e Φ 0 := by
    unfold bulkGibbs
    congr 1
    ext y
    simp only [Set.mem_image, Φ']
    constructor <;> rintro ⟨d, hd, rfl⟩ <;> exact ⟨d, hd, by ring⟩
  have hb2 : bulkGibbs e Φ' 0 = bulkGibbs e Φ π := by
    unfold bulkGibbs
    congr 1
    ext y
    simp only [Set.mem_image, Φ']
    constructor <;> rintro ⟨d, hd, rfl⟩ <;> exact ⟨d, hd, by ring⟩
  have hv1 : volGibbs Φ' (-π) = volGibbs Φ 0 := by
    unfold volGibbs
    congr 1
    ext y
    simp only [Set.mem_image, Φ']
    constructor <;> rintro ⟨d, hd, rfl⟩ <;> exact ⟨d, hd, by ring⟩
  have hv2 : volGibbs Φ' 0 = volGibbs Φ π := by
    unfold volGibbs
    congr 1
    ext y
    simp only [Set.mem_image, Φ']
    constructor <;> rintro ⟨d, hd, rfl⟩ <;> exact ⟨d, hd, by ring⟩
  rw [hb1, hb2, hv1, hv2] at hmain
  linarith

lemma not_const_shift_of_gap_pos {A : Mat32 → ℝ} {B : (Fin 3 → ℝ) → ℝ} {Φ : ℝ → ℝ}
    {π m0 vπ : ℝ}
    (hA_cont : Continuous A) (hA_conv : ConvexOn ℝ Set.univ A)
    (hB_nn : ∀ a : Fin 3 → ℝ, 0 ≤ B a)
    (hB_zero : B 0 = 0) (hB_cont0 : ContinuousAt B 0)
    (hm0 : ∀ F : Mat33, 0 < F.det → m0 ≤ A (firstTwoCols F) + B (matCol F 2) + Φ F.det)
    (hvπ : ∀ d : ℝ, 0 < d → vπ ≤ Φ d + π * d)
    (hgap : ∃ (F₀ : Mat33) (d₁ : ℝ), 0 < F₀.det ∧ 0 < d₁ ∧
      A (firstTwoCols F₀) + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det - m0 < vπ - Φ d₁)
    (E : (Mat32 → EReal) → (Mat32 → EReal))
    (hE_lo : ∀ (f : Mat32 → EReal) (h : Mat32 → ℝ), Continuous h → ConvexOn ℝ Set.univ h →
      (∀ ζ, (h ζ : EReal) ≤ f ζ) → ∀ ξ, (h ξ : EReal) ≤ E f ξ)
    (hE_hi : ∀ (f : Mat32 → EReal) (ξ : Mat32), f ξ ≠ ⊥ → E f ξ ≤ f ξ) :
    ¬ ∃ c : ℝ, ∀ ξ : Mat32,
      E (reducedDensity (pressureDensity (separableDensity A B Φ) π)) ξ =
        E (reducedDensity (separableDensity A B Φ)) ξ + (c : EReal) := by
  rintro ⟨c, hc⟩
  obtain ⟨F₀, d₁, hF₀_det, hd₁_pos, hstrict⟩ := hgap
  set W := separableDensity A B Φ
  set Wπ := pressureDensity W π
  have hW_lo : ∀ ζ : Mat32, (m0 : EReal) ≤ reducedDensity W ζ := by
    intro ζ
    refine le_iInf fun a => ?_
    unfold W separableDensity
    split_ifs with hdet
    · exact EReal.coe_le_coe_iff.mpr (hm0 _ hdet)
    · exact le_top
  have hWπ_lo : ∀ ζ : Mat32, ((A ζ + vπ : ℝ) : EReal) ≤ reducedDensity Wπ ζ := by
    intro ζ
    refine le_iInf fun a => ?_
    unfold Wπ pressureDensity W separableDensity
    split_ifs with hdet
    · rw [← EReal.coe_add]
      refine EReal.coe_le_coe_iff.mpr ?_
      rw [firstTwoCols_withThirdCol, matCol_two_withThirdCol]
      have h1 := hB_nn a
      have h2 := hvπ _ hdet
      linarith
    · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hW_nbot : ∀ ζ : Mat32, reducedDensity W ζ ≠ ⊥ := fun ζ =>
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe m0) (hW_lo ζ))
  have hWπ_nbot : ∀ ζ : Mat32, reducedDensity Wπ ζ ≠ ⊥ := fun ζ =>
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe (A ζ + vπ)) (hWπ_lo ζ))
  let ξ₀ : Mat32 := firstTwoCols F₀
  have hF₀_eq : withThirdCol ξ₀ (matCol F₀ 2) = F₀ := by
    ext i j
    fin_cases j <;> simp [withThirdCol, ξ₀, firstTwoCols, matCol]
  have hhi0 : E (reducedDensity Wπ) ξ₀ ≤
      ((A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det : ℝ) : EReal) := by
    calc
      E (reducedDensity Wπ) ξ₀ ≤ reducedDensity Wπ ξ₀ := hE_hi _ ξ₀ (hWπ_nbot ξ₀)
      _ ≤ Wπ (withThirdCol ξ₀ (matCol F₀ 2)) := iInf_le _ (matCol F₀ 2)
      _ = ((A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det : ℝ) : EReal) := by
        rw [hF₀_eq]
        simp [Wπ, pressureDensity, W, separableDensity, hF₀_det, ξ₀, EReal.coe_add]
  have hlo0 : (m0 : EReal) ≤ E (reducedDensity W) ξ₀ :=
    hE_lo _ (fun _ => m0) continuous_const (convexOn_const m0 convex_univ) hW_lo ξ₀
  have hc_hi : c ≤ A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det - m0 := by
    have h1 : (m0 : EReal) + (c : EReal) ≤
        ((A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det : ℝ) : EReal) := by
      calc
        (m0 : EReal) + (c : EReal) ≤ E (reducedDensity W) ξ₀ + (c : EReal) :=
          add_le_add hlo0 le_rfl
        _ = E (reducedDensity Wπ) ξ₀ := (hc ξ₀).symm
        _ ≤ ((A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det : ℝ) : EReal) := hhi0
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  set δ : ℝ := (vπ - Φ d₁) - (A ξ₀ + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det - m0)
  have hδ : 0 < δ := sub_pos.mpr hstrict
  have hB_ev : ∀ᶠ a in 𝓝 (0 : Fin 3 → ℝ), B a < δ := by
    have hlt : B 0 < δ := by rwa [hB_zero]
    exact hB_cont0.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hB_ev
  obtain ⟨r, hr_pos, hr⟩ := hB_ev
  let lam : ℝ := Real.sqrt (d₁ / r) + 1
  have hlam_pos : 0 < lam := by positivity
  let a_lam : Fin 3 → ℝ := fun i => if i = 2 then d₁ / lam ^ 2 else 0
  have ha_dist : dist a_lam 0 < r := by
    rw [dist_zero_right, pi_norm_lt_iff hr_pos]
    intro i
    have hsq : d₁ / r < lam ^ 2 := by
      have hsr : 0 ≤ Real.sqrt (d₁ / r) := Real.sqrt_nonneg _
      have hsq0 : Real.sqrt (d₁ / r) ^ 2 = d₁ / r :=
        Real.sq_sqrt (div_nonneg (le_of_lt hd₁_pos) (le_of_lt hr_pos))
      nlinarith
    have hdiv : d₁ / lam ^ 2 < r := by
      rw [div_lt_iff₀ (pow_pos hlam_pos 2)]
      have := (div_lt_iff₀ hr_pos).mp hsq
      linarith
    fin_cases i
    · simpa [a_lam] using hr_pos
    · simpa [a_lam] using hr_pos
    · simp only [a_lam, Real.norm_eq_abs]
      change |if (2 : Fin 3) = 2 then d₁ / lam ^ 2 else 0| < r
      simp only [↓reduceIte, abs_of_pos (div_pos hd₁_pos (pow_pos hlam_pos 2))]
      exact hdiv
  have hBa_lt : B a_lam < δ := hr ha_dist
  let ξ_lam : Mat32 := flatMat lam
  have hdet_lam : (withThirdCol ξ_lam a_lam).det = d₁ := by
    simpa [ξ_lam, a_lam] using
      (det_withThirdCol_flatMat lam (d₁ / lam ^ 2)).trans
        (mul_div_cancel₀ d₁ (ne_of_gt (pow_pos hlam_pos 2)))
  have hlo_lam : ((A ξ_lam + vπ : ℝ) : EReal) ≤ E (reducedDensity Wπ) ξ_lam :=
    hE_lo _ (fun ζ => A ζ + vπ) (hA_cont.add continuous_const)
      (hA_conv.add (convexOn_const vπ convex_univ)) hWπ_lo ξ_lam
  have hhi_lam : E (reducedDensity W) ξ_lam ≤ ((A ξ_lam + B a_lam + Φ d₁ : ℝ) : EReal) := by
    calc
      E (reducedDensity W) ξ_lam ≤ reducedDensity W ξ_lam := hE_hi _ ξ_lam (hW_nbot ξ_lam)
      _ ≤ W (withThirdCol ξ_lam a_lam) := iInf_le _ a_lam
      _ = ((A ξ_lam + B a_lam + Φ d₁ : ℝ) : EReal) := by
        simp [W, separableDensity, hdet_lam, hd₁_pos, firstTwoCols_withThirdCol,
          matCol_two_withThirdCol]
  have hc_lo : vπ - B a_lam - Φ d₁ ≤ c := by
    have h1 : ((A ξ_lam + vπ : ℝ) : EReal) ≤
        ((A ξ_lam + B a_lam + Φ d₁ : ℝ) : EReal) + (c : EReal) := by
      calc
        ((A ξ_lam + vπ : ℝ) : EReal) ≤ E (reducedDensity Wπ) ξ_lam := hlo_lam
        _ = E (reducedDensity W) ξ_lam + (c : EReal) := hc ξ_lam
        _ ≤ ((A ξ_lam + B a_lam + Φ d₁ : ℝ) : EReal) + (c : EReal) := add_le_add hhi_lam le_rfl
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  linarith

theorem not_const_shift_of_separable_pos {A : Mat32 → ℝ} {B : (Fin 3 → ℝ) → ℝ}
    {e Φ : ℝ → ℝ} {π d₀ d_v : ℝ}
    (hπ : 0 < π)
    (hA_cont : Continuous A) (hA_conv : ConvexOn ℝ Set.univ A)
    (hB_nn : ∀ a : Fin 3 → ℝ, 0 ≤ B a)
    (hB_zero : B 0 = 0) (hB_cont0 : ContinuousAt B 0)
    (he_lo : ∀ F : Mat33, 0 < F.det → e F.det ≤ A (firstTwoCols F) + B (matCol F 2))
    (he_attain : ∀ d : ℝ, 0 < d → ∃ F : Mat33, F.det = d ∧ A (firstTwoCols F) + B (matCol F 2) = e d)
    (he_mono : StrictMonoOn e (Ioi (0 : ℝ)))
    (hd₀_pos : 0 < d₀)
    (hd₀_min : ∀ d : ℝ, 0 < d → e d₀ + Φ d₀ ≤ e d + Φ d)
    (hdv_pos : 0 < d_v)
    (hdv_min : ∀ d : ℝ, 0 < d → Φ d_v + π * d_v ≤ Φ d + π * d)
    (hΦ_bdd : BddBelow (Φ '' Ioi (0 : ℝ)))
    (hΦ_diff : DifferentiableAt ℝ Φ d_v)
    (hbulk_bdd : BddBelow ((fun d : ℝ => e d + Φ d + π * d) '' Ioi (0 : ℝ))) :
    ¬ KruzikRivaConjectureFor (separableDensity A B Φ) π ∧
    ¬ KruzikRivaCellConjectureFor (separableDensity A B Φ) π := by
  have hgap_val := bulkGibbs_sub_lt_volGibbs_sub_of_pos hπ he_mono hd₀_pos hd₀_min
    hdv_pos hdv_min hΦ_bdd hΦ_diff hbulk_bdd
  have hm0_le : ∀ F : Mat33, 0 < F.det →
      bulkGibbs e Φ 0 ≤ A (firstTwoCols F) + B (matCol F 2) + Φ F.det := by
    intro F hdet
    have hm0_eq : bulkGibbs e Φ 0 ≤ e F.det + Φ F.det := by
      have hbdd : BddBelow ((fun d : ℝ => e d + Φ d + 0 * d) '' Ioi (0 : ℝ)) :=
        ⟨e d₀ + Φ d₀, by rintro _ ⟨d, hd, rfl⟩; simpa using hd₀_min d hd⟩
      exact csInf_le hbdd ⟨F.det, hdet, by ring⟩
    linarith [he_lo F hdet]
  have hvπ_le : ∀ d : ℝ, 0 < d → volGibbs Φ π ≤ Φ d + π * d := by
    intro d hd
    have hbdd : BddBelow ((fun x : ℝ => Φ x + π * x) '' Ioi (0 : ℝ)) :=
      ⟨Φ d_v + π * d_v, by rintro _ ⟨x, hx, rfl⟩; exact hdv_min x hx⟩
    exact csInf_le hbdd ⟨d, hd, rfl⟩
  let ε : ℝ := (volGibbs Φ π - volGibbs Φ 0 - (bulkGibbs e Φ π - bulkGibbs e Φ 0)) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hex_bulk : ∃ d_b : ℝ, 0 < d_b ∧ e d_b + Φ d_b + π * d_b < bulkGibbs e Φ π + ε := by
    have hne : ((fun d : ℝ => e d + Φ d + π * d) '' Ioi (0 : ℝ)).Nonempty :=
      ⟨e d₀ + Φ d₀ + π * d₀, d₀, hd₀_pos, rfl⟩
    obtain ⟨_, ⟨d_b, hd_b, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨d_b, hd_b, hlt⟩
  have hex_vol : ∃ d₁ : ℝ, 0 < d₁ ∧ Φ d₁ < volGibbs Φ 0 + ε := by
    have hne : ((fun d : ℝ => Φ d + 0 * d) '' Ioi (0 : ℝ)).Nonempty :=
      ⟨Φ d₀ + 0 * d₀, d₀, hd₀_pos, rfl⟩
    obtain ⟨_, ⟨d₁, hd₁, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (volGibbs Φ 0) hε)
    refine ⟨d₁, hd₁, ?_⟩
    dsimp only at hlt
    linarith
  obtain ⟨d_b, hd_b, hdb_lt⟩ := hex_bulk
  obtain ⟨d₁, hd₁, hd₁_lt⟩ := hex_vol
  obtain ⟨F₀, hF₀_det, hF₀_eq⟩ := he_attain d_b hd_b
  have hgap : ∃ (F₀ : Mat33) (d₁ : ℝ), 0 < F₀.det ∧ 0 < d₁ ∧
      A (firstTwoCols F₀) + B (matCol F₀ 2) + Φ F₀.det + π * F₀.det - bulkGibbs e Φ 0 <
        volGibbs Φ π - Φ d₁ := by
    refine ⟨F₀, d₁, by rwa [hF₀_det], hd₁, ?_⟩
    rw [hF₀_eq, hF₀_det]
    dsimp only [ε] at hdb_lt hd₁_lt
    linarith
  refine ⟨?_, ?_⟩
  · exact not_const_shift_of_gap_pos hA_cont hA_conv hB_nn hB_zero hB_cont0 hm0_le hvπ_le hgap
      quasiconvexEnvelope
      (fun f h hc hcv hle ξ => le_quasiconvexEnvelope_of_convexOn hc hcv hle ξ)
      (fun f ξ _ => quasiconvexEnvelope_le ξ)
  · exact not_const_shift_of_gap_pos hA_cont hA_conv hB_nn hB_zero hB_cont0 hm0_le hvπ_le hgap
      quasiconvexCellEnvelope
      (fun f h hc hcv hle ξ =>
        (le_quasiconvexEnvelope_of_convexOn hc hcv hle ξ).trans
          (quasiconvexEnvelope_le_quasiconvexCellEnvelope f ξ))
      (fun f ξ hbot => quasiconvexCellEnvelope_le hbot)

end MembranePressure
