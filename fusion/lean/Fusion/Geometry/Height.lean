module

public import Fusion.Geometry.Probe
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Section

open Set Real

variable {S : Section} {σ H h t r v : ℝ}

theorem certify_height (hσ : 0 ≤ σ) (hw : S.wide σ H) (hh : h ∈ Icc 0 H)
    (hu : ∀ t ∈ Icc 0 S.M, S.T * t + |S.offset h t| ≤ v)
    (hl : ∀ k : ℝ, ∃ t ∈ Icc 0 S.M, v ≤ S.T * t + |S.offset k t|) :
    S.fitted σ H h (max (S.extreme S.M - S.I) (σ + v)) := by
  refine ⟨hh,S.command_le,?_,?_⟩
  · intro m A Z e hs he
    apply (centered_error h hs he).trans
    exact max_le_max (sub_le_sub (S.extreme_mono hs.1) le_rfl) (by
      rw [add_assoc]
      exact add_le_add_right (hu _ ⟨abs_nonneg _,hs.1⟩) _)
  · intro x k hk π hπ
    rcases le_total (σ + v) (S.extreme S.M - S.I) with hi | hi
    · obtain ⟨m,A,Z,e,hs,he,_,hlo⟩ := unavoidable hσ hw hk x π hπ ⟨S.nonneg,le_rfl⟩
      exact ⟨m,A,Z,e,hs,he,(max_eq_left hi).le.trans ((le_max_left _ _).trans hlo)⟩
    · obtain ⟨q,hq,hv⟩ := hl k
      obtain ⟨m,A,Z,e,hs,he,_,hlo⟩ := unavoidable hσ hw hk x π hπ hq
      refine ⟨m,A,Z,e,hs,he,(max_eq_right hi).le.trans (le_trans ?_ hlo)⟩
      exact le_max_of_le_right (by rw [add_assoc]; exact add_le_add_right hv _)

theorem slope_bound {m k : ℝ} (hk : -S.M ≤ k) (hkm : k ≤ m) (hm : m ≤ S.M) :
    2 * (1 - S.M ^ 2) * (m - k) ≤ (shear m - shear k) * (1 + S.M ^ 2) ^ 2 := by
  have hm' := abs_le.mpr ⟨hk.trans hkm,hm⟩
  have hk' := abs_le.mpr ⟨hk,hkm.trans hm⟩
  have hmk : m * k ≤ S.M ^ 2 := by
    simpa [← abs_mul, sq] using (le_abs_self (m * k)).trans
      ((abs_mul _ _).le.trans (mul_le_mul hm' hk' (abs_nonneg _) S.nonneg))
  have hsh := sub_nonneg.mpr (ordered_weak hk hkm hm)
  calc
    _ ≤ 2 * (m - k) * (1 - m * k) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkm) (sub_nonneg.mpr hmk)]
    _ = (shear m - shear k) * ((1 + m ^ 2) * (1 + k ^ 2)) := by
      rw [shear_gap, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hsh
      rw [sq (1 + S.M ^ 2)]
      exact mul_le_mul (by nlinarith [sq_le_sq.mpr (hm'.trans (le_abs_self _))])
        (by nlinarith [sq_le_sq.mpr (hk'.trans (le_abs_self _))]) (by positivity) (by positivity)

theorem high_tangent_fit (hσ : 0 ≤ σ) (hw : S.wide σ H) (hh : S.tangentHeight ≤ H)
    (hT : 2 * S.L * S.M ^ 2 ≤ S.T * (1 + S.M ^ 2)) :
    S.fitted σ H S.tangentHeight (max (S.extreme S.M - S.I) (σ + S.T * S.M)) := by
  have hl := S.lever
  have hpos : 0 ≤ S.tangentHeight := by unfold tangentHeight; positivity
  have h₀ : S.tangentHeight * shear S.M = S.L * S.M := by
    unfold tangentHeight shear
    field_simp
  apply certify_height hσ hw ⟨hpos,hh⟩
  · intro t ht
    have hgap := slope_bound ((neg_nonpos.mpr S.nonneg).trans ht.1) ht.2 (le_refl _)
    have hslope : (S.L - S.T) * (S.M - t) ≤
        S.tangentHeight * (shear S.M - shear t) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 1 + S.M ^ 2 by positivity)
      unfold tangentHeight
      nlinarith only [mul_le_mul_of_nonneg_left hgap hl.le,
        mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr ht.2)]
    have hoff : S.offset S.tangentHeight t ≤ 0 := by
      unfold offset tangentHeight shear
      have hsq : 1 + t ^ 2 ≤ 1 + S.M ^ 2 := by nlinarith [ht.1,ht.2]
      have ht₀ := ht.1
      rw [sub_nonpos]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hl.le ht₀)]
    rw [abs_of_nonpos hoff]
    unfold offset
    linarith
  · exact fun k => ⟨S.M,⟨S.nonneg,le_rfl⟩,le_add_of_nonneg_right (abs_nonneg _)⟩

theorem double_contact (S : Section) (hdr : 0 < 1 - r ^ 2) (t : ℝ) :
      2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2) - (S.balanceHeight r * shear t - (S.L - S.T) * t) =
        (S.L - S.T) * (t - r) ^ 2 * (t * (1 - r ^ 2) + 2 * r) /
          ((1 - r ^ 2) * (1 + t ^ 2)) := by
    unfold balanceHeight shear
    field_simp
    ring

theorem low_tangent_fit (hσ : 0 ≤ σ) (hw : S.wide σ H)
    (hlt : S.T < S.L) (hr : S.contact r) (ha : S.balanceHeight r ≤ H) :
    S.fitted σ H (S.balanceHeight r)
      (max (S.extreme S.M - S.I) (σ + 2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2))) := by
  obtain ⟨hr₀,hrM,heq⟩ := hr
  have hr₁ := hrM.trans S.small
  have hdr : 0 < 1 - r ^ 2 := by nlinarith
  have hlt' := sub_pos.mpr hlt
  have hm := hr₀.trans hrM
  have hpos : 0 ≤ S.balanceHeight r := by unfold balanceHeight; positivity
  let v := 2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2)
  have hv : 0 ≤ v := by unfold v; positivity
  have hdbl := S.double_contact hdr
  change _ = v at heq
  apply certify_height hσ hw ⟨hpos,ha⟩
  · intro t ht
    have ht₀ := ht.1
    have htM := ht.2
    have hdiff : S.balanceHeight r * shear t - (S.L - S.T) * t ≤ v := by
      rw [← sub_nonneg, hdbl]
      positivity
    have hs : t * shear S.M ≤ S.M * shear t := by
      unfold shear
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + t ^ 2 ≤ 1 + S.M ^ 2 by nlinarith)
        (mul_nonneg hm.le ht₀)]
    have he : (S.L + S.T) * t - S.balanceHeight r * shear t ≤ v := by
      apply le_of_mul_le_mul_left _ hm
      nlinarith only [mul_le_mul_of_nonneg_left hs hpos, mul_le_mul_of_nonneg_right htM hv,
        congrArg (fun z => z * t) heq]
    rw [← le_sub_iff_add_le', abs_le]
    unfold offset
    constructor <;> linarith
  · intro k
    rcases le_total k (S.balanceHeight r) with hk | hk
    · refine ⟨S.M, ⟨hm.le,le_rfl⟩, ?_⟩
      have hk' := mul_le_mul_of_nonneg_right hk (shear_nonneg hm.le)
      have := le_abs_self (S.offset k S.M)
      unfold offset at *
      linarith
    · refine ⟨r, ⟨hr₀.le, hrM.le⟩, ?_⟩
      have hk' := mul_le_mul_of_nonneg_right hk (shear_nonneg hr₀.le)
      have := neg_le_abs (S.offset k r)
      have hd : v - (S.balanceHeight r * shear r - (S.L - S.T) * r) = 0 := by
        simpa using hdbl r
      change v ≤ _
      unfold offset at *
      linarith

theorem contact_exists (hreg : S.T * (1 + S.M ^ 2) < 2 * S.L * S.M ^ 2) :
    ∃ r, S.contact r := by
  have hM : 0 < S.M := lt_of_le_of_ne S.nonneg (by
    intro he
    rw [← he] at hreg
    linarith [S.tangent])
  let f (z : ℝ) := (S.L + S.T) * S.M * (1 - z ^ 2) * (1 + S.M ^ 2) -
    (S.L - S.T) * (1 + z ^ 2) ^ 2 * S.M - 2 * (S.L - S.T) * z ^ 3 * (1 + S.M ^ 2)
  have hf : ContinuousOn f (Icc 0 S.M) := by unfold f; fun_prop
  have hf₀ : 0 < f 0 := by
    unfold f
    nlinarith only [mul_pos (add_pos_of_pos_of_nonneg S.lever S.tangent) (pow_pos hM 3),
      mul_nonneg S.tangent hM.le]
  have hfM : f S.M < 0 := by
    unfold f
    nlinarith only [mul_lt_mul_of_pos_right hreg
      (show 0 < 2 * S.M * (1 + S.M ^ 2) by positivity)]
  obtain ⟨z,hz,hf'⟩ := intermediate_value_Ioo' hM.le hf (show (0:ℝ) ∈ Ioo (f S.M) (f 0)
    from ⟨hfM,hf₀⟩)
  have hd : 0 < 1 - z ^ 2 := by nlinarith [hz.1,hz.2.trans S.small]
  refine ⟨z,hz.1,hz.2,?_⟩
  unfold balanceHeight shear
  unfold f at hf'
  field_simp
  linarith

theorem contact_height (hr : S.contact r) (hlt : S.T < S.L) :
    S.balanceHeight r ≤ S.tangentHeight := by
  obtain ⟨hr₀,hrM,heq⟩ := hr
  have hr₁ := hrM.trans S.small
  have hdr : 0 < 1 - r ^ 2 := by nlinarith
  have hlt' := sub_pos.mpr hlt
  have hm := hr₀.trans hrM
  by_contra! h
  have hsm : S.tangentHeight * shear S.M = S.L * S.M := by
    unfold tangentHeight shear
    field_simp
  have hdbl := S.double_contact hdr S.M
  have hdiff : S.balanceHeight r * shear S.M - (S.L - S.T) * S.M ≤
      2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2) := by
    rw [← sub_nonneg, hdbl]
    positivity
  have hM := mul_lt_mul_of_pos_right h (shear_pos hm)
  linarith

end Fusion.Geometry.Section

namespace Fusion.Geometry

theorem tangent_design : TangentTarget := by
  intro S σ H hσ _ hw hh
  refine ⟨Section.high_tangent_fit hσ hw hh, fun hc => ⟨Section.contact_exists hc, ?_⟩⟩
  intro r hr
  have hlt : S.T < S.L := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 1 + S.M ^ 2 by positivity)
    have hm : S.M ^ 2 < 1 := by nlinarith [S.nonneg,S.small]
    nlinarith only [hc, mul_lt_mul_of_pos_left hm S.lever]
  exact Section.low_tangent_fit hσ hw hlt hr ((Section.contact_height hr hlt).trans hh)

theorem cubic_design : CubicTarget := by
  intro S σ H r hσ _ hw hT hr₀ hr₁ hM hh
  have hdr : 0 < 1 - r ^ 2 := by nlinarith
  have hrM : r < S.M := by
    rw [hM,lt_div_iff₀ hdr]
    nlinarith [pow_pos hr₀ 3]
  have hc : S.contact r := by
    refine ⟨hr₀,hrM,?_⟩
    unfold Section.balanceHeight shear
    rw [hT,hM]
    field_simp
    ring
  have hh' : S.balanceHeight r = S.optimumHeight r := by
    simp [Section.balanceHeight,Section.optimumHeight,hT]
  have he : 2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2) = S.L * S.M * r ^ 2 := by
    rw [hT,hM]
    ring
  have hf := Section.low_tangent_fit hσ hw (hT ▸ S.lever : S.T < S.L) hc (hh'.le.trans hh)
  rwa [hh',he] at hf

end Fusion.Geometry
