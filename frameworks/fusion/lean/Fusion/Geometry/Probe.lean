module

public import Fusion.Geometry.Section

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

theorem section_response : SectionTarget := by
  intro m A Z u x y a₀ b t p
  have hd : 0 < 1 + m ^ 2 := by positivity
  unfold coordinate residual normalField tangentField axial shear layer
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · ring
  · ring
  · rw [mul_pow, Real.sq_sqrt hd.le]
  · field_simp
    ring

theorem shear_gap (m k : ℝ) :
    shear m - shear k = 2 * (m - k) * (1 - m * k) / ((1 + m ^ 2) * (1 + k ^ 2)) := by
  unfold shear
  field_simp
  ring

theorem shear_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ shear m := by
  unfold shear
  positivity

theorem shear_pos {m : ℝ} (hm : 0 < m) : 0 < shear m := by
  unfold shear
  positivity

theorem shear_neg (m : ℝ) : shear (-m) = -shear m := by
  simp [shear, neg_div]

namespace Section

variable {S : Section} {σ H h t m A Z e : ℝ}

theorem tilt_mul {k : ℝ} (hm : |m| ≤ S.M) (hk : |k| ≤ S.M) : m * k < 1 := by
  calc
    m * k ≤ |m * k| := le_abs_self _
    _ = |m| * |k| := abs_mul _ _
    _ ≤ S.M * S.M := mul_le_mul hm hk (abs_nonneg _) S.nonneg
    _ < 1 := by nlinarith [S.nonneg, S.small]

theorem ordered_shear {k : ℝ} (hk : -S.M ≤ k) (hkm : k < m) (hm : m ≤ S.M) :
    shear k < shear m := by
  apply sub_pos.mp
  rw [shear_gap]
  have hmk := tilt_mul (S := S) (abs_le.mpr ⟨hk.trans hkm.le, hm⟩)
    (abs_le.mpr ⟨hk, hkm.le.trans hm⟩)
  have := sub_pos.mpr hmk
  have := sub_pos.mpr hkm
  positivity

theorem ordered_weak {k : ℝ} (hk : -S.M ≤ k) (hkm : k ≤ m) (hm : m ≤ S.M) :
    shear k ≤ shear m := by
  rcases hkm.eq_or_lt with rfl | hkm
  · exact le_rfl
  · exact (ordered_shear hk hkm hm).le

theorem extreme_mono (S : Section) {q : ℝ} (htq : t ≤ q) : S.extreme t ≤ S.extreme q :=
  add_le_add_right (mul_le_mul_of_nonneg_left htq (add_nonneg S.lever.le S.tangent)) _

theorem demand_le (ha : |A| ≤ S.F) (hz : |Z| ≤ S.T) :
    |S.demand m A Z| ≤ S.extreme |m| := by
  unfold demand extreme
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add (abs_of_pos S.lever).le hz)

theorem command_le (S : Section) : S.admissible S.command := by
  intro v
  exact abs_le.mpr (Set.projIcc (-S.I) S.I (neg_le_self S.reach) v).property

theorem centered_error (h : ℝ) (hs : S.state m A Z) (he : |e| ≤ σ) :
    |S.error 0 h S.command m A Z e| ≤ S.radius σ h |m| := by
  have hZ := mul_le_mul_of_nonneg_right hs.2.2 (abs_nonneg m)
  rw [← abs_mul] at hZ
  have hlin : |S.demand m A Z - reading 0 h m A e| ≤ σ + S.T * |m| + |S.offset h (|m|)| := by
    have habs : |S.offset h m| = |S.offset h (|m|)| := by
      rcases le_total 0 m with hm | hm
      · rw [abs_of_nonneg hm]
      · rw [abs_of_nonpos hm, show S.offset h (-m) = -S.offset h m by
          unfold offset
          rw [shear_neg]
          ring, abs_neg]
    rw [show S.demand m A Z - reading 0 h m A e = -e + Z * m + S.offset h m by
      unfold demand reading normalField offset
      ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ habs.le)
    exact (abs_add_le _ _).trans (add_le_add ((abs_neg _).le.trans he) hZ)
  have hd := demand_le (m := m) hs.2.1 hs.2.2
  have hs₁ : S.extreme |m| - S.I ≤ S.radius σ h |m| := le_max_left _ _
  have hs₂ : σ + S.T * |m| + |S.offset h (|m|)| ≤ S.radius σ h |m| := le_max_right _ _
  change |S.demand m A Z - S.command (reading 0 h m A e)| ≤ _
  rw [abs_le] at hd hlin ⊢
  unfold command
  rw [Set.coe_projIcc]
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  · rw [sub_le_comm]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

theorem mirror_conflict (hσ : 0 ≤ σ) (hw : S.wide σ H) (hh : h ∈ Icc 0 H)
    (ht : t ∈ Icc 0 S.M) (x : ℝ) :
    ∃ A Z e : ℝ, S.state t A Z ∧ |e| ≤ σ ∧
      reading x h t A e = reading x h (-t) (-A) (-e) ∧
      |S.demand t A Z| = σ + S.T * t + |S.offset h t| := by
  have ht' : |t| = t := abs_of_nonneg ht.1
  have hst := shear_nonneg ht.1
  have hsh := ordered_weak ((neg_nonpos.mpr S.nonneg).trans ht.1) ht.2 (le_refl _)
  have hc : σ + h * shear t ≤ S.F :=
    (add_le_add_right (mul_le_mul hh.2 hsh hst (hh.1.trans hh.2)) _).trans hw
  have hz := S.tangent
  have hpos := mul_nonneg hh.1 hst
  have hu := mul_nonneg hz ht.1
  have hr (e : ℝ) : reading x h t (-h * shear t - e) e =
      reading x h (-t) (-(-h * shear t - e)) (-e) := by
    unfold reading normalField
    rw [shear_neg, show axial (-t) = axial t by simp [axial]]
    ring
  rcases le_total 0 (S.offset h t) with hp | hp
  · refine ⟨_, S.T, -σ, ⟨ht'.le.trans ht.2, abs_le.mpr ⟨by linarith, by linarith⟩,
      (abs_of_nonneg hz).le⟩, by simp [abs_of_nonneg hσ], hr (-σ), ?_⟩
    rw [abs_of_nonneg hp]
    unfold demand offset at *
    rw [abs_of_nonneg (by linarith)]
    ring
  · refine ⟨_, -S.T, σ, ⟨ht'.le.trans ht.2, abs_le.mpr ⟨by linarith, by linarith⟩,
      by simp [abs_of_nonneg hz]⟩, (abs_of_nonneg hσ).le, hr σ, ?_⟩
    rw [abs_of_nonpos hp]
    unfold demand offset at *
    rw [abs_of_nonpos (by linarith)]
    ring

theorem unavoidable (hσ : 0 ≤ σ) (hw : S.wide σ H) (hh : h ∈ Icc 0 H)
    (x : ℝ) (π : ℝ → ℝ) (hπ : S.admissible π) (ht : t ∈ Icc 0 S.M) :
    ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧ |m| = t ∧
      S.radius σ h t ≤ |S.error x h π m A Z e| := by
  unfold radius
  rcases le_total (σ + S.T * t + |S.offset h t|) (S.extreme t - S.I) with hc | hc
  · rw [max_eq_left hc]
    refine ⟨t, S.F, S.T, 0, ⟨(abs_of_nonneg ht.1).le.trans ht.2, (abs_of_nonneg S.normal).le,
      (abs_of_nonneg S.tangent).le⟩, by simpa using hσ, abs_of_nonneg ht.1, ?_⟩
    apply le_trans _ (le_abs_self _)
    exact sub_le_sub_left (le_trans (le_abs_self _) (hπ _)) _
  · rw [max_eq_right hc]
    obtain ⟨A,Z,e,hs,he,hr,hd⟩ := mirror_conflict hσ hw hh ht x
    have hs' : S.state (-t) (-A) Z := by simpa [state] using hs
    by_cases hd₁ : σ + S.T * t + |S.offset h t| ≤ |S.error x h π t A Z e|
    · exact ⟨t, A, Z, e, hs, he, abs_of_nonneg ht.1, hd₁⟩
    · refine ⟨-t,-A,Z,-e,hs',by simpa using he, by simp [abs_of_nonneg ht.1], ?_⟩
      unfold error residual at hd₁ ⊢
      rw [hr] at hd₁
      unfold demand at hd
      rw [← hd] at hd₁ ⊢
      have hh' := abs_le.mp (le_of_not_ge hd₁)
      rcases le_total 0 (A + (S.L + Z) * t) with hp | hp
      · rw [abs_of_nonneg hp] at hh' ⊢
        exact le_trans (by linarith) (neg_le_abs _)
      · rw [abs_of_nonpos hp] at hh' ⊢
        exact le_trans (by linarith) (le_abs_self _)

theorem single_profile (hσ : 0 ≤ σ) (hw : S.wide σ H) (W : ℝ → ℝ) :
    S.single σ H W ↔ ∃ h ∈ Icc 0 H, ∀ t ∈ Icc 0 S.M, S.radius σ h t ≤ W t := by
  constructor
  · rintro ⟨x,h,π,hh,hπ,hs⟩
    refine ⟨h,hh,fun t ht => ?_⟩
    obtain ⟨m,A,Z,e,hst,he,hm,hl⟩ := unavoidable hσ hw hh x π hπ ht
    simpa [hm] using hl.trans (hs m A Z e hst he)
  · rintro ⟨h,hh,hfit⟩
    exact ⟨0,h,S.command,hh,S.command_le,fun m A Z e hs he =>
      (centered_error h hs he).trans (hfit |m| ⟨abs_nonneg _,hs.1⟩)⟩

theorem single_iff (hσ : 0 ≤ σ) (hH : 0 ≤ H) (hw : S.wide σ H) (W : ℝ → ℝ) :
    S.single σ H W ↔ S.positionTest σ H W := by
  rw [single_profile hσ hw]
  constructor
  · rintro ⟨h,hh,hfit⟩ t ht
    have hh' (q : ℝ) (hq : q ∈ Icc 0 S.M) : |S.offset h q| ≤ S.room σ W q := by
      have := (max_le_iff.mp (hfit q hq)).2
      unfold room
      linarith
    have hlow : S.L * t - S.room σ W t ≤ h * shear t := by
      have hdev := (abs_le.mp (hh' t ht)).2
      unfold offset at hdev
      linarith
    refine ⟨(max_le_iff.mp (hfit t ht)).1, (abs_nonneg _).trans (hh' t ht),
      hlow.trans (mul_le_mul_of_nonneg_right hh.2 (shear_nonneg ht.1)), fun q hq => ?_⟩
    have hhigh : h * shear q ≤ S.L * q + S.room σ W q := by
      have hdev := (abs_le.mp (hh' q hq)).1
      unfold offset at hdev
      linarith
    apply (mul_le_mul_of_nonneg_right hlow (shear_nonneg hq.1)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hhigh (shear_nonneg ht.1)
  · intro test
    let V : Set ℝ := insert 0 {z : ℝ | ∃ t ∈ Ioc 0 S.M,
      z = (S.L * t - S.room σ W t) / shear t}
    have hzero : (0 : ℝ) ∈ V := mem_insert _ _
    have hupper : ∀ z ∈ V, z ≤ H := by
      rintro z (rfl | ⟨q,hq,rfl⟩)
      · exact hH
      · exact (div_le_iff₀ (shear_pos hq.1)).mpr (test q ⟨hq.1.le,hq.2⟩).2.2.1
    have hbd : BddAbove V := ⟨H,hupper⟩
    refine ⟨sSup V,⟨le_csSup hbd hzero,csSup_le ⟨_,hzero⟩ hupper⟩,fun t ht => ?_⟩
    obtain ⟨hsat,hroom,_,_⟩ := test t ht
    refine max_le hsat ?_
    have hbound : |S.offset (sSup V) t| ≤ S.room σ W t := by
      rcases ht.1.eq_or_lt with he | hp
      · simpa [← he, offset, shear] using hroom
      have hlow : S.L * t - S.room σ W t ≤ sSup V * shear t :=
        (div_le_iff₀ (shear_pos hp)).mp
          (le_csSup hbd (Or.inr ⟨t, ⟨hp, ht.2⟩, rfl⟩))
      have hhigh : sSup V * shear t ≤ S.L * t + S.room σ W t := by
        apply (le_div_iff₀ (shear_pos hp)).mp
        apply csSup_le ⟨_,hzero⟩
        rintro z (rfl | ⟨q,hq,rfl⟩)
        · exact div_nonneg (add_nonneg (mul_nonneg S.lever.le hp.le) hroom) (shear_nonneg hp.le)
        · exact (div_le_div_iff₀ (shear_pos hq.1) (shear_pos hp)).mpr
            ((test q ⟨hq.1.le,hq.2⟩).2.2.2 t ht)
      unfold offset
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    unfold room at hbound
    linarith

end Section

theorem probe_design : ProbeTarget := by
  intro S σ H hσ hH hw
  refine ⟨S.command_le, fun h hh => ⟨?_,?_⟩, Section.single_iff hσ hH hw⟩
  · exact fun _ _ _ _ hs he => Section.centered_error h hs he
  · exact fun x π hπ _ ht => Section.unavoidable hσ hw hh x π hπ ht

end Fusion.Geometry
