module

public import Fusion.Geometry.Array

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Bank

open Set

variable {n : ℕ} (B : Bank n) (j : Axis) {D m k A A' u : ℝ}

theorem common_reading :
    (∃ v, B.reports j m A v ∧ B.reports j k A' v) ↔
    ∃ z, |z - (A - A')| ≤ 2 * B.bias ∧ ∀ i, |z + B.gap j m k i| ≤ 2 * B.noise i := by
  constructor
  · rintro ⟨v,⟨b,hb,hv⟩,⟨c,hc,hw⟩⟩
    refine ⟨A - A' + b - c,?_,fun i => ?_⟩
    · rw [abs_le] at hb hc ⊢
      constructor <;> linarith
    · have h₁ := abs_le.mp (hv i)
      have h₂ := abs_le.mp (hw i)
      unfold gap
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro ⟨z,hz,hgap⟩
    let β := (z - (A - A')) / 2
    have hβ : |β| ≤ B.bias := by
      unfold β
      rw [abs_le] at hz ⊢
      constructor <;> linarith
    refine ⟨fun i => (A + B.trace j m i + A' + B.trace j k i) / 2,
      ⟨β,hβ,fun i => ?_⟩,⟨-β,by simpa using hβ,fun i => ?_⟩⟩ <;>
      have h := abs_le.mp (hgap i) <;>
      unfold gap at h <;> unfold β <;> rw [abs_le] <;> constructor <;> linarith

theorem raw_interval (z : ℝ) :
    z ∈ Icc (sSup (B.lefts j D m k)) (sInf (B.rights j D m k)) ↔
    |z| ≤ 2 * (D + B.bias) ∧ ∀ i, |z + B.gap j m k i| ≤ 2 * B.noise i := by
  have hl : BddAbove (B.lefts j D m k) :=
    ((finite_range _).insert _).bddAbove
  have hr : BddBelow (B.rights j D m k) :=
    ((finite_range _).insert _).bddBelow
  constructor
  · rintro ⟨ha,hb⟩
    have hu := (le_csSup hl (mem_insert _ _)).trans ha
    have hv := hb.trans (csInf_le hr (mem_insert _ _))
    refine ⟨abs_le.mpr ⟨by linarith,hv⟩,fun i => ?_⟩
    have h₁ : -2 * B.noise i - B.gap j m k i ≤ z :=
      (le_csSup hl (Or.inr (mem_range_self i))).trans ha
    have h₂ : z ≤ 2 * B.noise i - B.gap j m k i :=
      hb.trans (csInf_le hr (Or.inr (mem_range_self i)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro ⟨hz,hi⟩
    rw [abs_le] at hz
    refine ⟨csSup_le ⟨_,mem_insert _ _⟩ ?_, le_csInf ⟨_,mem_insert _ _⟩ ?_⟩
    · rintro x (rfl | ⟨i,rfl⟩)
      · linarith
      · linarith [abs_le.mp (hi i)]
    · rintro x (rfl | ⟨i,rfl⟩)
      · linarith
      · linarith [abs_le.mp (hi i)]

theorem calibrated_difference (ha : |A| ≤ D) (ha' : |A'| ≤ D) :
    (∃ v, B.reports j m A v ∧ B.reports j k A' v) ↔
      B.overlap j D m k ∧ A - A' ∈ Icc (B.interval j D m k).left (B.interval j D m k).right := by
  have hd : |A - A'| ≤ 2 * D := (abs_sub _ _).trans (by linarith)
  rw [common_reading]
  unfold overlap interval
  simp only [mem_Icc,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨z,hz,hg⟩
    have hb : |z| ≤ 2 * (D + B.bias) := by
      rw [abs_le] at hd hz ⊢
      constructor <;> linarith
    obtain ⟨h₁,h₂⟩ := (B.raw_interval (D := D) (m := m) (k := k) j z).mpr ⟨hb,hg⟩
    rw [abs_le] at hz hd
    exact ⟨h₁.trans h₂,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨hc,⟨_,hl⟩,_,hr⟩
    let z := max (sSup (B.lefts j D m k)) (A - A' - 2 * B.bias)
    have h₁ : z ∈ Icc (sSup (B.lefts j D m k)) (sInf (B.rights j D m k)) :=
      ⟨le_max_left _ _,max_le hc (by linarith)⟩
    refine ⟨z,abs_le.mpr ⟨?_,?_⟩,((B.raw_interval j z).mp h₁).2⟩
    · linarith [show A - A' - 2 * B.bias ≤ z from le_max_right _ _]
    · have : z ≤ A - A' + 2 * B.bias := max_le (by linarith) (by linarith [B.bias_nonneg])
      linarith

theorem interval_range (hu : u ∈ Icc (B.interval j D m k).left (B.interval j D m k).right) :
    |u| ≤ 2 * D := by
  obtain ⟨h₁,h₂⟩ := hu
  exact abs_le.mpr ⟨by linarith [(le_max_left _ _).trans h₁], h₂.trans (min_le_left _ _)⟩

end Fusion.Geometry.Bank
