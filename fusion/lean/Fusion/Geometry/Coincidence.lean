module

public import Fusion.Geometry.LabelMass
public import Fusion.Geometry.Matched

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable {D : Hardware} {S : Section} {c : Cell} {m A Z u ρ h k : ℝ}

theorem label_parameter (hh : h ∈ Ioc 0 1) (hw : labelWidth c h k) :
    2 * k ≤ c.w + c.b := by
  rcases hw with hj | ⟨_, hb⟩
  · exact hj.trans ((mul_le_of_le_one_right c.thickness hh.2).trans
      (le_add_of_nonneg_right c.width.le))
  · exact hb.trans ((mul_le_of_le_one_right c.width.le (pow_le_one₀ hh.1.le hh.2)).trans
      (le_add_of_nonneg_left c.thickness))

theorem uniform_source (hT : S.T < S.L) (hs : S.state m A Z) (hu : |u| ≤ S.I)
    (hc : D.matchesCell S m A Z u c) (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1)
    (hk : 0 < k) (hw : labelWidth c h k)
    (hm : 4 * (S.F + S.I + c.w + c.b) * ρ ≤ (S.L - S.T) * k ^ 2) : c.labelMass ρ ≤ 2 * h := by
  let V := S.F + S.I + c.w + c.b
  have hv : 0 < V := add_pos_of_nonneg_of_pos
    (add_nonneg (add_nonneg S.normal S.reach) c.thickness) c.width
  have hk' : k ≤ V := by
    unfold V
    linarith [S.normal, S.reach, label_parameter hh hw]
  have hw' := (label_mass c ρ h hρ hh).1 k hk hw
  rcases le_total (2 * |c.m| * V) (S.L - S.T) with he | he
  · have hy : S.L - S.T ≤ 2 * (|c.c| - |c.m| * (c.w + c.b)) := by
      obtain ⟨_, _, _, _, _, _, _, hc', hm'⟩ := hc
      have ha := mul_le_mul_of_nonneg_left ((abs_sub A u).trans (add_le_add hs.2.1 hu))
        (abs_nonneg c.m)
      rw [← abs_mul, hm'] at ha
      rw [hm', hc']
      unfold V at he
      rw [hm'] at he
      linarith [(abs_le.mp ha).1, (abs_le.mp hs.2.2).2, le_abs_self (S.L + m * (A - u) - Z)]
    apply le_trans (hw'.1 _) (by linarith [hh.1])
    apply le_of_mul_le_mul_left _ (show 0 < 2 * V by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hk' (mul_nonneg (sub_nonneg.mpr hT.le) hk.le)
    have h₂ := mul_le_mul_of_nonneg_right hy (mul_nonneg hv.le hk.le)
    change 4 * V * ρ ≤ _ at hm
    linarith
  · apply hw'.2
    apply le_of_mul_le_mul_left _ (show 0 < 2 * V by positivity)
    change 4 * V * ρ ≤ _ at hm
    linarith [mul_le_mul_of_nonneg_right he (sq_nonneg k)]

theorem aligned_source (hb : D.box S) (hT : S.L ≤ S.T) :
    ∃ m A Z u c, S.state m A Z ∧ |u| ≤ S.I ∧
      D.matchesCell S m A Z u c ∧ ∀ ρ : ℝ, 0 < ρ → c.labelMass ρ = 1 := by
  have hs : S.state 0 0 S.L := ⟨by simpa using S.nonneg, by simpa using S.normal,
    (abs_of_pos S.lever).le.trans hT⟩
  have hu : |(0 : ℝ)| ≤ S.I := by simpa using S.reach
  obtain ⟨c, hc⟩ := matching_cell hb hs hu
  refine ⟨0, 0, S.L, 0, c, hs, hu, hc, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hy, hm⟩ := hc
  intro ρ _
  have he (x : ℝ) : lowLabel ρ (x * c.sourceY x) = 1 := by
    norm_num [Cell.sourceY, hm, hy, lowLabel]
  simp only [Cell.labelMass, he, Cell.incident_const]

theorem dipole_reach (S : Section) {N : ℝ} (hn : |N| ≤ S.F + S.I) :
    ∃ A u : ℝ, |A| ≤ S.F ∧ |u| ≤ S.I ∧ A - u = N := by
  refine ⟨N - S.command N, -S.command N, ?_, by rw [abs_neg]; exact S.command_le _, by ring⟩
  unfold Section.command
  rw [coe_projIcc, abs_le]
  have h := abs_le.mp hn
  have hf := S.normal
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  · rw [sub_le_comm]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

theorem root_criterion (hb : D.box S) (hm : |m| ≤ S.M) :
    (∃ A Z u c, S.state m A Z ∧ |u| ≤ S.I ∧ D.matchesCell S m A Z u c ∧
      c.d = 0 ∧ c.c = 0) ↔ |S.L * axial m| ≤ S.T ∧ |S.L * shear m| ≤ S.F + S.I := by
  constructor
  · rintro ⟨A, Z, u, c, hs, hu, ⟨_, _, _, _, _, _, hd, hc, _⟩, hd', hc'⟩
    rw [hd, Section.demand] at hd'
    rw [hc] at hc'
    have hz : S.L * axial m = Z := by
      unfold axial
      field_simp
      linear_combination hc' - m * hd'
    have hn : S.L * shear m = -(A - u) := by
      unfold shear
      field_simp
      linear_combination hd' + m * hc'
    rw [hz, hn, abs_neg]
    exact ⟨hs.2.2, (abs_sub _ _).trans (add_le_add hs.2.1 hu)⟩
  · rintro ⟨hz, hn⟩
    obtain ⟨A, u, ha, hu, he⟩ := dipole_reach S ((abs_neg _).le.trans hn)
    have hs : S.state m A (S.L * axial m) := ⟨hm, ha, hz⟩
    obtain ⟨c, hc⟩ := matching_cell hb hs hu
    refine ⟨_, _, _, c, hs, hu, hc, ?_⟩
    obtain ⟨_, _, _, _, _, _, hd, hy, _⟩ := hc
    rw [hd, hy, Section.demand, show A + (S.L + S.L * axial m) * m - u =
      A - u + (S.L + S.L * axial m) * m by ring, he]
    unfold axial shear
    constructor <;> field_simp <;> ring

end Hardware

theorem label_geometry : SourceTarget := by
  intro D S hb
  exact ⟨fun hT _ _ _ _ _ hs hu hc _ _ _ hρ hh hk hw =>
    Hardware.uniform_source hT hs hu hc hρ hh hk hw, Hardware.aligned_source hb,
    fun _ hm => Hardware.root_criterion hb hm⟩

end Fusion.Geometry
