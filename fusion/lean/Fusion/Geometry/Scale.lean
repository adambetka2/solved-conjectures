module

public import Fusion.Geometry.Signature
public import Fusion.Geometry.Leverage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

namespace Pulse

variable {P : Pulse} {d : ℝ}

theorem profile_positive (P : Pulse) (hd : 0 < d) : 0 < P.profile d := by
  have ha := P.layer_pos
  have hb := P.width
  have hn := angle_pos ha P.span
  have hy : 0 < |d| := abs_pos.mpr hd.ne'
  unfold profile
  split
  · have hδ := angle_pos ha (add_pos hb hy)
    unfold transverse
    positivity
  · have hδ := angle_pos ha hy
    unfold grazing
    positivity

theorem small_positive (P : Pulse) (hd : 0 < d) : 0 < P.small d := by
  have h₁ := P.profile_positive hd
  have h₂ : 0 < |d| := abs_pos.mpr hd.ne'
  have h₃ := P.profile_positive (lt_max_of_lt_right h₂ : 0 < max P.w |d|)
  unfold small scaled
  split_ifs <;> positivity

theorem signature (hp : P.p = 1 ∨ P.p = 2) (d : ℝ) :
    P.small d ≤ P.scale d ∧ P.scale d ≤ P.large d ∧ (0 < d → 0 < P.small d) := by
  have ha := P.layer_pos
  have hr := P.span
  have hb := P.width
  rcases P.thickness.eq_or_lt with he | hw
  · have ht := ribbon_bounds P.a₀ P.R P.b d ha hr hb
    refine ⟨?_, ?_, P.small_positive⟩
    · rcases hp with h | h
      · simpa [small, scale, profile, h, ← he, thick_zero_width] using ht.1
      · simpa [small, scale, profile, h, ← he, thick_zero_width] using ht.2.2.1
    · rcases hp with h | h
      · simpa [large, scale, profile, h, ← he, thick_zero_width] using ht.2.1
      · simpa [large, scale, profile, h, ← he, thick_zero_width] using ht.2.2.2.1
  · have ht := (thickness_bounds P.a₀ P.R P.b P.w d ha hr hb hw).2.2
    refine ⟨?_, ?_, P.small_positive⟩
    · rcases hp with h | h
      · simpa [small, scale, profile, h, hw.ne', scaled] using ht.1
      · simpa [small, scale, profile, h, hw.ne', scaled] using ht.2.2.1
    · rcases hp with h | h
      · simpa [large, scale, profile, h, hw.ne', scaled] using ht.2.1
      · simpa [large, scale, profile, h, hw.ne', scaled] using ht.2.2.2

theorem scale_pos (hp : P.p = 1 ∨ P.p = 2) (hd : 0 < d) : 0 < P.scale d :=
  (P.small_positive hd).trans_le (signature hp d).1

theorem ratio_positive (S : Section) : 0 < ratio S := by unfold ratio; positivity

theorem ratio_ge (S : Section) : 1 ≤ ratio S := by
  simpa [ratio] using sqrt_le_sqrt (le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg S.M))

theorem scale_mono (P : Pulse) {d e : ℝ} (hd : 0 ≤ d) (he : d ≤ e) : P.scale d ≤ P.scale e :=
  abs_thick_mono P.layer_pos P.span ((abs_of_nonneg hd).le.trans (he.trans (le_abs_self _)))

theorem scale_continuous (P : Pulse) : Continuous P.scale :=
  (thick_continuous P.p P.a₀ P.R P.b P.w).abs

end Pulse

theorem signature_test : SignatureTarget := by
  refine ⟨fun _ hp => Pulse.signature hp, ?_⟩
  intro D S B J r hb hc hs hp hu hl
  have hn := (Pulse.ratio_positive S).le
  apply diagnostic_separation D S B J r hb hc hs
  exact ⟨lt_of_le_of_lt (add_le_add_left
      (B.baseline_mono (mul_le_mul_of_nonneg_left (Pulse.signature hp _).2.1 hn)) _) hu,
    hl.trans_le (B.baseline_mono (div_le_div_of_nonneg_right (Pulse.signature hp _).1 hn))⟩

end Fusion.Geometry
