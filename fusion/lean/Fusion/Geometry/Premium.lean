module

public import Fusion.Geometry.Values
public import Fusion.Geometry.Widths

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

namespace Pulse

variable {P : Pulse} {S : Section} {σ H h E m A Z : ℝ}

theorem scale_transfer (P : Pulse) (hm : |m| ≤ S.M) (E : ℝ) :
    P.scale E / ratio S ≤ |P.signed m E| ∧ |P.signed m E| ≤ ratio S * P.scale E := by
  refine layer_comparison P.p _ _ _ _ _ _ _ P.layer_pos ?_ ?_ P.span P.width P.thickness
  · have h₁ : 1 ≤ √(1 + m ^ 2) := by
      simpa using Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg m))
    exact le_mul_of_one_le_right P.layer_pos.le h₁
  · unfold ratio layer
    rw [mul_comm _ P.a₀]
    apply mul_le_mul_of_nonneg_left _ P.layer_pos.le
    apply sqrt_le_sqrt
    exact add_le_add_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg m) hm 2) _

theorem fitted_band (P : Pulse) (hE : 0 ≤ E) (hd : S.fitted σ H h E) : P.band S σ H h E := by
  refine ⟨hd.1, hd.2.1, ?_, ?_⟩
  · intro m A Z e hs he
    refine le_trans ?_ (P.scale_transfer hs.1 E).2
    exact Transport.abs_thick_mono (P.positive m) P.span
      ((hd.2.2.1 m A Z e hs he).trans (abs_of_nonneg hE).ge)
  · intro x k hk f hf
    obtain ⟨m, A, Z, e, hs, he, hl⟩ := hd.2.2.2 x k hk f hf
    refine ⟨m, A, Z, e, hs, he, (P.scale_transfer hs.1 E).1.trans ?_⟩
    exact Transport.abs_thick_mono (P.positive m) P.span ((abs_of_nonneg hE).le.trans hl)

end Pulse

theorem observation_premium : PremiumTarget := by
  intro P S σ H h E _ _ hE hd
  have hb := P.fitted_band hE hd
  refine ⟨hb, fun hi => ⟨P.no_cost hi, ?_⟩⟩
  rw [P.no_cost hi, sub_zero]
  have hu : Pulse.ratio S * P.scale E ∈ P.observed S σ h :=
    ⟨0, S.command, hb.2.1, hb.2.2.1⟩
  have hl (z : ℝ) (hz : z ∈ P.observed S σ h) : P.scale E / Pulse.ratio S ≤ z := by
    obtain ⟨x, f, hf, he⟩ := hz
    obtain ⟨m, A, Z, e, hs, hn, hd'⟩ := hb.2.2.2 x h hb.1 f hf
    exact hd'.trans (he m A Z e hs hn)
  have hn : (P.observed S σ h).Nonempty := ⟨_, hu⟩
  exact ⟨hn.ne_empty, le_csInf hn hl, csInf_le ⟨_, fun _ => hl _⟩ hu⟩

end Fusion.Geometry
