module

public import Fusion.Geometry.ReceiverRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem signed_charge (ha : admissible c k θ) (hd : d.valid) (hv : d.fits k θ v)
    (hf : F.movingSteady k θ v) :
    |d.β*occupation F k θ-(charge c k d.e-F.output (receiver c d.e))| ≤
      d.ν*occupation F k θ+d.cost c k θ*F.weighted := by
  let R := reach c d.e
  let U := receiver c d.e
  let M := max 2 (k^2*c.a^2+shearCap c k θ)
  obtain ⟨hi,he⟩ := hf U (receiver_regular _ _)
  obtain ⟨hj,hw⟩ := F.spread_law hf
  have hp := gain_int ha F
  have h₁ := hp.const_mul d.ν
  have h₂ := F.weighted_integrable.const_mul M
  have hh : ‖∫ z, moving k θ v U z+d.β*gainMass k θ z+
      secondCurrent k v z/(2*R^2) ∂(F.heat : Measure (Rect c))‖ ≤
      ∫ z, d.ν*gainMass k θ z+M*(z.1.val^2+z.2.val^2) ∂(F.heat : Measure (Rect c)) :=
    norm_integral_le_of_norm_le (h₁.add h₂) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact rate_error ha hd hv z)
  have hj' : Integrable (fun z => moving k θ v U z+d.β*gainMass k θ z) (F.heat : Measure (Rect c)) :=
    hi.add (hp.const_mul d.β)
  rw [Real.norm_eq_abs,integral_add hj' (hj.div_const (2*R^2)),
    integral_add hi (hp.const_mul d.β),integral_const_mul,integral_div,← hw,
    integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hh
  change F.output U = charge c k d.e + ∫ z, moving k θ v U z ∂(F.heat : Measure (Rect c)) at he
  rw [← sub_eq_iff_eq_add'.mpr he] at hh
  change |F.output U-charge c k d.e+d.β*occupation F k θ+F.spread k/(2*R^2)| ≤
    d.ν*occupation F k θ+M*F.weighted at hh
  have hu := (F.projected_spread ha hf (hv.transverse ha hd)).2.1
  have hr : 0 < R := reach_pos _ _
  have hx : |F.spread k/(2*R^2)| ≤ spreadCost c k d.net/R^2*F.weighted := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*R^2)]
    exact (div_le_div_of_nonneg_right hu (by positivity)).trans_eq (by ring)
  change |d.β*occupation F k θ-(charge c k d.e-F.output U)| ≤
    d.ν*occupation F k θ+(M+spreadCost c k d.net/R^2)*F.weighted
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp hx]

theorem signed_moment (ha : admissible c k θ) (hd : d.valid) (hv : d.fits k θ v)
    (hf : F.movingSteady k θ v) :
    -(d.ζ*occupation F k θ) ≤ d.e*d.ω*occupation F k θ-(F.labelMoment-c.labelInput k) ∧
    d.e*d.ω*occupation F k θ-(F.labelMoment-c.labelInput k) ≤
      d.ζ*occupation F k θ+4*(k^2*c.a^2)*F.weighted := by
  obtain ⟨hi,he⟩ := F.moment_law hf
  have hg := gain_int ha F
  have hp := hg.const_mul (d.e*d.ω)
  have he' := hg.const_mul d.ζ
  have hT := F.weighted_integrable.const_mul (4*(k^2*c.a^2))
  have hl := integral_mono he'.neg (hp.sub hi) fun z => (bias_error ha hd hv z).1
  have hu := integral_mono (hp.sub hi) (he'.add hT) fun z => (bias_error ha hd hv z).2
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply] at hl hu
  rw [integral_neg,integral_const_mul,integral_sub hp hi,integral_const_mul,← he] at hl
  rw [integral_sub hp hi,integral_const_mul,← he,integral_add he' hT,integral_const_mul,
    integral_const_mul] at hu
  exact ⟨hl,hu⟩

end Fusion.Geometry.Flight
