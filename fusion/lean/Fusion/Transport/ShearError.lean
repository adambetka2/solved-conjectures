module

public import Fusion.Transport.MarkDrift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry

def activeMass {S : Cell} (n : ℕ) (ρ t H : ℝ) (z : Rect S) : ℝ :=
  moment n (z.1,z.2)*broad ρ t (S.R*H) (z.1.val*z.2.val)

def driftCharge (S : Cell) (n : ℕ) (Θ ρ ζ H : ℝ) : ℝ :=
  shearCost n S.R S.Q Θ ρ*shearScale S ζ H

variable {S : Cell} {u : Test} {n : ℕ} {v : Flow S} {k θ Θ ρ ζ t H : ℝ} {f : ℝ → ℝ}

theorem active_nonneg (n : ℕ) (ρ t H : ℝ) (z : Rect S) : 0 ≤ activeMass n ρ t H z :=
  mul_nonneg (moment_nonneg _ _) (kernel_pos _ _ _).le

theorem active_integrable (F : Flux S) (n : ℕ) (ρ t H : ℝ) :
    Integrable (activeMass n ρ t H) (F.heat : Measure (Rect S)) := by
  have hc : Continuous (@activeMass S n ρ t H) :=
    ((moment_smooth _).continuous.comp
      (continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal)).mul
      ((broad_smooth _ _ _).continuous.comp (continuous_fst.subtypeVal.mul continuous_snd.subtypeVal))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem charge_valid (S : Cell) (n : ℕ) (Θ : ℝ) (hρ : 0 < ρ) (hz : 0 ≤ ζ) (hp : 0 < H) :
    0 ≤ driftCharge S n Θ ρ ζ H :=
  mul_nonneg (cost_pos n Θ S.span S.depth hρ).le (scale_nonneg S hz hp)

theorem profile_payment (n : ℕ) (Θ : ℝ) (hρ : 0 < ρ) (hz : 0 ≤ ζ) (hp : 0 < H)
    (t : ℝ) (z : Rect S) (he : ρ ≤ z.1.val*z.2.val) :
    shearNorm n S.R S.Q Θ ρ * (profileCost S.R S.Q ρ*broad ρ t (S.R*H) (z.1.val*z.2.val)) *
      markFactor S.R S.Q * shearScale S ζ H ≤
      driftCharge S n Θ ρ ζ H * activeMass n ρ t H z := by
  have hc := charge_valid S n Θ hρ hz hp
  have hs := mul_le_mul_of_nonneg_right (moment_inf n hρ he)
    (show 0 ≤ broad ρ t (S.R*H) (z.1.val*z.2.val) from (kernel_pos _ _ _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hc)
  unfold driftCharge shearCost
  exact le_of_eq (by field_simp)

theorem mark_payment {e : ℝ} (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hρ : 0 < ρ) (hv : transverse v ζ) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hu : ContDiff ℝ 2 u) (hb : jetPeak S.R S.Q Θ u ≤ shearNorm n S.R S.Q Θ ρ)
    (hf : MarkedProfile S.R S.Q ρ t H f) (z : Rect S)
    (hc : |e| ≤ shearNorm n S.R S.Q Θ ρ) (hzero : z.1.val*z.2.val < ρ → e*f (z.1.val*z.2.val) = 0) :
    |S.a^2*(e*f (z.1.val*z.2.val)+slopeCost k u z.1 z.2*deriv f (z.1.val*z.2.val)+
      Geometry.normSq k z.1 z.2*u (z.1,z.2)*deriv (deriv f) (z.1.val*z.2.val))+
      u (z.1,z.2)*across v z*deriv f (z.1.val*z.2.val)| ≤
        driftCharge S n Θ ρ ζ H * activeMass n ρ t H z := by
  rcases lt_or_ge (z.1.val*z.2.val) ρ with he|he
  · obtain ⟨hl,hr⟩ := hf.flat _ he
    rw [hzero he,hr,hl]
    simpa using mul_nonneg (charge_valid S n Θ hρ hv.1 hp) (active_nonneg n ρ t H z)
  have hj := jet_bound hu ha ht hb z
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hm := (hv.2 z).trans (mul_le_mul_of_nonneg_left (radius_span hx hy) hv.1)
  exact (shear_mark_estimate hp hH hv.1 (norm_pos _ _ _ _ _).le hc hj.slope hj.curve hj.value hm
    (hf.scaled _ (label_span hx hy))).trans (profile_payment n Θ hρ hv.1 hp t z he)

theorem moving_error (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hρ : 0 < ρ) (hv : transverse v ζ) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hu : ContDiff ℝ 2 u) (hb : jetPeak S.R S.Q Θ u ≤ shearNorm n S.R S.Q Θ ρ)
    (hf : MarkedProfile S.R S.Q ρ t H f) (z : Rect S) :
    |moving k θ v (marked u f) z-moving k θ v u z*f (z.1.val*z.2.val)| ≤
      driftCharge S n Θ ρ ζ H * activeMass n ρ t H z := by
  have he := mark_payment (e := 0) ha ht hρ hv hp hH hu hb hf z
    (by rw [abs_zero]; exact (norm_pos _ _ _ _ _).le) (fun _ => zero_mul _)
  rw [moving_mark k θ v hu hf.smooth,add_assoc,add_sub_cancel_left]
  simpa only [zero_mul,zero_add] using he

theorem slip_error (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hρ : 0 < ρ) (hv : transverse v ζ) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hu : ContDiff ℝ 2 u) (hb : jetPeak S.R S.Q Θ u ≤ shearNorm n S.R S.Q Θ ρ)
    (hf : MarkedProfile S.R S.Q ρ t H (trim ρ f)) (z : Rect S) :
    |moving k θ v (marked u (trim ρ f)) z-slip k θ v u z*trim ρ f (z.1.val*z.2.val)| ≤
      driftCharge S n Θ ρ ζ H * activeMass n ρ t H z := by
  rw [slip_mark k θ v hu hf.smooth,add_assoc,add_sub_cancel_left]
  exact mark_payment ha ht hρ hv hp hH hu hb hf z (jet_bound hu ha ht hb z).normal fun he => by
    rw [(trim_off hρ he f).eq_of_nhds,mul_zero]

end Island

end Fusion.Transport
