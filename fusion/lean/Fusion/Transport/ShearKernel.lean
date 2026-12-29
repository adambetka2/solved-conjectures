module

public import Fusion.Transport.ShearHeat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry

variable {S : Cell} {F : Flux S} {n : ℕ} {v : Flow S} {k θ Θ ρ ν l ζ t H : ℝ} {f : ℝ → ℝ}

def carried (f : ℝ → ℝ) : Test := fun z => f (z.1*z.2)

theorem carried_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (carried f) :=
  hf.comp (contDiff_fst.mul contDiff_snd)

theorem carried_error (ha : admissible S k θ) (ht : θ ≤ Θ)
    (n : ℕ) (hρ : 0 < ρ) (hv : transverse v ζ) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hf : MarkedProfile S.R S.Q ρ t H f) (z : Rect S) :
    |moving k θ v (carried f) z| ≤ driftCharge S n Θ ρ ζ H * activeMass n ρ t H z := by
  have hb : jetPeak S.R S.Q Θ (fun _ => 1) ≤ shearNorm n S.R S.Q Θ ρ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have he := moving_error ha ht hρ hv hp hH contDiff_const hb hf z
  have hc : marked (fun _ => 1) f = carried f := by funext x; simp [marked,carried]
  simpa only [hc,moving_const,zero_mul,sub_zero] using he

theorem profile_balance (hs : F.shelteredFlow k θ Θ ν l ζ v) (hl : 0 < l)
    (hn : dominates n S.R S.Q Θ ν (gapRadius l)) (ht : |t| ≤ S.R*S.Q)
    (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ (gapRadius l)*(S.a+S.R*ζ) ≤ H)
    (hf : MarkedProfile S.R S.Q (gapRadius l) t H f)
    (he : ∀ x, 2*gapRadius l ≤ x → f x = kernel t (S.R*H) x) :
    |F.output (carried f)-envelope S k t (S.R*H)| ≤
      shearError S k ζ t H (transferCost n S.R S.Q Θ (gapRadius l)) := by
  have hu := carried_smooth hf.smooth
  obtain ⟨hi,ho⟩ := hs.steady (carried f) hu
  have hh : bentInput S k (fun x y => carried f (x,y)) = envelope S k t (S.R*H) :=
    S.incident_congr (hu.continuous.comp (S.bent_continuous k))
      ((kernel_smooth _ _).continuous.comp (label_continuous S k)) fun x hx =>
        he _ (pad_scale hl hs.pad x hx)
  rw [ho,hh,add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
    ((active_integrable F n (gapRadius l) t H).const_mul _)
    (carried_error hs.valid hs.ceiling n (gap_pos hl) hs.cross hp hH hf)).trans ?_)
  rw [integral_const_mul]
  exact shelter_payment hs hl hn ht hp hH hc

theorem shear_relative (hs : F.shelteredFlow k θ Θ ν l ζ v) (hl : 0 < l)
    (hn : dominates n S.R S.Q Θ ν (gapRadius l)) (ht : |t| ≤ S.R*S.Q)
    (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ (gapRadius l)*(S.a+S.R*ζ) ≤ H) :
    |F.output (focus t (S.R*H))-envelope S k t (S.R*H)| ≤
      shearError S k ζ t H (transferCost n S.R S.Q Θ (gapRadius l)) := by
  have hi := broad_profile S.span S.depth (gap_pos hl) ht hp hH
  have hj := trim_profile S.span S.depth (gap_pos hl) hp hH
    (kernel_smooth _ _) (scaled_kernel S.span hp t)
  have h₁ := (abs_le.mp (profile_balance hs hl hn ht hp hH hc hj (fun x hx => trim_on (gap_pos hl) hx _))).1
  have h₂ := (abs_le.mp (profile_balance hs hl hn ht hp hH hc hi (fun x hx => broad_on (gap_pos hl) hx _ _))).2
  have hu := (focus_smooth t (S.R*H)).continuous
  have hv := F.output_compare (carried_smooth hj.smooth).continuous hu fun _ _ _ _ =>
    trim_le _ (kernel_pos _ _ _).le
  have hw := F.output_compare hu (carried_smooth hi.smooth).continuous fun _ _ _ _ =>
    broad_le _ _ _ _
  exact abs_le.mpr ⟨by linarith only [h₁,hv],by linarith only [h₂,hw]⟩

end Island

end Fusion.Transport
