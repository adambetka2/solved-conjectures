module

public import Fusion.Transport.ShearError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry

def transferCost (n : ℕ) (R Q Θ ρ : ℝ) : ℝ :=
  max 1 (max (4*shearCost n R Q Θ ρ) (shearCost n R Q Θ ρ*(2*moment n (R,Q))))

def shelterMass {S : Cell} (F : Flux S) (n : ℕ) (ρ t H : ℝ) : ℝ :=
  ∫ z, activeMass n ρ t H z ∂(F.heat : Measure (Rect S))

variable {S : Cell} {F : Flux S} {n : ℕ} {v : Flow S} {k θ Θ ρ ν l ζ t H : ℝ}

theorem transfer_one (n : ℕ) (R Q Θ ρ : ℝ) : 1 ≤ transferCost n R Q Θ ρ := le_max_left _ _

theorem charge_small (hz : 0 ≤ ζ) (hp : 0 < H)
    (hc : transferCost n S.R S.Q Θ ρ*(S.a+S.R*ζ) ≤ H) : driftCharge S n Θ ρ ζ H ≤ 1/2 := by
  have he := scale_small hz hp (transfer_one _ _ _ _ _) hc
  have hh : 4*shearCost n S.R S.Q Θ ρ ≤ transferCost n S.R S.Q Θ ρ :=
    (le_max_left _ _).trans (le_max_right _ _)
  unfold driftCharge
  linarith only [he,mul_le_mul_of_nonneg_right hh (scale_nonneg S hz hp)]

theorem shelter_decay (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hρ : 0 < ρ) (hn : dominates n S.R S.Q Θ ν ρ) (hz : transverse v ζ)
    (hs : |t| ≤ S.R*S.Q) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ ρ*(S.a+S.R*ζ) ≤ H) (z : Rect S) :
    moving k θ v (marked (roof n S.R S.Q) (broad ρ t (S.R*H))) z ≤
      -(1/2)*activeMass n ρ t H z := by
  have hf := broad_profile S.span S.depth hρ hs hp hH
  have hb : jetPeak S.R S.Q Θ (roof n S.R S.Q) ≤ shearNorm n S.R S.Q Θ ρ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have he := (abs_le.mp (moving_error ha ht hρ hz hp hH (roof_smooth _ _ _) hb hf z)).2
  have h₁ := mul_le_mul_of_nonneg_right (charge_small hz.1 hp hc) (active_nonneg n ρ t H z)
  have h₂ := mul_le_mul_of_nonneg_right (roof_decay ha ht hv hn z)
    (show 0 ≤ broad ρ t (S.R*H) (z.1.val*z.2.val) from (kernel_pos _ _ _).le)
  unfold activeMass at *
  linarith only [h₁,h₂,he]

theorem pad_scale (hl : 0 < l) (hd : S.insidePad k l) (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
    2*gapRadius l ≤ sampleLabel S k x :=
  pad_product hl (hd x hx).1 (hd x hx).2.2.1

theorem shelter_bound (hs : F.shelteredFlow k θ Θ ν l ζ v) (hl : 0 < l)
    (hn : dominates n S.R S.Q Θ ν (gapRadius l)) (ht : |t| ≤ S.R*S.Q)
    (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ (gapRadius l)*(S.a+S.R*ζ) ≤ H) :
    shelterMass F n (gapRadius l) t H ≤ 2*moment n (S.R,S.Q)*envelope S k t (S.R*H) := by
  let u := marked (roof n S.R S.Q) (broad (gapRadius l) t (S.R*H))
  have hu : ContDiff ℝ 2 u := marked_smooth (roof_smooth _ _ _) (broad_smooth _ _ _)
  obtain ⟨hi,he⟩ := hs.steady u hu
  have ho := F.output_compare (continuous_const (y := 0)) hu.continuous fun x y hx hy =>
    mul_nonneg (roof_range n hx hy).1 (kernel_pos _ _ _).le
  rw [F.moving_const hs.steady,he] at ho
  have h₁ : bentInput S k (fun x y => u (x,y)) ≤
      moment n (S.R,S.Q)*envelope S k t (S.R*H) := by
    let g (x : ℝ) := kernel t (S.R*H) (sampleLabel S k x)
    have hg : Continuous g := (kernel_smooth _ _).continuous.comp (label_continuous S k)
    change _ ≤ moment n (S.R,S.Q) * S.incident g
    rw [← S.incident_scale]
    refine S.incident_compare (hu.continuous.comp (S.bent_continuous k))
      ((continuous_const (y := moment n (S.R,S.Q))).mul hg) ?_
    intro x hx
    obtain ⟨hx',hy'⟩ := hs.valid.2.2.2 x hx
    change roof n S.R S.Q (_,_) * broad (gapRadius l) t (S.R*H) (sampleLabel S k x) ≤ _
    rw [broad_on (gap_pos hl) (pad_scale hl hs.pad x hx)]
    exact mul_le_mul_of_nonneg_right (roof_range n hx' hy').2 (kernel_pos _ _ _).le
  have h₂ := integral_mono hi ((active_integrable F n (gapRadius l) t H).const_mul _)
    (shelter_decay hs.valid hs.ceiling hs.speed (gap_pos hl) hn hs.cross ht hp hH hc)
  rw [integral_const_mul] at h₂
  change _ ≤ -(1/2)*shelterMass F n (gapRadius l) t H at h₂
  linarith only [ho,h₁,h₂]

theorem shelter_payment (hs : F.shelteredFlow k θ Θ ν l ζ v) (hl : 0 < l)
    (hn : dominates n S.R S.Q Θ ν (gapRadius l)) (ht : |t| ≤ S.R*S.Q)
    (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ (gapRadius l)*(S.a+S.R*ζ) ≤ H) :
    driftCharge S n Θ (gapRadius l) ζ H*shelterMass F n (gapRadius l) t H ≤
      shearError S k ζ t H (transferCost n S.R S.Q Θ (gapRadius l)) := by
  have he := shelter_bound hs hl hn ht hp hH hc
  refine (mul_le_mul_of_nonneg_left he
    (charge_valid S n Θ (gap_pos hl) hs.cross.1 hp)).trans ?_
  have hb : shearCost n S.R S.Q Θ (gapRadius l)*(2*moment n (S.R,S.Q)) ≤
      transferCost n S.R S.Q Θ (gapRadius l) := (le_max_right _ _).trans (le_max_right _ _)
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (scale_nonneg S hs.cross.1 hp))
    (envelope_range S k t (S.R*H)).1
  unfold driftCharge
  exact le_trans (le_of_eq (by ring)) hh

end Island

end Fusion.Transport
