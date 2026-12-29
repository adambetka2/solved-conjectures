module

public import Fusion.Transport.ShearKernel
public import Fusion.Transport.OutletTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Island

variable {S : Cell} {F : Flux S} {n : ℕ} {u : Test} {v : Flow S} {k θ Θ ρ ν l ζ t H : ℝ}

theorem signal_decay (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hρ : 0 < ρ) (hv : Island.transverse v ζ) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hu : ContDiff ℝ 2 u) (hb : jetPeak S.R S.Q Θ u ≤ shearNorm n S.R S.Q Θ ρ)
    (hg : ∀ z : Rect S, ρ ≤ z.1.val*z.2.val → 0 ≤ slip k θ v u z)
    (t : ℝ) (z : Rect S) :
    -(driftCharge S n Θ ρ ζ H) * activeMass n ρ t H z ≤
      moving k θ v (marked u (signal S.R ρ t H)) z := by
  have hf := trim_profile S.span S.depth hρ hp hH
    (spot_smooth _ _ _ _) (scaled_spot S.span hp t)
  have he := (abs_le.mp (slip_error ha ht hρ hv hp hH hu hb hf z)).1
  have hd : 0 ≤ slip k θ v u z*signal S.R ρ t H (z.1.val*z.2.val) := by
    rcases lt_or_ge (z.1.val*z.2.val) ρ with hl|hl
    · rw [signal,(trim_off hρ hl _).eq_of_nhds,mul_zero]
    exact mul_nonneg (hg z hl) (signal_range _ _ _ _ _).1
  unfold signal at *
  linarith only [he,hd]

theorem signal_floor (hs : F.shelteredFlow k θ Θ ν l ζ v) (hl : 0 < l)
    (hn : dominates n S.R S.Q Θ ν (gapRadius l)) (ht : |t| ≤ S.R*S.Q)
    (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hc : transferCost n S.R S.Q Θ (gapRadius l)*(S.a+S.R*ζ) ≤ H)
    (hu : ContDiff ℝ 2 u)
    (hb : jetPeak S.R S.Q Θ u ≤ shearNorm n S.R S.Q Θ (gapRadius l))
    (hg : ∀ z : Rect S, gapRadius l ≤ z.1.val*z.2.val → 0 ≤ slip k θ v u z)
    (hf : ∀ x y, l ≤ x → x+l ≤ S.R → l ≤ y → y+l ≤ S.Q →
      2*fractionFloor n S.R S.Q l ≤ u (x,y)) :
    2*fractionFloor n S.R S.Q l*S.spotMean k t H-
      shearError S k ζ t H (transferCost n S.R S.Q Θ (gapRadius l)) ≤
      F.output (marked u (signal S.R (gapRadius l) t H)) := by
  let w := marked u (signal S.R (gapRadius l) t H)
  have hw : ContDiff ℝ 2 w := marked_smooth hu (signal_smooth _ _ _ _)
  obtain ⟨hi,he⟩ := hs.steady w hw
  have h₁ : 2*fractionFloor n S.R S.Q l*S.spotMean k t H ≤
      bentInput S k (fun x y => w (x,y)) := by
    let j (x : ℝ) := spot S.R 1 t H (sampleLabel S k x)
    have hj : Continuous j := (spot_smooth _ _ _ _).continuous.comp (label_continuous S k)
    change 2*fractionFloor n S.R S.Q l*S.incident j ≤ _
    rw [← S.incident_scale]
    refine S.incident_compare ((continuous_const (y := 2*fractionFloor n S.R S.Q l)).mul hj)
      (hw.continuous.comp (S.bent_continuous k)) ?_
    intro x hx
    obtain ⟨h₀,h₂,h₃,h₄⟩ := hs.pad x hx
    change _ ≤ u (_,_) * trim (gapRadius l) (spot S.R 1 t H) (sampleLabel S k x)
    rw [trim_on (gap_pos hl) (pad_scale hl hs.pad x hx)]
    exact mul_le_mul_of_nonneg_right (hf _ _ h₀ h₂ h₃ h₄) (spot_range _ _ _ _ _).1
  have h₂ := integral_mono ((active_integrable F n (gapRadius l) t H).const_mul _) hi
    (signal_decay hs.valid hs.ceiling (gap_pos hl) hs.cross hp hH hu hb hg t)
  rw [integral_const_mul,neg_mul] at h₂
  change -(driftCharge S n Θ (gapRadius l) ζ H*shelterMass F n (gapRadius l) t H) ≤ _ at h₂
  change _ ≤ F.output w
  rw [he]
  linarith only [h₁,h₂,shelter_payment hs hl hn ht hp hH hc]

end Island

theorem shear_transfer : ShearTransferTarget := by
  intro R Q Θ ν l _ _ ht _ hl
  obtain ⟨n,hn⟩ := dominates_exists R Q ν (gapRadius l) ht
  refine ⟨fractionFloor n R Q l,transferCost n R Q Θ (gapRadius l),fraction_range n R Q hl,
    zero_lt_one.trans_le (transfer_one _ _ _ _ _),?_⟩
  intro S F k θ ζ v hR hQ hs t H ht hp hH hc
  subst R Q
  have he := weight_growth hs.valid hs.ceiling hs.speed (gap_pos hl) hn
  refine ⟨shear_relative hs hl hn ht hp hH hc,?_,?_⟩
  · refine (signal_floor hs hl hn ht hp hH hc (right_regular _ _ _ _)
      ((le_max_left _ _).trans (le_max_right _ _)) (fun z hz => (he z hz).1)
      (fun x y hx hx' hy hy' => (outlet_floor n hl hx hx' hy hy').1)).trans ?_
    exact signal_right F n (gap_pos hl) t hp
  · refine (signal_floor hs hl hn ht hp hH hc (wall_regular _ _ _)
      ((le_max_right _ _).trans (le_max_right _ _)) (fun z hz => (he z hz).2)
      (fun x y hx hx' hy hy' => (outlet_floor n hl hx hx' hy hy').2)).trans ?_
    exact signal_wall F n (gapRadius l) t H

end Fusion.Transport
