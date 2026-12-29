module

public import Fusion.Geometry.Power
public import Fusion.Geometry.Corners

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

namespace Pulse

variable {P : Pulse} {S : Section} {m A Z u t d : ℝ} {τ : ℝ → ℝ}

theorem positive (P : Pulse) (t : ℝ) : 0 < layer P.a₀ t :=
  mul_pos P.layer_pos (Real.sqrt_pos.mpr (by positivity))

theorem even_layer (a m : ℝ) : layer a |m| = layer a m := by simp [layer, sq_abs]

theorem signed_abs (P : Pulse) (m d : ℝ) : P.signed |m| d = P.signed m d := by
  simp only [signed, even_layer]

theorem fits_residual (hf : P.fits S) (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    |S.demand m A Z - u| ≤ P.cap :=
  (abs_sub _ _).trans ((add_le_add
    ((Section.demand_le hs.2.1 hs.2.2).trans (S.extreme_mono hs.1)) hu).trans hf)

theorem tolerance (hd : |d| ≤ P.cap) (ht : 0 ≤ τ t) :
    |P.signed t d| ≤ τ t ↔ |d| ≤ P.allowance τ t := by
  have hc := (abs_nonneg d).trans hd
  unfold signed allowance
  split
  next hw =>
    rw [hw, Transport.thick_zero_width]
    exact Transport.imbalance_le_iff (P.positive t) P.span P.width hc ht hd
  next hw =>
    exact Transport.thick_le_iff (P.positive t) P.span P.width
      (lt_of_le_of_ne P.thickness (Ne.symm hw)) hc ht hd

theorem loss_iff (hf : P.fits S) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    P.loss S m A Z u ≤ τ |m| ↔ |S.demand m A Z - u| ≤ P.allowance τ |m| := by
  unfold loss
  rw [← signed_abs P m]
  exact tolerance (fits_residual hf hs hu) (hτ _ ⟨abs_nonneg m, hs.1⟩)

theorem sensors_iff (hf : P.fits S) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    {i j : ℕ} (X : Bank i) (Y : Bank j) :
    P.sensorSafe S X Y τ ↔ ∃ policy, S.controls X Y (P.allowance τ) policy := by
  constructor
  · rintro ⟨f, hf', h⟩
    exact ⟨f, hf', fun v m A Z hs => (loss_iff hf hτ hs.1 (hf' v)).mp (h v m A Z hs)⟩
  · rintro ⟨f, hf', h⟩
    exact ⟨f, hf', fun v m A Z hs => (loss_iff hf hτ hs.1 (hf' v)).mpr (h v m A Z hs)⟩

end Pulse

theorem power_design : InverseTarget := by
  intro P S hf τ hτ
  refine ⟨?_, fun i j X Y => (Pulse.sensors_iff hf hτ X Y).trans
    (array_design i j S X Y _).1, ?_⟩
  · intro σ H hσ hH hw
    rw [← Section.single_iff hσ hH hw]
    constructor
    · rintro ⟨x, h, f, hh, hf', hhf⟩
      exact ⟨x, h, f, hh, hf', fun m A Z e hs he =>
        (Pulse.loss_iff hf hτ hs (hf' _)).mp (hhf m A Z e hs he)⟩
    · rintro ⟨x, h, f, hh, hf', hhf⟩
      exact ⟨x, h, f, hh, hf', fun m A Z e hs he =>
        (Pulse.loss_iff hf hτ hs (hf' _)).mpr (hhf m A Z e hs he)⟩
  · intro B hc
    rw [← (rectangle_design S B hc _).1]
    simp only [Pulse.mountable, Access.covers, Pulse.sensors_iff hf hτ]

end Fusion.Geometry
