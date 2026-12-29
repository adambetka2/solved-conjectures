module

public import Fusion.Geometry.Clipping

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

namespace Plate

variable {C : Plate} {P : Pulse} {S : Section} {m A Z σ H h u e : ℝ} {τ : ℝ → ℝ}

theorem passes_iff (hR : C.δ < P.R) (hf : P.fits S) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    C.passes P.R S.L (P.allowance τ) m (A - u) Z ↔
      C.captures P.R m (A - u) Z ∧ P.loss S m A Z u ≤ τ |m| := by
  rw [capture_iff hR, Pulse.loss_iff hf hτ hs hu, passes]
  rw [show A - u + (S.L + Z) * m = S.demand m A Z - u by unfold Section.demand; ring]

theorem hidden_normal (hh : h ∈ Icc 0 H) (hw : S.wide σ H)
    (hm : |m| ≤ S.M) (he : |e| ≤ σ) : |-h * shear m - e| ≤ S.F := by
  have ht := Section.ordered_weak ((neg_nonpos.mpr S.nonneg).trans (abs_nonneg m)) hm le_rfl
  have heq : |shear m| = shear |m| := by
    rcases le_total 0 m with hp | hp
    · rw [abs_of_nonneg hp, abs_of_nonneg (shear_nonneg hp)]
    · rw [abs_of_nonpos hp]
      have ht' := shear_nonneg (neg_nonneg.mpr hp)
      rw [shear_neg] at ht' ⊢
      rw [abs_of_nonpos (neg_nonneg.mp ht')]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_neg, abs_of_nonneg hh.1, heq, add_comm]
  exact (add_le_add he (mul_le_mul hh.2 ht (shear_nonneg (abs_nonneg _))
    (hh.1.trans hh.2))).trans hw

theorem necessary (hR : C.δ < P.R) (hf : P.fits S) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    (hσ : 0 ≤ σ) (hh : h ∈ Icc 0 H) (hw : S.wide σ H)
    {x₀ : ℝ} {f : ℝ → ℝ} (hc : C.protects P S τ σ h x₀ f) : C.test P S τ σ h := by
  have hp (m A Z e : ℝ) (hs : S.state m A Z) (he : |e| ≤ σ) :
      C.passes P.R S.L (P.allowance τ) m (A - f (Section.reading x₀ h m A e)) Z :=
    (passes_iff hR hf hτ hs (hc.1 _)).mpr (hc.2 _ _ _ _ hs he)
  intro m hm Z hz
  constructor
  · intro e he
    let A := -h * shear m - e
    have ha : |A| ≤ S.F := hidden_normal hh hw hm he.le
    have hs : S.state m A Z := ⟨hm, ha, hz.le⟩
    have hs' : S.state (-m) (-A) Z := by simpa only [Section.state, abs_neg] using hs
    have h₁ := hp _ _ _ e hs he.le
    have h₂ := reflection (hp _ _ _ (-e) hs' (by rw [abs_neg, he]))
    have heq : Section.reading x₀ h (-m) (-A) (-e) = Section.reading x₀ h m A e := by
      unfold Section.reading normalField A
      rw [shear_neg, show axial (-m) = axial m by simp [axial]]
      ring
    rw [neg_neg, heq] at h₂
    have hmid := mix hR h₁ h₂ (α := 1/2) (β := 1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [show 1/2 * Z + 1/2 * Z = Z by ring,
      show 1/2 * (A - f (Section.reading x₀ h m A e)) +
        1/2 * -(-A - f (Section.reading x₀ h m A e)) = A by ring] at hmid
    exact hmid
  · intro A ha
    exact ⟨_, hc.1 _, hp m A Z 0 ⟨hm, ha.le, hz.le⟩ (by simpa using hσ)⟩

theorem centered (hR : C.δ < P.R) (hf : P.fits S) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    (hc : C.test P S τ σ h) : C.protects P S τ σ h 0 S.command := by
  refine ⟨S.command_le, ?_⟩
  intro m A Z e hs he
  obtain ⟨u, hu, hp⟩ := current_available hR hc hs
  exact (passes_iff hR hf hτ hs (S.command_le _)).mp (clip hR hu hp (desired hR hc hs he))

end Plate

theorem collector_design : CollectorTarget := by
  intro C P S τ σ H h hR hf hτ hσ hh hw
  have hn := @Plate.necessary C P S σ H h τ hR hf hτ hσ hh hw
  exact ⟨⟨by rintro ⟨_, _, hc⟩; exact hn hc, fun hc => ⟨_, _, Plate.centered hR hf hτ hc⟩⟩,
    ⟨Plate.centered hR hf hτ, hn⟩⟩

end Fusion.Geometry
