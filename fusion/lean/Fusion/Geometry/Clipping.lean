module

public import Fusion.Geometry.Contact
public import Fusion.Geometry.Information

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Plate

open Set

variable {C : Plate} {P : Pulse} {S : Section} {R L m A A' N Z Z' N' α β u d σ h : ℝ}
  {W τ : ℝ → ℝ}

theorem mix (hR : C.δ < R) (hp : C.passes R L W m N Z) (hp' : C.passes R L W m N' Z')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) :
    C.passes R L W m (α * N + β * N') (α * Z + β * Z') := by
  refine ⟨(room_iff hR).mpr (mix_room hR ((room_iff hR).mp hp.1) ((room_iff hR).mp hp'.1)
    hα hβ h), ?_⟩
  have he : α * N + β * N' + (L + (α * Z + β * Z')) * m =
      α * (N + (L + Z) * m) + β * (N' + (L + Z') * m) := by
    linear_combination -(L * m) * h
  rw [he, abs_le]
  exact convex_Icc (𝕜 := ℝ) (-(W |m|)) (W |m|) (abs_le.mp hp.2) (abs_le.mp hp'.2) hα hβ h

theorem reflection (hp : C.passes R L W m N Z) : C.passes R L W (-m) (-N) Z := by
  constructor
  · intro s hs
    have hh := hp.1 (-s) (by rwa [abs_neg])
    have hk : C.plane (-m) (-N) Z s = C.plane m N Z (-s) := by
      unfold plane shift
      ring
    rw [abs_neg, hk]
    refine ⟨hh.1, ?_⟩
    intro t ht
    rw [show C.edge (-m) (-N) Z s t = C.edge m N Z (-s) t by unfold edge; ring,
      show s * -m * t = -s * m * t by ring]
    exact hh.2 t ht
  · rw [abs_neg, show -N + (L + Z) * -m = -(N + (L + Z) * m) by ring, abs_neg]
    exact hp.2

theorem interpolate (hR : C.δ < R) (hp : C.passes R L W m N Z) (hp' : C.passes R L W m N' Z)
    (hu : N ≤ u) (hu' : u ≤ N') : C.passes R L W m u Z := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := (Convex.mem_Icc (hu.trans hu')).mp ⟨hu, hu'⟩
  have hp'' := mix hR hp hp' ha hb hab
  rwa [he, show a * Z + b * Z = Z by rw [← add_mul, hab, one_mul]] at hp''

theorem clip (hR : C.δ < R) (hu : |u| ≤ S.I) (hp : C.passes R S.L W m (A - u) Z)
    (hd : C.passes R S.L W m (A - d) Z) :
    C.passes R S.L W m (A - S.command d) Z := by
  unfold Section.command
  rw [coe_projIcc]
  have hi := neg_le_self S.reach
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  rcases le_total d (-S.I) with hx | hx
  · rw [min_eq_right (hx.trans hi), max_eq_left hx]
    exact interpolate hR hp hd (by linarith) (by linarith)
  rcases le_total S.I d with hy | hy
  · rw [min_eq_left hy, max_eq_right hi]
    exact interpolate hR hd hp (by linarith) (by linarith)
  rw [min_eq_right hy, max_eq_right hx]
  exact hd

theorem reach (hR : C.δ < R)
    (hp : ∃ u, |u| ≤ S.I ∧ C.passes R S.L W m (A - u) Z)
    (hp' : ∃ u, |u| ≤ S.I ∧ C.passes R S.L W m (A' - u) Z')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) :
    ∃ u, |u| ≤ S.I ∧ C.passes R S.L W m (α * A + β * A' - u) (α * Z + β * Z') := by
  obtain ⟨u, hu, hc⟩ := hp
  obtain ⟨v, hv, hc'⟩ := hp'
  refine ⟨α * u + β * v, abs_le.mpr (convex_Icc (𝕜 := ℝ) (-S.I) S.I
    (abs_le.mp hu) (abs_le.mp hv) hα hβ h), ?_⟩
  rw [show α * A + β * A' - (α * u + β * v) = α * (A - u) + β * (A' - v) by ring]
  exact mix hR hc hc' hα hβ h

theorem current_available (hR : C.δ < P.R) (ht : C.test P S τ σ h) (hs : S.state m A Z) :
    ∃ u, |u| ≤ S.I ∧ C.passes P.R S.L (P.allowance τ) m (A - u) Z := by
  have h₁ (z : ℝ) (hz : |z| = S.T) :
      ∃ u, |u| ≤ S.I ∧ C.passes P.R S.L (P.allowance τ) m (A - u) z := by
    obtain ⟨a, b, ha, hb, hab, he⟩ := (Convex.mem_Icc (neg_le_self S.normal)).mp (abs_le.mp hs.2.1)
    have hF := abs_of_nonneg S.normal
    have half := (ht m hs.1 z hz).2
    have hc := reach hR (half (-S.F) (by rwa [abs_neg])) (half S.F hF) ha hb hab
    rwa [he, ← add_mul, hab, one_mul] at hc
  obtain ⟨a, b, ha, hb, hab, he⟩ := (Convex.mem_Icc (neg_le_self S.tangent)).mp (abs_le.mp hs.2.2)
  have hT := abs_of_nonneg S.tangent
  have hc := reach hR (h₁ (-S.T) (by rwa [abs_neg])) (h₁ S.T hT) ha hb hab
  rwa [he, ← add_mul, hab, one_mul] at hc

theorem desired (hR : C.δ < P.R) (ht : C.test P S τ σ h) (hs : S.state m A Z)
    {e : ℝ} (hn : |e| ≤ σ) :
    C.passes P.R S.L (P.allowance τ) m (A - Section.reading 0 h m A e) Z := by
  have hσ := (abs_nonneg _).trans hn
  have h₁ (z : ℝ) (hz : |z| = S.T) :
      C.passes P.R S.L (P.allowance τ) m (-h * shear m - e) z := by
    have he := (ht m hs.1 z hz).1
    have hf := abs_of_nonneg hσ
    exact interpolate hR (he σ hf) (he (-σ) (by rwa [abs_neg]))
      (by linarith [(abs_le.mp hn).2]) (by linarith [(abs_le.mp hn).1])
  obtain ⟨a, b, ha, hb, hab, he⟩ := (Convex.mem_Icc (neg_le_self S.tangent)).mp (abs_le.mp hs.2.2)
  have hT := abs_of_nonneg S.tangent
  have hc := mix hR (h₁ (-S.T) (by rwa [abs_neg])) (h₁ S.T hT) ha hb hab
  rw [he, ← add_mul, hab, one_mul] at hc
  rw [show A - Section.reading 0 h m A e = -h * shear m - e by
    unfold Section.reading normalField
    ring]
  exact hc

end Fusion.Geometry.Plate
