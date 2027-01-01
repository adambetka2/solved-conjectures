module

public import Fusion.Geometry.Growth
public import Fusion.Geometry.Information

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

namespace Growth

variable {G : Growth} {P : Pulse} {S : Section} {B : Access} {τ : ℝ → ℝ} {ρ : ℝ}

theorem feasible_iff (G : Growth) (hc : B.total ≤ S.F) (hτ : ∀ t ∈ Icc 0 S.M, 0 ≤ τ t)
    (hr : 0 ≤ ρ) : ρ ∈ G.feasible P S B τ ↔
      ρ ≤ G.horizon ∧ ∀ r v, G.limits P S B τ r v → v * ρ ≤ r := by
  have hb : B.total ≤ (G.expand S ρ hr).F :=
    hc.trans (le_add_of_nonneg_right (mul_nonneg G.normal hr))
  constructor
  · rintro ⟨_, hh, hf, hm⟩
    have ht := ((power_design P _ hf τ hτ).2.2 B hb).mp hm
    refine ⟨hh, ?_⟩
    rintro r v (⟨rfl, rfl⟩ | ⟨t, hs, rfl, rfl⟩ | ⟨m, k, hk, hkm, hm, hn, rfl, rfl⟩)
    · simp only [Pulse.fits, expand, Section.extreme] at hf ⊢
      linarith
    · have h := ht.1 t hs
      simp only [expand, Section.extreme] at h ⊢
      linarith
    · have h := ht.2 m k hk hkm hm hn
      simp only [expand] at h
      linarith
  · rintro ⟨hh, hl⟩
    have hf : P.fits (G.expand S ρ hr) := by
      have h := hl _ _ (.inl ⟨rfl, rfl⟩)
      simp only [Pulse.fits, expand, Section.extreme] at h ⊢
      linarith
    refine ⟨hr, hh, hf, ((power_design P _ hf τ hτ).2.2 B hb).mpr ⟨?_, ?_⟩⟩
    · intro t hs
      have h := hl _ _ (.inr (.inl ⟨t, hs, rfl, rfl⟩))
      simp only [expand, Section.extreme] at h ⊢
      linarith
    · intro m k hk hkm hm hn
      have h := hl _ _ (.inr (.inr ⟨m, k, hk, hkm, hm, hn, rfl, rfl⟩))
      simp only [expand]
      linarith

theorem cuts_iff (h₀ : ∀ r v, G.limits P S B τ r v → v * 0 ≤ r) (hr : 0 ≤ ρ) :
    (ρ ≤ G.horizon ∧ ∀ r v, G.limits P S B τ r v → v * ρ ≤ r) ↔
      ρ ∈ lowerBounds (G.cuts P S B τ) := by
  constructor
  · rintro ⟨hh, hl⟩ z (rfl | ⟨r, v, hv, hp, rfl⟩)
    · exact hh
    · exact (le_div_iff₀' hp).mpr (hl _ _ hv)
  · intro hl
    refine ⟨hl (mem_insert _ _), ?_⟩
    intro r v hv
    rcases le_or_gt v 0 with hn | hp
    · exact (mul_le_mul_of_nonpos_left hr hn).trans (h₀ r v hv)
    · exact (le_div_iff₀' hp).mp (hl (.inr ⟨r, v, hv, hp, rfl⟩))

end Growth

theorem uncertainty_radius : GrowthTarget := by
  intro G P S B τ hc hτ hf hm
  have hz : (0 : ℝ) ∈ G.feasible P S B τ := by
    refine ⟨le_rfl, G.bounded, ?_⟩
    simpa [Growth.expand] using And.intro hf hm
  have ht := (G.feasible_iff hc hτ le_rfl).mp hz
  have hb := (Growth.cuts_iff ht.2 le_rfl).mp ht
  have hn : (G.cuts P S B τ).Nonempty := ⟨_, mem_insert _ _⟩
  have hc' : BddBelow (G.cuts P S B τ) := ⟨0, hb⟩
  have he : G.feasible P S B τ = Icc 0 (G.endpoint P S B τ) := by
    ext ρ
    constructor
    · intro hh
      have hr : 0 ≤ ρ := hh.choose
      exact ⟨hr, le_csInf hn (fun _ hx =>
        (Growth.cuts_iff ht.2 hr).mp ((G.feasible_iff hc hτ hr).mp hh) hx)⟩
    · rintro ⟨hr, h⟩
      exact (G.feasible_iff hc hτ hr).mpr ((Growth.cuts_iff ht.2 hr).mpr
        (fun _ hx => h.trans (csInf_le hc' hx)))
  refine ⟨he, ?_⟩
  rw [he]
  exact ⟨⟨le_csInf hn (fun _ hx => hb hx), le_rfl⟩, fun _ hx => hx.2⟩

end Fusion.Geometry
