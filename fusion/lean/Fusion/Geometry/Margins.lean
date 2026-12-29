module

public import Fusion.Geometry.Sharing
public import Fusion.Geometry.Leverage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Limits

variable {B : Limits} {d : Delivery} {τ e : ℝ}

theorem negative_margin (hl : d.left ≤ B.α * (1 - τ)) (hr : d.right ≤ B.α * (1 - τ))
    (hw : d.wall ≤ min (B.γ * (1 - τ)) (1 - B.capture - τ)) : B.severity d ≤ -τ := by
  obtain ⟨hw,hc⟩ := le_min_iff.mp hw
  exact max_le (max_le (by linarith [((div_le_iff₀' B.alpha_pos).mpr hl)])
    (by linarith [((div_le_iff₀' B.alpha_pos).mpr hr)]))
    (max_le (by linarith [((div_le_iff₀' B.gamma_pos).mpr hw)]) (by linarith [d.total]))

theorem weak_collector (he : d.left ≤ e ∨ d.right ≤ e)
    (ht : 0 < τ) (hm : B.α + B.β + (B.α + max B.γ 1) * τ + e ≤ 1) :
    τ ≤ B.severity d := by
  by_contra! h
  rw [severity, max_lt_iff, max_lt_iff, max_lt_iff] at h
  obtain ⟨⟨hl,hr⟩,hw,hc⟩ := h
  rw [sub_lt_iff_lt_add, div_lt_iff₀' B.alpha_pos] at hl hr
  rw [sub_lt_iff_lt_add, div_lt_iff₀' B.gamma_pos] at hw
  have hq : d.wall < B.β + max B.γ 1 * τ := by
    rw [β, ← min_add_add_right]
    exact lt_min (by linarith [mul_le_mul_of_nonneg_right (le_max_left B.γ 1) ht.le])
      (by linarith [d.total, mul_le_mul_of_nonneg_right (le_max_right B.γ 1) ht.le])
  rcases he with he | he <;> linarith [d.total]

theorem strong_collector (he : B.α * (1 + τ) ≤ d.left ∨ B.α * (1 + τ) ≤ d.right) :
    τ ≤ B.severity d := by
  rcases he with h | h
  · exact le_max_of_le_left (le_max_of_le_left (by linarith [(le_div_iff₀' B.alpha_pos).mpr h]))
  · exact le_max_of_le_left (le_max_of_le_right (by linarith [(le_div_iff₀' B.alpha_pos).mpr h]))

end Limits

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {J : Access} {p : Shot S}
    {r z x s τ e : ℝ} {c : Cell} {K : Coefficients c} {F : Flux c} {d : Delivery}

theorem delivered_distance (h : D.tracks S e)
    (ho : D.outcome S B p.m p.A p.Z p.u c K F d) :
    |d.left - D.extended p.m c 1| ≤ e + B.redistribution ∧
    |d.right - D.extended p.m c (-1)| ≤ e + B.redistribution ∧
    |d.wall - (1 - D.extended p.m c 0)| ≤ e + B.redistribution := by
  have he := h p c K F ho.1 ho.2.1
  have hl := he 1 (Or.inl rfl)
  have hr := he (-1) (Or.inr (Or.inl rfl))
  have hw := he 0 (Or.inr (Or.inr rfl))
  norm_num [Flux.observed, oriented] at hl hr hw
  have hb : load F.plus + load F.minus + F.escape = 1 := Flux.balance ho.2.1.2.2
  obtain ⟨hl',hr',hw'⟩ := ho.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (abs_sub_le _ _ _).trans ((add_le_add hl' hl).trans (add_comm _ _).le)
  · exact (abs_sub_le _ _ _).trans ((add_le_add hr' hr).trans (add_comm _ _).le)
  · rw [abs_le]
    constructor <;> linarith only [hb, abs_le.mp hw, abs_le.mp hw']

theorem rail_delivery (h : D.tracks S e) (hg : D.gapTest S B J r z x s τ e)
    (ho : D.outcome S B p.m p.A p.Z p.u c K F d)
    (hu : |S.demand p.m p.A p.Z - p.u| ≤ J.total + S.T * S.M) : B.severity d ≤ -τ := by
  obtain ⟨_,_,hz,hx,hs,hh,hd,hl,hw,_⟩ := hg
  obtain ⟨h₁,h₂,h₃⟩ := delivered_distance h ho
  obtain ⟨_,_,_,hp,hb,hv,hy,_⟩ := ho.1
  have hc : |c.d| ≤ J.total + S.T * S.M := by rwa [hy]
  rw [← hv, ← hb, ← hp] at hd
  have hθ : 0 ≤ 1 / (layer D.ℓ p.m) ^ 2 := by positivity
  have ha (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : D.extended p.m c σ ≤ (1 + z) / 2 :=
    single_sign hθ hσ hz hx hc hd.le
  apply Limits.negative_margin
  · linarith [(abs_le.mp h₁).2, ha 1 (Or.inl rfl)]
  · linarith [(abs_le.mp h₂).2, ha (-1) (Or.inr rfl)]
  · linarith [(abs_le.mp h₃).2, combined_sign ho.1 hh hx hs hz hc hd]

theorem one_delivery (h : D.tracks S e) (hg : D.gapTest S B J r z x s τ e)
    (ho : D.outcome S B p.m p.A p.Z p.u c K F d)
    (hu : J.total + S.obstruction r ≤ |S.demand p.m p.A p.Z - p.u|) : τ ≤ B.severity d := by
  obtain ⟨_,ht,_,hx,hs,hh,_,_,_,hf⟩ := hg
  obtain ⟨h₁,h₂,_⟩ := delivered_distance h ho
  obtain ⟨_,_,_,_,hb,hv,hy,_⟩ := ho.1
  rw [← hy] at hu
  rcases hf with ⟨hd,hm⟩ | ⟨hd,hm⟩
  · have hθ : 0 ≤ 1 / (layer D.ℓ p.m) ^ 2 := by positivity
    have hc : D.extended p.m c 1 ≤ 0 ∨ D.extended p.m c (-1) ≤ 0 :=
      opposite_zero hθ (by linarith)
    apply Limits.weak_collector (e := e + B.redistribution) _ ht (by linarith)
    rcases hc with h₀ | h₀
    · exact Or.inl (by linarith [abs_le.mp h₁])
    · exact Or.inr (by linarith [abs_le.mp h₂])
  · apply Limits.strong_collector
    rcases hot_sign ho.1 hh hx hs (by linarith) with h₀ | h₀
    · exact Or.inl (by linarith [abs_le.mp h₁])
    · exact Or.inr (by linarith [abs_le.mp h₂])

end Hardware

end Fusion.Geometry
