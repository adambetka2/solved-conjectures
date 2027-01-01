module

public import Fusion.Geometry.Pressure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Limits

variable {l r q x y w e : ℝ}

theorem robust_step (B : Limits) (he : 0 ≤ e)
    (hl : l ≤ x + e) (hr : r ≤ y + e) (hq : q ≤ w + e) :
    B.robust l r q ≤ B.robust x y w + B.margin e := by
  have ht : e ≤ B.margin e := le_max_of_le_right (le_max_right _ _)
  have ht' := he.trans ht
  have ha : e ≤ B.α * B.margin e := (div_le_iff₀' B.alpha_pos).mp (le_max_left _ _)
  have hg : e ≤ B.γ * B.margin e :=
    (div_le_iff₀' B.gamma_pos).mp (le_max_of_le_right (le_max_left _ _))
  unfold robust
  rw [← max_add_add_right, ← max_add_add_right]
  exact max_le_max (max_le_max (B.hot_step ht' (hl.trans (add_le_add_right ha _)))
    (B.hot_step ht' (hr.trans (add_le_add_right ha _))))
    (B.leak_step ht' (hq.trans (add_le_add_right hg _)) (hq.trans (add_le_add_right ht _)))

theorem robust_error (B : Limits) (hl : |l - x| ≤ e) (hr : |r - y| ≤ e) (hq : |q - w| ≤ e) :
    |B.robust l r q - B.robust x y w| ≤ B.margin e := by
  have he := (abs_nonneg _).trans hl
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  obtain ⟨hq₁, hq₂⟩ := abs_le.mp hq
  rw [abs_le]
  constructor
  · linarith only [B.robust_step (l := x) (r := y) (q := w) (x := l) (y := r) (w := q)
      he (by linarith) (by linarith) (by linarith)]
  · linarith only [B.robust_step (l := l) (r := r) (q := q) (x := x) (y := y) (w := w)
      he (by linarith) (by linarith) (by linarith)]

theorem forecast_error (B : Limits) {c : Cell} {F : Flux c} {K : Coefficients c}
    (hs : F.steady K) {f : ℝ → ℝ} (h : ∀ σ, branch σ → |F.observed σ - f σ| ≤ e) :
    |B.robust (load F.plus) (load F.minus) F.escape - B.robust (f 1) (f (-1)) (1 - f 0)| ≤
      B.margin e := by
  have hl := h 1 (Or.inl rfl)
  have hr := h (-1) (Or.inr (Or.inl rfl))
  have hq := h 0 (Or.inr (Or.inr rfl))
  norm_num [Flux.observed, oriented] at hl hr hq
  apply B.robust_error hl hr
  rw [abs_sub_comm, show 1 - f 0 - F.escape = load F.plus + load F.minus - f 0 by
    have he : load F.plus + load F.minus + F.escape = 1 := Flux.balance hs
    linarith only [he]]
  exact hq

end Limits

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {X : Options S} {e : ℝ}

def forecastBounds (D : Hardware) (f : ℝ → Cell → ℝ) (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, D.contact p ∧
    ∀ c, D.matchesCell S p.m p.A p.Z p.u c → f p.m c ≤ z}

theorem forecast_transfer {f : ℝ → Cell → ℝ} (hb : D.box S) (ha : D.available X)
    (hf : ∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c →
      D.solution p.m (c := c) K F → |B.robust (load F.plus) (load F.minus) F.escape - f p.m c| ≤ e) :
    (D.forecastBounds f X).Nonempty ∧ BddBelow (D.forecastBounds f X) ∧
    (D.bounds B X).Nonempty ∧ BddBelow (D.bounds B X) ∧
    |D.value B X - sInf (D.forecastBounds f X)| ≤ e := by
  have h₁ (z : ℝ) (hz : z ∈ D.forecastBounds f X) : z + e ∈ D.bounds B X := by
    obtain ⟨E, hE, h⟩ := hz
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c K F d ho
    exact (Limits.severity_bound ho.2.2).trans (by
      linarith only [(abs_le.mp (hf p c K F ho.1 ho.2.1)).2, (h p hp).2 c ho.1])
  have h₂ (z : ℝ) (hz : z ∈ D.bounds B X) : z + e ∈ D.forecastBounds f X := by
    obtain ⟨E, hE, h⟩ := hz
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c hc
    obtain ⟨K, F, hs⟩ := D.exists_solution p.m c
    obtain ⟨d, hd, he⟩ := B.severity_attained (load_nonneg F.plus) (load_nonneg F.minus)
      F.escape_nonneg (Flux.balance hs.2.2)
    linarith only [(abs_le.mp (hf p c K F hc hs)).1, he, (h p hp).2 c K F d ⟨hc, hs, hd⟩]
  have hn := nonempty_bounds B hb ha
  have hl := bounded_bounds B hb ha
  have hn' : (D.forecastBounds f X).Nonempty := by
    obtain ⟨z, hz⟩ := hn
    exact ⟨_, h₂ z hz⟩
  have hl' : BddBelow (D.forecastBounds f X) :=
    ⟨D.value B X - e, fun z hz => sub_le_iff_le_add.mpr (csInf_le hl (h₁ z hz))⟩
  refine ⟨hn', hl', hn, hl, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h : sInf (D.forecastBounds f X) - e ≤ D.value B X :=
      le_csInf hn fun z hz => sub_le_iff_le_add.mpr (csInf_le hl' (h₂ z hz))
    linarith only [h]
  · have h : D.value B X - e ≤ sInf (D.forecastBounds f X) :=
      le_csInf hn' fun z hz => sub_le_iff_le_add.mpr (csInf_le hl (h₁ z hz))
    linarith only [h]

theorem fixed_transfer (B : Limits) (hb : D.box S)
    (hf : ∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c →
      D.solution p.m (c := c) K F → ∀ σ, branch σ → |F.observed σ - D.pressure p.m c σ| ≤ e) :
    D.approximates S B e := by
  have he (p : Shot S) (c : Cell) (K : Coefficients c) (F : Flux c)
      (hc : D.matchesCell S p.m p.A p.Z p.u c) (hs : D.solution p.m K F) :
      |B.robust (load F.plus) (load F.minus) F.escape - D.referenceLoss B p.m c| ≤ B.margin e :=
    B.forecast_error hs.2.2 (hf p c K F hc hs)
  exact ⟨fun p c K F hc hs => ⟨hf p c K F hc hs, he p c K F hc hs⟩,
    fun _ ha => forecast_transfer (f := D.referenceLoss B) hb ha he⟩

end Hardware

theorem fixed_cost : FixedCostTarget := by
  refine ⟨fun _ _ _ _ hρ hh hk hw hm => Source.corner_bound hρ hh hk hw hm, ?_⟩
  intro D S B hb
  refine ⟨fun a ha => ⟨hb, fun _ => Iff.rfl, Hardware.reference_invariant B hb a ha, ?_⟩, ?_⟩
  · exact fun _ _ _ hc hc' => Hardware.pressure_invariant a ha hc hc'
  · intro ρ h k hu
    exact Hardware.fixed_transfer B hb (fun _ _ _ _ hc hf => Hardware.pressure_estimate hc hf hu)

end Fusion.Geometry
