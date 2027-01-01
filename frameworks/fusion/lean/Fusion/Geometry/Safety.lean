module

public import Fusion.Geometry.Matched
public import Fusion.Geometry.Wall
public import Fusion.Geometry.Collector

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {m A Z u σ h x₀ : ℝ} {f : ℝ → ℝ}
    {c : Cell} {K : Coefficients c} {F : Flux c}

theorem robust_iff (hs : F.steady K) :
    (∀ d, B.route (load F.plus) (load F.minus) F.escape d → B.safe d) ↔
      B.allowed (load F.plus) (load F.minus) F.escape :=
  (robust_delivery B).2 _ _ _ (load_nonneg _) (load_nonneg _)
    F.escape_nonneg (Flux.balance hs)

theorem upper (hc : D.matchesCell S m A Z u c) (hf : D.solution m K F)
    (ht : D.P.loss S m A Z u ≤ D.inner B |m|)
    (hw : escapeCeiling c (layer D.ℓ m) + B.redistribution ≤ B.β) :
    B.allowed (load F.plus) (load F.minus) F.escape := by
  obtain ⟨_, he, hd⟩ := estimates hc hf
  have hb : load F.plus + load F.minus + F.escape = 1 := Flux.balance hf.2.2
  unfold Pulse.loss inner at ht
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  exact ⟨min_le_of_right_le (by linarith), min_le_of_right_le (by linarith),
    min_le_of_right_le (by linarith)⟩

theorem lower_wall (hc : D.matchesCell S m A Z u c) (hf : D.solution m K F)
    (ha : B.allowed (load F.plus) (load F.minus) F.escape) :
    escapeFloor c (layer D.ℓ m) + B.redistribution ≤ B.β := by
  have he := (min_le_iff.mp ha.2.2).resolve_left B.beta_lt_one.not_ge
  exact (add_le_add_left (estimates hc hf).1 _).trans he

theorem lower_heat (hc : D.matchesCell S m A Z u c) (hf : D.solution m K F)
    (hb : B.α < 1) (ha : B.allowed (load F.plus) (load F.minus) F.escape) :
    D.P.loss S m A Z u ≤ D.outer B |m| := by
  have hl := (min_le_iff.mp ha.1).resolve_left hb.not_ge
  have hr := (min_le_iff.mp ha.2.1).resolve_left hb.not_ge
  have he := (min_le_iff.mp ha.2.2).resolve_left B.beta_lt_one.not_ge
  have ht : load F.plus + load F.minus + F.escape = 1 := Flux.balance hf.2.2
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp (estimates hc hf).2.2
  unfold Pulse.loss outer
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lower_required (hw : D.works S B σ h x₀ f) : D.wallCheck S B escapeFloor σ h x₀ f := by
  intro m A Z e hs he c hc
  obtain ⟨K, F, hf⟩ := D.exists_solution m c
  apply lower_wall hc hf
  exact (robust_iff hf.2.2).mp fun d hd => (hw.2 m A Z e hs he).2 c K F d ⟨hc, hf, hd⟩

theorem necessary_heat (hbox : D.box S) (hb : B.α < 1)
    (hw : D.works S B σ h x₀ f) : D.C.protects D.P S (D.outer B) σ h x₀ f := by
  refine ⟨hw.1, ?_⟩
  intro m A Z e hs he
  have hsaf := hw.2 m A Z e hs he
  refine ⟨hsaf.1, ?_⟩
  obtain ⟨c, hc⟩ := matching_cell hbox hs (hw.1 (Section.reading x₀ h m A e))
  obtain ⟨K, F, hf⟩ := D.exists_solution m c
  exact lower_heat hc hf hb ((robust_iff hf.2.2).mp fun d hd => hsaf.2 c K F d ⟨hc, hf, hd⟩)

theorem safe_policy (ht : D.C.protects D.P S (D.inner B) σ h x₀ f)
    (hw : D.wallCheck S B escapeCeiling σ h x₀ f) : D.works S B σ h x₀ f := by
  refine ⟨ht.1, ?_⟩
  intro m A Z e hs he
  have h := ht.2 m A Z e hs he
  refine ⟨h.1, ?_⟩
  intro c K F d ho
  exact Limits.safe_of_allowed (upper ho.1 ho.2.1 h.2 (hw _ _ _ _ hs he _ ho.1)) ho.2.2

theorem adverse_of_failure (hbox : D.box S) (hf : S.admissible f) (hw : ¬ D.works S B σ h x₀ f) :
    D.adverse S B σ h x₀ f := by
  by_contra hn
  apply hw
  refine ⟨hf, ?_⟩
  intro m A Z e hs he
  constructor
  · by_contra hmiss
    obtain ⟨c, K, F, d, hm⟩ := exists_outcome B hbox hs (hf (Section.reading x₀ h m A e))
    exact hn ⟨m, A, Z, e, hs, he, c, K, F, d, hm, .inl hmiss⟩
  · intro c K F d hm
    by_contra h
    exact hn ⟨m, A, Z, e, hs, he, c, K, F, d, hm, .inr h⟩

end Hardware

theorem wall_obstruction : WallTarget := by
  intro D S B σ h x₀ f _ _
  refine ⟨Hardware.lower_required, ?_⟩
  intro hn
  by_contra hc
  apply hn
  intro m A Z e hs he c hm
  obtain ⟨K, F, hf⟩ := D.exists_solution m c
  apply Hardware.lower_wall hm hf
  apply (Hardware.robust_iff hf.2.2).mp
  intro d hd
  by_contra hu
  exact hc ⟨m, A, Z, e, hs, he, c, K, F, d, ⟨hm, hf, hd⟩, hu⟩

theorem safe_operation : OperationTarget := by
  intro D S B σ H h hb hσ hh hw
  constructor
  · intro hi ht hu
    exact Hardware.safe_policy (Plate.centered D.outward hb.1 hi ht) hu
  · intro hα ho
    have hn (x₀ : ℝ) (f : ℝ → ℝ) (hf : D.works S B σ h x₀ f) :=
      And.intro (Plate.necessary D.outward hb.1 ho hσ hh hw
        (Hardware.necessary_heat hb hα hf)) (Hardware.lower_required hf)
    refine ⟨hn, ?_⟩
    intro x₀ f hf hbad
    apply Hardware.adverse_of_failure hb hf
    intro hfull
    exact hbad.elim (fun h => h (hn x₀ f hfull).1) (fun h => h (hn x₀ f hfull).2)

end Fusion.Geometry
