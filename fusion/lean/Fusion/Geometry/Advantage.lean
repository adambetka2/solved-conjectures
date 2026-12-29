module

public import Fusion.Geometry.Margins
public import Fusion.Geometry.CommonLimit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable {S : Section} {J : Access} {E : Set (Shot S)} {r : ℝ}

def central (J : Access) (m A Z : ℝ) : (Fin 2 → ℝ) × (Fin 0 → ℝ) :=
  (fun i => A + J.endpoints.trace .normal m i, fun j => Z + silent.trace .tangent m j)

theorem central_compatible (J : Access) {m A Z : ℝ} (hs : S.state m A Z) :
    S.compatible J.endpoints silent (central J m A Z) m A Z :=
  ⟨hs, J.endpoints.noiseless .normal _ _, silent.noiseless .tangent _ _⟩

theorem simulate_rail (hs : S.ready J r) (he : E ∈ S.endpointCases J) :
    ∃ V ∈ S.informedCases, V ⊆ E := by
  obtain ⟨f, hf, rfl⟩ := he
  refine ⟨_, ⟨fun m A Z => f (central J m A Z),
    fun _ _ _ => (hf _).trans (reduced_range hs).2, rfl⟩, ?_⟩
  intro p hp
  exact ⟨_, central_compatible J p.state, hp⟩

end Section

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {J : Access} {p : Shot S}
    {r z x s τ e : ℝ}

theorem force_pair (hb : D.box S) (hs : S.ready J r) (h : D.tracks S e)
    (hg : D.gapTest S B J r z x s τ e) : D.quantitativePair S B J τ := by
  intro x₀ h₀ hh
  obtain ⟨m,A,Z,E,ha,hb',he,hv,hd⟩ := Section.two_hidden hs x₀ h₀ hh
  refine ⟨m,A,Z,E,ha,hb',he,hv,?_⟩
  intro u hu
  have hf (m A Z : ℝ) (ha : S.state m A Z)
      (hd : J.total + S.obstruction r ≤ |S.demand m A Z - u|) : D.forced S B τ m A Z u :=
    ⟨exists_outcome B hb ha hu, fun _ _ _ _ ho => one_delivery (p := ⟨m,A,Z,u,ha,hu⟩) h hg ho hd⟩
  exact (hd u).imp (hf m A Z ha) (hf (-m) (-A) Z hb')

theorem endpoint_margin (hc : D.clear S) (hs : S.ready J r) (h : D.tracks S e)
    (hg : D.gapTest S B J r z x s τ e) : D.quantitativeRail S B J τ := by
  have hr := Section.reduced_range hs
  have he (v m A Z) (hv : S.compatible J.endpoints silent v m A Z) (c K F d)
      (ho : D.outcome S B m A Z (S.railCommand J v) c K F d) : B.severity d ≤ -τ :=
    rail_delivery (p := ⟨m,A,Z,S.railCommand J v,hv.1,(Section.rail_bounded hs v).trans hr.2⟩)
      h hg ho (Section.rail_residual hs hv)
  refine ⟨⟨hr, Section.rail_bounded hs, ?_, S.rail_reach J⟩, he⟩
  intro v m A Z hv
  have h₀ := neg_neg_of_pos hg.2.1
  refine ⟨Section.rail_residual hs hv, ⟨hc ⟨m,A,Z,_,hv.1,(Section.rail_bounded hs v).trans hr.2⟩,
    ?_⟩, ?_⟩
  · intro c K F d ho
    exact (B.severity_safe d).mpr ((he v m A Z hv c K F d ho).trans h₀.le)
  · exact fun _ _ _ _ ho => (he _ _ _ _ hv _ _ _ _ ho).trans_lt h₀

theorem endpoint_bound (hc : D.clear S) (hs : S.ready J r) (hr : D.quantitativeRail S B J τ) :
    D.available (S.endpointCases J) ∧ -τ ∈ D.bounds B (S.endpointCases J) := by
  let E : Set (Shot S) :=
    {p | ∃ v, S.compatible J.endpoints silent v p.m p.A p.Z ∧ p.u = S.railCommand J v}
  have he : E ∈ S.endpointCases J := ⟨_, Section.rail_bounded hs, rfl⟩
  constructor
  · refine ⟨?_, E, he, fun p _ => hc p⟩
    intro V hv
    obtain ⟨Y, hy, hv⟩ := Section.simulate_rail hs hv
    exact (Section.informed_exists hy).mono hv
  refine ⟨E, he, ?_⟩
  rintro p ⟨v,hv,hu⟩
  refine ⟨hc p, ?_⟩
  rw [hu]
  exact hr.2 v _ _ _ hv

theorem single_floor (hb : D.box S) (hc : D.clear S) (hp : D.quantitativePair S B J τ)
    {h : ℝ} (hh : h ∈ Icc 0 J.H) : τ ≤ D.value B (S.measuredCases J.total h) := by
  have ha := observed_available (σ := J.total) (add_nonneg J.shared J.localNoise) h (fixed_available hc)
  apply le_csInf (nonempty_bounds B hb ha)
  rintro z ⟨E, ⟨x, f, hf, rfl⟩, hz⟩
  obtain ⟨m,A,Z,e,h₁,h₂,he,hv,hu⟩ := hp x h hh
  let u := f (Section.reading x h m A e)
  have hi : |u| ≤ S.I := hf _
  have hx (m A Z e : ℝ) (ha : S.state m A Z) (he : |e| ≤ J.total)
      (hv : u = f (Section.reading x h m A e)) (h : D.forced S B τ m A Z u) : τ ≤ z := by
    obtain ⟨c,K,F,d,ho⟩ := h.1
    exact (h.2 c K F d ho).trans
      ((hz ⟨m,A,Z,u,ha,hi⟩ ⟨e,he,hv⟩).2 c K F d ho)
  rcases hu u hi with hl | hr
  · exact hx _ _ _ e h₁ he rfl hl
  · exact hx _ _ _ (-e) h₂ (by rwa [abs_neg]) (congrArg f hv) hr

theorem value_gap (hb : D.box S) (hc : D.clear S) (hs : S.ready J r) (h : D.tracks S e)
    (hg : D.gapTest S B J r z x s τ e) : D.gap S B J τ := by
  have hp := force_pair hb hs h hg
  have hr := endpoint_margin hc hs h hg
  obtain ⟨ha, he⟩ := endpoint_bound hc hs hr
  have hi := simulation hb B ha (fun _ => Section.informed_exists)
    (fun _ => Section.simulate_rail hs)
  have hu : D.value B (S.endpointCases J) ≤ -τ := csInf_le (bounded_bounds B hb ha) he
  refine ⟨hb,hc,hg.2.1,hp,hr,ha,hi,hu,?_⟩
  intro h hh
  have hl := single_floor hb hc hp hh
  exact ⟨hl, (values_ordered B hb (add_nonneg J.shared J.localNoise) h (fixed_available hc)).2,
    by unfold price; linarith⟩

end Hardware

theorem diagnostic_gap : GapTarget := by
  intro D S B hb hc
  refine ⟨fun _ _ _ _ _ _ _ hs hg h => Hardware.value_gap hb hc hs h hg,
    fun _ _ _ _ _ _ _ _ _ hs hd hg =>
      Hardware.value_gap hb hc hs (Hardware.band_tracks B hb hd) hg, ?_⟩
  intro hp e he
  obtain ⟨a₁,ha₁,h⟩ := Hardware.thin_tracks S hp he
  exact ⟨a₁,ha₁, fun a ha hu _ _ _ _ _ _ hs hg =>
    Hardware.value_gap (D := D.narrow a ha) hb hc hs (h a ha hu) hg⟩

end Fusion.Geometry
