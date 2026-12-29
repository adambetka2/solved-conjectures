module

public import Fusion.Geometry.Minimax

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable {S : Section} {P : Pulse} {σ : ℝ} {E : Set (Shot S)}

theorem zero_state (S : Section) : S.state 0 0 0 := by
  simpa only [state, abs_zero] using And.intro S.nonneg (And.intro S.normal S.tangent)

theorem fixed_exists (he : E ∈ S.fixedCases) : E.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := he
  exact ⟨⟨0, 0, 0, u, S.zero_state, hu⟩, rfl⟩

theorem informed_exists (he : E ∈ S.informedCases) : E.Nonempty := by
  obtain ⟨f, hf, rfl⟩ := he
  exact ⟨⟨0, 0, 0, f 0 0 0, S.zero_state, hf _ _ _⟩, rfl⟩

theorem measured_exists {h : ℝ} (hσ : 0 ≤ σ) (he : E ∈ S.measuredCases σ h) : E.Nonempty := by
  obtain ⟨x, f, hf, rfl⟩ := he
  exact ⟨⟨0, 0, 0, f (reading x h 0 0 0), S.zero_state, hf _⟩, 0, by simpa using hσ, rfl⟩

theorem simulate_fixed (h σ : ℝ) (he : E ∈ S.fixedCases) :
    ∃ V ∈ S.measuredCases σ h, V ⊆ E := by
  obtain ⟨u, hu, rfl⟩ := he
  refine ⟨_, ⟨0, fun _ => u, fun _ => hu, rfl⟩, ?_⟩
  rintro p ⟨_, _, hp⟩
  exact hp

theorem simulate_probe {h : ℝ} (hσ : 0 ≤ σ) (he : E ∈ S.measuredCases σ h) :
    ∃ V ∈ S.informedCases, V ⊆ E := by
  obtain ⟨x, f, hf, rfl⟩ := he
  refine ⟨_, ⟨fun m A _ => f (reading x h m A 0), fun _ _ _ => hf _, rfl⟩, ?_⟩
  intro p hp
  exact ⟨0, by simpa using hσ, hp⟩

end Section

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {σ h z : ℝ} {X Y : Options S}

theorem can_simulate (ha : D.available X) (he : ∀ V ∈ Y, V.Nonempty)
    (hs : ∀ E ∈ X, ∃ V ∈ Y, V ⊆ E) : D.available Y := by
  obtain ⟨E, hE, h⟩ := ha.2
  obtain ⟨V, hV, hv⟩ := hs E hE
  exact ⟨he, V, hV, fun _ hp => h _ (hv hp)⟩

theorem simulation (hb : D.box S) (B : Limits) (ha : D.available X)
    (he : ∀ V ∈ Y, V.Nonempty) (hs : ∀ E ∈ X, ∃ V ∈ Y, V ⊆ E) :
    D.value B Y ≤ D.value B X := by
  apply le_csInf (nonempty_bounds B hb ha)
  rintro z ⟨E, hE, h⟩
  obtain ⟨V, hV, hv⟩ := hs E hE
  exact csInf_le (bounded_bounds B hb (can_simulate ha he hs)) ⟨V, hV, fun _ hp => h _ (hv hp)⟩

theorem observed_available (hσ : 0 ≤ σ) (h : ℝ) (ha : D.available S.fixedCases) :
    D.available (S.measuredCases σ h) :=
  can_simulate ha (fun _ => Section.measured_exists hσ) (fun _ => Section.simulate_fixed h σ)

theorem informed_available (hσ : 0 ≤ σ) (ha : D.available (S.measuredCases σ h)) :
    D.available S.informedCases :=
  can_simulate ha (fun _ => Section.informed_exists) (fun _ => Section.simulate_probe hσ)

theorem fixed_available (hc : D.clear S) : D.available S.fixedCases :=
  ⟨fun _ => Section.fixed_exists,
    _, ⟨0, by simpa using S.reach, rfl⟩, fun p _ => hc p⟩

theorem values_ordered (B : Limits) (hb : D.box S) (hσ : 0 ≤ σ) (h : ℝ)
    (ha : D.available S.fixedCases) :
    D.value B S.informedCases ≤ D.value B (S.measuredCases σ h) ∧
      D.value B (S.measuredCases σ h) ≤ D.value B S.fixedCases :=
  ⟨simulation hb B (observed_available hσ h ha) (fun _ => Section.informed_exists)
      (fun _ => Section.simulate_probe hσ),
    simulation hb B ha (fun _ => Section.measured_exists hσ)
      (fun _ => Section.simulate_fixed h σ)⟩

def raw (P : Pulse) {S : Section} (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, P.loss S p.m p.A p.Z p.u ≤ z}

theorem raw_full (P : Pulse) (S : Section) : raw P S.informedCases = P.full S := by
  ext z
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, h⟩
    exact ⟨f, hf, fun m A Z hs => h ⟨m, A, Z, f m A Z, hs, hf m A Z⟩ rfl⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
    intro p hp
    change p.u = f p.m p.A p.Z at hp
    rw [hp]
    exact h _ _ _ p.state

theorem raw_fixed (P : Pulse) (S : Section) : raw P S.fixedCases = P.fixed S := by
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
    exact ⟨u, hu, fun m A Z hs => h ⟨m, A, Z, u, hs, hu⟩ rfl⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    intro p hp
    change p.u = u at hp
    rw [hp]
    exact h _ _ _ p.state

theorem raw_observed (P : Pulse) (S : Section) (σ h : ℝ) :
    raw P (S.measuredCases σ h) = P.observed S σ h := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, f, hf, rfl⟩, hl⟩
    exact ⟨x, f, hf, fun m A Z e hs he => hl
      ⟨m, A, Z, f (Section.reading x h m A e), hs, hf _⟩ ⟨e, he, rfl⟩⟩
  · rintro ⟨x, f, hf, hl⟩
    refine ⟨_, ⟨x, f, hf, rfl⟩, ?_⟩
    rintro p ⟨e, he, hp⟩
    rw [hp]
    exact hl _ _ _ e p.state he

theorem mapped_least (B : Limits) (hb : D.box S) (hc : D.clear S)
    (ha : D.available X) (hl : IsLeast (raw D.P X) z) :
    IsLeast (D.idealBounds B X) (B.baseline z) := by
  constructor
  · obtain ⟨E, hE, h⟩ := hl.1
    exact ⟨E, hE, fun p hp => ⟨hc p, B.baseline_mono (h p hp)⟩⟩
  rintro y ⟨E, hE, h⟩
  let f (p : Shot S) := D.P.loss S p.m p.A p.Z p.u
  have hn := (ha.1 E hE).image f
  have hu : BddAbove (f '' E) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact Pulse.loss_le_one hb.1 p.state p.current
  have hz : z ≤ sSup (f '' E) := hl.2 ⟨E, hE, fun p hp => le_csSup hu ⟨p, hp, rfl⟩⟩
  apply (B.baseline_mono hz).trans
  have ht : Continuous B.baseline := by
    unfold Limits.baseline Limits.hot
    fun_prop
  rw [B.baseline_mono.map_csSup_of_continuousAt ht.continuousAt hn hu]
  apply csSup_le (hn.image _)
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact (h p hp).2

theorem clear_of_spacious (hd : D.spacious S) : D.clear S := by
  intro p
  let N := p.A - p.u
  have hN : |N| ≤ S.F + S.I := (abs_sub _ _).trans (add_le_add p.state.2.1 p.current)
  have hm := p.state.1
  have hz := p.state.2.2
  have hs₀ : 0 ≤ 1 - p.m ^ 2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hm.trans S.small.le) 2
    rw [sq_abs, one_pow] at hu
    exact sub_nonneg.mpr hu
  have ha : |Plate.shift p.m N p.Z| ≤ S.F + S.I + 2 * S.M * S.T := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hs₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans hN
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul (by gcongr) hz (abs_nonneg _) (mul_nonneg (by norm_num) S.nonneg)
  change D.C.captures D.P.R p.m N p.Z
  apply Plate.catches D.outward
  intro s hs
  have hp : |s * Plate.shift p.m N p.Z| ≤ S.F + S.I + 2 * S.M * S.T := by
    rw [abs_mul, hs, one_mul]
    exact ha
  have hk : D.P.R + |p.m| * D.C.Q < D.C.plane p.m N p.Z s := by
    unfold Plate.plane
    linarith [hd.1, (abs_le.mp hp).1, mul_le_mul_of_nonneg_right hm D.depth.le,
      mul_nonneg (sq_nonneg p.m) D.C.distance.le]
  refine ⟨hk, ?_⟩
  intro t ht
  have he : |p.m * (s * D.C.D) - p.m * N + p.Z| ≤ S.M * D.C.D + S.M * (S.F + S.I) + S.T := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hz)
    · rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos D.C.distance]
      exact mul_le_mul_of_nonneg_right hm D.C.distance.le
    · rw [abs_mul]
      exact mul_le_mul hm hN (abs_nonneg _) S.nonneg
  have ht' : |t * (p.m * (s * D.C.D) - p.m * N + p.Z)| ≤
      S.M * D.C.D + S.M * (S.F + S.I) + S.T := by
    rw [abs_mul, ht, one_mul]
    exact he
  refine ⟨D.C.Q, le_rfl, ?_, D.C.margin, ?_⟩
  · unfold Plate.edge
    linarith [hd.2, (abs_le.mp ht').2]
  · have hh : |s * p.m * t * D.C.Q| ≤ |p.m| * D.C.Q := by
      rw [abs_mul, Plate.signed_magnitude hs ht, abs_of_pos D.depth]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hh).1])
      (sub_nonneg.mpr D.C.margin.le)

end Hardware

theorem information_cost : DecisionTarget := by
  intro D S B hb
  refine ⟨Hardware.clear_of_spacious, ?_⟩
  intro σ H h hσ hh hw
  refine ⟨Hardware.values_ordered B hb hσ h, ?_⟩
  intro hc
  have ha := Hardware.fixed_available hc
  have ho := Hardware.observed_available hσ h ha
  have hi := Hardware.informed_available hσ ho
  have hl := Hardware.mapped_least B hb hc hi (z := D.P.informed S)
    (by rw [Hardware.raw_full]; exact Pulse.full_least hb.1)
  have hm := Hardware.mapped_least B hb hc ho (z := D.P.one S σ h)
    (by rw [Hardware.raw_observed]; exact Pulse.observed_least hb.1 hσ hw hh)
  have hf := Hardware.mapped_least B hb hc ha (z := D.P.blind S)
    (by rw [Hardware.raw_fixed]; exact Pulse.fixed_least hb.1)
  refine ⟨hl, hm, hf, ?_⟩
  have h₁ := Hardware.minimax_estimate B hb hi
  have h₂ := Hardware.minimax_estimate B hb ho
  rw [Hardware.comparison, hl.csInf_eq] at h₁
  rw [Hardware.comparison, hm.csInf_eq] at h₂
  unfold Hardware.price
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Fusion.Geometry
