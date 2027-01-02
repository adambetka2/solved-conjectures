module

public import Fusion.Geometry.Routing
public import Fusion.Geometry.Information
public import Fusion.Transport.Realization

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {m A Z u : ℝ} {c : Cell}
    {K : Coefficients c} {F : Flux c}

theorem depth (D : Hardware) : 0 < D.C.Q := D.C.shrinking.trans_lt D.C.margin

theorem layer_pos (D : Hardware) (m : ℝ) : 0 < layer D.ℓ m :=
  mul_pos D.guide (Real.sqrt_pos.mpr (by positivity))

theorem source_limit (P : Pulse) (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    |S.L + m * (A - u) - Z| + |m| * (P.w + P.b) ≤
      S.L + S.T + S.M * (S.F + S.I) + S.M * (P.w + P.b) := by
  apply add_le_add _ (mul_le_mul_of_nonneg_right hs.1 (add_nonneg P.thickness P.width.le))
  have ha := (abs_sub A u).trans (add_le_add hs.2.1 hu)
  have he : |m * (A - u)| ≤ S.M * (S.F + S.I) := by
    rw [abs_mul]
    exact mul_le_mul hs.1 ha (abs_nonneg _) S.nonneg
  apply (abs_sub _ _).trans
  have hh := (abs_add_le S.L (m * (A - u))).trans (add_le_add (abs_of_pos S.lever).le he)
  linarith [hs.2.2]

theorem matching_cell (hb : D.box S) (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    ∃ c : Cell, D.matchesCell S m A Z u c := by
  have he := Pulse.fits_residual hb.1 hs hu
  unfold Pulse.cap at he
  exact ⟨⟨layer D.P.a₀ m, D.P.R, D.C.Q, D.P.p, D.P.b, D.P.w, S.demand m A Z - u,
    S.L + m * (A - u) - Z, m, D.P.positive m, D.P.span, D.depth, D.P.width, D.P.thickness,
    by linarith, (source_limit D.P hs hu).trans hb.2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exists_solution (D : Hardware) (m : ℝ) (c : Cell) :
    ∃ (K : Coefficients c) (F : Flux c), D.solution m K F := by
  have hg := D.layer_pos m
  obtain ⟨K, hn, _, _, hv, _⟩ := normalized_model c hg (fun _ => 0) (fun _ => 0) 0 le_rfl (by simp)
  obtain ⟨F, hs⟩ := realized_flux (Coefficients.regular_of_normalized hg hn hv)
  exact ⟨K, F, hn, hv, hs⟩

theorem exists_outcome (B : Limits) (hb : D.box S) (hs : S.state m A Z) (hu : |u| ≤ S.I) :
    ∃ c K F d, D.outcome S B m A Z u c K F d := by
  obtain ⟨c, hc⟩ := matching_cell hb hs hu
  obtain ⟨K, F, hf⟩ := D.exists_solution m c
  obtain ⟨d, hd, _⟩ := B.worst_left (load_nonneg F.plus) (load_nonneg F.minus)
    F.escape_nonneg (Flux.balance hf.2.2)
  exact ⟨c, K, F, d, hc, hf, hd⟩

theorem box_of_outcomes (hh : ∀ m A Z u, S.state m A Z → |u| ≤ S.I →
      ∃ c K F d, D.outcome S B m A Z u c K F d) : D.box S := by
  have hm := abs_of_nonneg S.nonneg
  have ha := abs_of_nonneg S.normal
  have hz := abs_of_nonneg S.tangent
  have hi : |-S.I| ≤ S.I := by rw [abs_neg, abs_of_nonneg S.reach]
  constructor
  · obtain ⟨c, _, _, _, ⟨_, hr, _, _, hb, hw, hd, _⟩, _⟩ :=
      hh S.M S.F S.T _ ⟨hm.le, ha.le, hz.le⟩ hi
    have hu := c.insideX
    rw [hr, hb, hw, hd, sub_neg_eq_add] at hu
    unfold Pulse.fits Pulse.cap
    change S.demand S.M S.F S.T + S.I ≤ _
    linarith [le_abs_self (S.demand S.M S.F S.T + S.I)]
  · obtain ⟨c, _, _, _, ⟨_, _, hq, _, hb, hw, _, hc, ht⟩, _⟩ :=
      hh S.M S.F (-S.T) _ ⟨hm.le, ha.le, by rw [abs_neg, hz]⟩ hi
    have hu := c.insideY
    rw [hq, hb, hw, hc, ht, hm, sub_neg_eq_add, sub_neg_eq_add] at hu
    linarith [le_abs_self (S.L + S.M * (S.F + S.I) + S.T)]

theorem incident_Y (hc : D.matchesCell S m A Z u c) (x : ℝ) :
    c.sourceY (coordinate m A Z u x S.L) = stable m A Z u x S.L := by
  obtain ⟨_, _, _, _, _, _, hd, hy, hm⟩ := hc
  rw [Cell.sourceY, hd, hy, hm]
  unfold stable coordinate Section.demand
  ring

theorem ideal_eq (hc : D.matchesCell S m A Z u c) :
    c.ideal = D.P.signed m (S.demand m A Z - u) := by
  obtain ⟨ha, hr, _, hp, hb, hw, hd, _⟩ := hc
  rw [Cell.ideal, ha, hr, hp, hb, hw, hd]
  rfl

theorem defect_eq (hc : D.matchesCell S m A Z u c) :
    c.uniformDefect (layer D.ℓ m) = D.defect |m| := by
  obtain ⟨ha, hr, hq, _⟩ := hc
  unfold Cell.uniformDefect Cell.ceiling Cell.N Cell.diameterSq Cell.floorWeight defect
  simp only [ha, hr, hq, Pulse.even_layer]

theorem estimates (hc : D.matchesCell S m A Z u c) (hf : D.solution m K F) :
    escapeFloor c (layer D.ℓ m) ≤ F.escape ∧ F.escape ≤ escapeCeiling c (layer D.ℓ m) ∧
      |load F.plus - load F.minus - D.P.signed m (S.demand m A Z - u)| ≤ F.escape + D.defect |m| := by
  obtain ⟨_, ⟨v, hl, hr, hq, hd, he⟩, hf₁, hf₂⟩ :=
    Flux.uniform_of_steady (D.layer_pos m) hf.1 hf.2.2 hf.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [escapeFloor, sub_le_comm, le_div_iff₀ (pow_pos c.N_pos 2)]
    exact hf₁
  · exact (le_div_iff₀ (pow_pos c.M_pos 2)).mpr hf₂
  · rw [← ideal_eq hc, ← defect_eq hc, ← he, ← hl, ← hr, ← hq, ← hd]
    exact v.error

end Hardware

theorem finite_cell : RealizationTarget := by
  intro D S B
  exact ⟨⟨fun hb _ _ _ _ hs hu => Hardware.exists_outcome B hb hs hu, Hardware.box_of_outcomes⟩,
    fun _ _ _ _ _ hc => Hardware.incident_Y hc,
    fun _ _ _ _ _ _ _ _ ho => Hardware.estimates ho.1 ho.2.1⟩

end Fusion.Geometry
