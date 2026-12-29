module

public import Fusion.Geometry.Safety
public import Fusion.Geometry.Severity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {D : Hardware} {S : Section} {c : Cell} {K : Coefficients c} {F : Flux c}
  {m a b g R A Z u : ℝ} {p : Shot S}

theorem layer_floor (ha : 0 < a) (m : ℝ) : a ≤ layer a m := by
  apply le_mul_of_one_le_right ha.le
  simpa using sqrt_le_sqrt (le_add_of_nonneg_right (a := (1 : ℝ)) (sq_nonneg m))

theorem layer_roof (ha : 0 < a) (hm : |m| ≤ S.M) : layer a m ≤ layer a S.M :=
  mul_le_mul_of_nonneg_left (sqrt_le_sqrt (add_le_add_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg m) hm 2) _)) ha.le

theorem angle_order (ha : 0 < a) (hb : a ≤ b) (hR : 0 ≤ R) : angle b R ≤ angle a R :=
  arsinh_le_arsinh.mpr (div_le_div_of_nonneg_left hR ha hb)

theorem weight_order (hg : 0 < g) (ht : g ≤ a) (R Q : ℝ) :
    1 - penalty g R Q ≤ 1 - penalty a R Q := by
  apply sub_le_sub_left
  unfold penalty
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by gcongr)

theorem radial_nonneg (D : Hardware) : 0 ≤ D.radialCap := by
  unfold radialCap
  have hp := sub_pos.mpr (penalty_lt_one (R := D.P.R) (Q := D.C.Q) D.guide)
  positivity

theorem source_positive (D : Hardware) (S : Section) : 0 < D.sourceHeight S :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg S.lever S.tangent)
      (mul_nonneg S.nonneg (add_nonneg S.normal S.reach)))
    (mul_nonneg S.nonneg (add_nonneg D.P.thickness D.P.width.le))

theorem radial_ceiling (hc : D.matchesCell S m A Z u c) :
    c.ceiling (layer D.ℓ m) ≤ D.radialCap := by
  have hl := D.guide
  have ht := layer_floor hl m
  have he := sub_pos.mpr (penalty_lt_one (R := D.P.R) (Q := D.C.Q) hl)
  obtain ⟨_, hr, hq, _⟩ := hc
  unfold Cell.ceiling Cell.diameterSq Cell.floorWeight radialCap
  rw [hr, hq]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul (by gcongr) (weight_order hl ht _ _) he.le (by positivity)

theorem angle_caps (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    angle (layer D.P.a₀ S.M) D.P.R ≤ c.N ∧ c.N ≤ angle D.P.a₀ D.P.R ∧
    angle (layer D.P.a₀ S.M) D.C.Q ≤ c.M ∧ c.M ≤ angle D.P.a₀ D.C.Q := by
  obtain ⟨ha, hr, hq, _⟩ := hc
  unfold Cell.N Cell.M
  rw [ha, hr, hq]
  have hl := layer_floor D.P.layer_pos p.m
  have hu := layer_roof D.P.layer_pos p.state.1
  exact ⟨angle_order (D.P.positive _) hu D.P.span.le, angle_order D.P.layer_pos hl D.P.span.le,
    angle_order (D.P.positive _) hu D.depth.le, angle_order D.P.layer_pos hl D.depth.le⟩

theorem defect_nonneg (D : Hardware) (S : Section) : 0 ≤ D.defectCap S :=
  div_nonneg (mul_nonneg (by norm_num) D.radial_nonneg)
    (angle_pos (D.P.positive _) D.P.span).le

theorem budget_nonneg (D : Hardware) : 0 ≤ D.budgetCap := by
  have hr := angle_pos D.P.layer_pos D.P.span
  have hq := angle_pos D.P.layer_pos D.depth
  exact mul_nonneg (by positivity) D.radial_nonneg

theorem wall_nonneg (D : Hardware) (S : Section) : 0 ≤ D.wallCap S :=
  le_min zero_le_one (div_nonneg (add_nonneg (by positivity) D.budget_nonneg) (sq_nonneg _))

theorem defect_bound (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    D.defect |p.m| ≤ D.defectCap S := by
  rw [← defect_eq hc, Cell.uniformDefect, defectCap]
  exact div_le_div₀ (mul_nonneg (by norm_num) D.radial_nonneg)
    (mul_le_mul_of_nonneg_left (radial_ceiling hc) (by norm_num))
    (angle_pos (D.P.positive _) D.P.span) (angle_caps hc).1

theorem budget_bound (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    c.uniformBudget (layer D.ℓ p.m) ≤ D.budgetCap := by
  obtain ⟨_, hn, _, hm⟩ := angle_caps hc
  have ha := angle_pos D.P.layer_pos D.P.span
  have hb := angle_pos D.P.layer_pos D.depth
  have hp := c.floor_pos (D.layer_pos p.m)
  have he : 0 ≤ c.ceiling (layer D.ℓ p.m) := by
    unfold Cell.ceiling Cell.diameterSq
    positivity
  unfold Cell.uniformBudget budgetCap
  apply mul_le_mul _ (radial_ceiling hc) he (by positivity)
  gcongr

theorem moment_bound (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    c.difference ≤ angle D.P.a₀ (D.sourceHeight S) ^ 2 := by
  have ht : 0 ≤ c.momentX := c.incident_nonneg (fun _ => sq_nonneg _)
  have hs : |c.c| + |c.m| * (c.w + c.b) ≤ D.sourceHeight S := by
    obtain ⟨_, _, _, _, hb, hw, _, hy, hm⟩ := hc
    rw [hb, hw, hy, hm]
    exact source_limit D.P p.state p.current
  have ha : D.P.a₀ ≤ c.a := hc.1.symm ▸ layer_floor D.P.layer_pos p.m
  have h := c.incident_floor (f := fun x => (-1 : ℝ) * angle c.a (c.sourceY x) ^ 2)
    (l := -(angle D.P.a₀ (D.sourceHeight S) ^ 2)) (continuous_const.mul
      ((c.source_continuous.div_const c.a).arsinh.pow 2)) (by
      intro x hx
      rw [neg_one_mul, neg_le_neg_iff]
      have hu := (angle_bound c.layer ((c.source_bounds hx).2.trans hs)).trans
        (angle_order D.P.layer_pos ha (D.source_positive S).le)
      exact sq_le_sq.mpr (hu.trans (le_abs_self _)))
  rw [Cell.incident_scale, neg_one_mul, neg_le_neg_iff] at h
  exact (sub_le_self _ ht).trans h

theorem escape_bound (hc : D.matchesCell S p.m p.A p.Z p.u c) (hf : D.solution p.m K F) :
    F.escape ≤ D.wallCap S := by
  have hh : load F.plus + load F.minus + F.escape = 1 := Flux.balance hf.2.2
  obtain ⟨_, hn, hm, _⟩ := angle_caps hc
  have h₁ := budget_bound hc
  have h₂ := moment_bound hc
  have h₃ := pow_le_pow_left₀ c.N_pos.le hn 2
  refine le_min (by linarith [load_nonneg F.plus, load_nonneg F.minus]) ?_
  apply (estimates hc hf).2.1.trans
  have hp := angle_pos (D.P.positive S.M) D.depth
  exact div_le_div₀ (add_nonneg (by positivity) D.budget_nonneg)
    (add_le_add (add_le_add h₃ h₂) h₁) (pow_pos hp _) (pow_le_pow_left₀ hp.le hm 2)

end Fusion.Geometry.Hardware
