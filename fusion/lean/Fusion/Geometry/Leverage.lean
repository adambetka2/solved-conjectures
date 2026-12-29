module

public import Fusion.Geometry.HiddenPair
public import Fusion.Geometry.Baseline

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable {S : Section} {J : Access} {r : ℝ}

theorem reduced_range (hs : S.ready J r) : S.reduced J.total ∈ Icc 0 S.I :=
  ⟨sub_nonneg.mpr ((wide_total hs).trans
    (le_add_of_nonneg_right (mul_nonneg S.lever.le S.nonneg))), sub_le_iff_le_add.mpr hs.2.2.2.1⟩

theorem rail_bounded (hs : S.ready J r) (v : (Fin 2 → ℝ) × (Fin 0 → ℝ)) :
    |S.railCommand J v| ≤ S.reduced J.total :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self (reduced_range hs).1) (min_le_left _ _)⟩

theorem rail_residual (hs : S.ready J r) {v : (Fin 2 → ℝ) × (Fin 0 → ℝ)} {m A Z : ℝ}
    (hc : S.compatible J.endpoints silent v m A Z) :
    |S.demand m A Z - S.railCommand J v| ≤ J.total + S.T * S.M := by
  have hh := (baseline_design S J (wide_total hs) hs.2.1 (hs.1.1.trans hs.1.2)
    hs.2.2.2.1).2.mpr hs.2.2.2.2
  have ht := (rectangle_design S J (wide_total hs) _).1.mp hh
  have hr := abs_le.mp ((Access.endpoints_safe hs.2.1 ht).2 v m A Z hc)
  have he := abs_le.mp ((demand_le (m := m) hc.1.2.1 hc.1.2.2).trans (S.extreme_mono hc.1.1))
  have hl : S.extreme S.M = S.reduced J.total + (J.total + S.T * S.M) := by
    unfold extreme reduced
    ring
  unfold railCommand
  rw [abs_le]
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith) (min_le_of_right_le (by linarith))
  · rw [sub_le_comm]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))

theorem rail_reach (S : Section) (J : Access) (I : ℝ)
    (f : (Fin 2 → ℝ) × (Fin 0 → ℝ) → ℝ) (hf : ∀ v, |f v| ≤ I)
    (h : ∀ v m A Z, S.compatible J.endpoints silent v m A Z →
      |S.demand m A Z - f v| ≤ J.total + S.T * S.M) : S.reduced J.total ≤ I := by
  let v := (fun i => S.F + J.endpoints.trace .normal S.M i,
    fun j => S.T + silent.trace .tangent S.M j)
  have hh := (abs_le.mp (h v S.M S.F S.T ⟨Pulse.extreme_state ⟨S.nonneg, le_rfl⟩,
    J.endpoints.noiseless .normal _ _, silent.noiseless .tangent _ _⟩)).2
  unfold demand at hh
  unfold reduced
  linarith [(abs_le.mp (hf v)).2]

end Section

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {J : Access} {r : ℝ}

theorem rail_safe (hc : D.clear S) (hs : S.ready J r) (hg : D.separation S B J r) :
    D.rail S B J := by
  have hr := Section.reduced_range hs
  refine ⟨hr, Section.rail_bounded hs, ?_, S.rail_reach J⟩
  intro v m A Z ha
  have hd := Section.rail_residual hs ha
  let p : Shot S := ⟨m, A, Z, S.railCommand J v, ha.1, (Section.rail_bounded hs v).trans hr.2⟩
  have he : D.P.loss S p.m p.A p.Z p.u ≤ D.P.railCeiling S J.total := by
    apply le_trans _ (D.P.scale_transfer p.state.1 _).2
    exact abs_thick_mono (D.P.positive _) D.P.span (hd.trans (le_abs_self _))
  have hu (c : Cell) (K : Coefficients c) (F : Flux c) (d : Delivery)
      (ho : D.outcome S B m A Z (S.railCommand J v) c K F d) : B.severity d < 0 := by
    apply lt_of_le_of_lt (Limits.severity_bound ho.2.2)
    exact lt_of_le_of_lt ((pointwise B (p := p) ho.1 ho.2.1).2.trans
      (add_le_add_left (B.baseline_mono he) _)) hg.1
  exact ⟨hd, ⟨hc p, fun c K F d ho => (B.severity_safe d).mpr (hu c K F d ho).le⟩, hu⟩

end Hardware

theorem diagnostic_separation : DiagnosticTarget := by
  intro D S B J r hb hc hs hg
  exact ⟨hb, hc, hs, hg, Hardware.ambiguous hb hs hg, Hardware.rail_safe hc hs hg⟩

end Fusion.Geometry
