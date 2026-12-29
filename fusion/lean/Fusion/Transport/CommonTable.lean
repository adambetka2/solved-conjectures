module

public import Fusion.Transport.ProbeReports

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Probe Probe.Experiment

theorem common_table : CommonTableTarget := by
  intro B E S k θ hd hb hr
  let τ := E.ambiguity B S.a
  have ht : 0 ≤ τ := ambiguity_nonneg hd S
  have hτ : τ ≤ E.Ω := min_le_left _ _
  refine ⟨fun ω _ => nominal_table hd hb ω,fun _ hT _ hw => shared hd hb hr hT hw,?_,?_⟩
  · intro I _
    rcases le_total τ (E.Ω-I) with h|h
    · refine ⟨E.Ω,(abs_of_nonneg hd.2.1).le,fun T hT j hj =>
        ⟨E.Ω,(abs_of_nonneg hd.2.1).le,exact_table hd hT,?_⟩⟩
      rw [max_eq_left h]
      exact le_trans (by linarith only [(abs_le.mp hj).1]) (le_abs_self _)
    refine ⟨0,by rw [abs_zero]; exact hd.2.1,fun T hT j _ => ?_⟩
    rw [max_eq_right h]
    rcases le_total 0 j with hj|hj
    · exact ⟨τ,(abs_of_nonneg ht).le.trans hτ,shared hd hb hr hT (abs_of_nonneg ht).le,
        (le_add_of_nonneg_right hj).trans (le_abs_self _)⟩
    have hu : |-τ| ≤ τ := by rw [abs_neg,abs_of_nonneg ht]
    exact ⟨-τ,hu.trans hτ,shared hd hb hr hT hu,le_trans (by linarith only [hj]) (neg_le_abs _)⟩
  intro δ D
  obtain ⟨T,hT⟩ := nominal_table hd hb 0
  exact ⟨E.readings k θ δ D T,fun _ hw => realizable hd (shared hd hb hr hT hw) δ D⟩

end Fusion.Transport
