module

public import Fusion.Transport.ProbeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology CellTest

variable {S : Cell} {F : Flux S} {k θ A b c L U h w r ξ m : ℝ} {v : Flow S}

theorem Flux.probe_error (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (ht : S.R*S.Q*(U-L) ≤ 2)
    (hr : F.deltaProbe k r = 0) (hξ : 0 ≤ ξ) (hm : |m-F.deltaProbe k b| ≤ ξ) :
    (1-S.R*S.Q*(U-L)/2)*|r-b| * |F.spread k| ≤
      sectorCost (S.R*S.Q) L U * exp (2*(S.R*S.Q)*|b|)*(|m|+ξ) := by
  let A := S.R*S.Q
  let w := U-L
  let C := sectorCost A L U
  have ha' : 0 < A := mul_pos S.span S.depth
  have hc : 0 < C := by unfold C sectorCost; positivity
  change (1-A*w/2)*|r-b| * |F.spread k| ≤ C*exp (2*A*|b|)*(|m|+ξ)
  by_cases hb : b = r
  · rw [hb,sub_self,abs_zero,mul_zero,zero_mul]
    positivity
  rw [abs_sub_comm]
  have hl := (Flux.delta_step ha hs hv hf ht hr hb).2.2.2.1
  have h₀ : 0 ≤ 1-A*w/2 := by change A*w ≤ 2 at ht; linarith only [ht]
  have hh : 0 < |b-r| := abs_pos.mpr (sub_ne_zero.mpr hb)
  have he := (dispersion_small ha' (sub_nonneg.mpr hv.1) hh ht).2
  have hm' : |F.deltaProbe k b| ≤ |m|+ξ := by
    have hu := abs_sub_le (F.deltaProbe k b) m 0
    rw [sub_zero,sub_zero,abs_sub_comm (F.deltaProbe k b) m] at hu
    linarith only [hu,hm]
  have hz := Flux.mass_pos ha hf 0
  have hx : F.tiltMass k 0*(|b-r|-w*dispersion A |b-r|) ≤ exp (2*A*|b|)*(|m|+ξ) := by
    have hi := mul_le_mul_of_nonneg_left (hl.trans hm') (exp_pos (2*A*|b|)).le
    change exp (2*A*|b|)*(exp (-(2*A*|b|))*F.tiltMass k 0*(|b-r|-w*dispersion A |b-r|)) ≤ _ at hi
    rw [← mul_assoc,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul] at hi
    exact hi
  calc
    _ ≤ (1-A*w/2)*|b-r| * (C*F.tiltMass k 0) :=
      mul_le_mul_of_nonneg_left (Flux.spread_mass ha hs hv) (mul_nonneg h₀ hh.le)
    _ = C*(F.tiltMass k 0*((1-A*w/2)*|b-r|)) := by ring
    _ ≤ C*(exp (2*A*|b|)*(|m|+ξ)) := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left he hz.le).trans hx) hc.le
    _ = _ := by ring

theorem inverse_probe : InverseProbeTarget := by
  intro S F k θ v L U ha hs hv hf A w Z Ψ P
  refine ⟨Flux.rate_distance ha hs hv hf,fun ht => ⟨?_,fun r hr => ?_⟩⟩
  · obtain ⟨r,hr⟩ := (Flux.delta_root ha hs hv hf).1
    refine ⟨r,hr,fun b hb => ?_⟩
    by_contra he
    have hh := Flux.delta_step ha hs hv hf ht hr he
    rcases lt_or_gt_of_ne he with h|h
    · exact (hh.2.1 h).ne' hb
    exact (hh.2.2.1 h).ne hb
  exact ⟨fun _ hb => Flux.delta_step ha hs hv hf ht hr hb,
    fun _ _ _ hξ hm => Flux.probe_error ha hs hv hf ht hr hξ hm⟩

end Fusion.Transport
