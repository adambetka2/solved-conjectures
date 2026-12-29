module

public import Fusion.Transport.RadialFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ : ℝ}

namespace Island

theorem unit_barrier (ha : admissible S k θ) :
    ∃ w : Test, ContDiff ℝ 2 w ∧ ∀ z : Rect S, 1 ≤ w (point z) ∧ generator k θ w z ≤ -1 := by
  let c := 3*S.a^2
  let b := S.diameterSq+k^2*S.diameterSq^2
  have hc : 0 < c := mul_pos (by norm_num) (sq_pos_of_pos S.layer)
  have he := cmp_scale (potential_smooth k) (-1/c)
  refine ⟨(fun _ => 1+b/c) + (-1/c) • (potential k),contDiff_const.add he,fun z => ⟨?_,?_⟩⟩
  · have hh : potential k (point z) ≤ b := radius_cap k (abs_le.mpr z.1.property)
      (abs_le.mpr z.2.property)
    change 1 ≤ 1+b/c+(-1/c)*potential k (point z)
    field_simp
    linarith
  · have hh : c ≤ generator k θ (potential k) z :=
      (le_add_of_nonneg_right (by positivity)).trans (generator_radius ha z)
    rw [generator_add k θ contDiff_const he,generator_const,generator_scale k θ (potential_smooth k)]
    field_simp
    linarith

def curvedLaw (ha : admissible S k θ) : HeatLaw S where
  sample x := (bentX k x (S.sourceY x),bentY k x (S.sourceY x))
  regular := S.bent_continuous k
  visible := ha.2.2.2
  run := generator k θ
  adds := generator_add k θ
  scales := generator_scale k θ
  zero := generator_const k θ 0
  floor := generator_floor ha
  barrier := unit_barrier ha

theorem curved_exists (ha : admissible S k θ) : ∃ F : Flux S, F.curvedSteady k θ := by
  obtain ⟨F,hF⟩ := (curvedLaw ha).realize
  exact ⟨F,fun u hu => hF u hu (generator_continuous ha hu)⟩

end Island

open Island

theorem Flux.curved_const (hs : F.curvedSteady k θ) (c : ℝ) :
    F.output (fun _ => c) = c := by
  have h := (hs (fun _ => c) contDiff_const).2
  simpa only [generator_const,bentInput,Cell.incident_const,integral_zero,add_zero] using h

theorem Flux.curved_total (hs : F.curvedSteady k θ) : F.total = 1 := by
  have he := F.curved_const hs 1
  simp only [output,trace_const,mul_one] at he
  rw [total,escape,← add_assoc]
  exact he

theorem Flux.curved_radial (ha : Island.admissible S k θ) (hs : F.curvedSteady k θ) :
    3*S.a^2*load F.heat + 3*F.weighted/S.factor θ^2 ≤
      S.diameterSq + k^2*S.diameterSq^2 - bentInput S k (Island.radius k) := by
  obtain ⟨hi,h⟩ := hs (potential k) (potential_smooth k)
  have he := F.output_compare (potential_smooth k).continuous
    (continuous_const (y := S.diameterSq+k^2*S.diameterSq^2)) fun _ _ hx hy => radius_cap k hx hy
  rw [h,F.curved_const hs] at he
  have hc := integrable_const (μ := (F.heat : Measure (Rect S))) (3*S.a^2)
  have hw := F.weighted_integrable.const_mul (3/S.factor θ^2)
  have hm := integral_mono (hc.add hw) hi (generator_radius ha)
  simp only [Pi.add_apply] at hm
  rw [integral_add hc hw,integral_const,smul_eq_mul,integral_const_mul] at hm
  change load F.heat * (3*S.a^2) + 3/S.factor θ^2*F.weighted ≤ _ at hm
  change bentInput S k (Island.radius k) + _ ≤ _ at he
  rw [div_mul_eq_mul_div, mul_comm (load F.heat)] at hm
  exact hm.trans (le_sub_iff_add_le'.mpr he)

theorem island_balance : IslandTarget := by
  intro S k θ ha
  exact ⟨S.curved_bounds ha, fun _ _ => generator_tensor k θ, curved_exists ha,
    fun F hs => ⟨F.curved_total hs,F.curved_radial ha hs⟩⟩

end Fusion.Transport
