module

public import Fusion.Transport.ResolvedFlow
public import Fusion.Transport.EdgeStrip
public import Fusion.Transport.TransverseStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Set

variable {S : Cell} {F : Flux S} {k θ ζ t H C q s σ : ℝ}

theorem projected_trace (F : Flux S) (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (y : ℝ) :
    ∃ t, |t| ≤ S.R*S.Q ∧ F.closedBand σ (y-H) (y+H) ≤ 2*F.output (focus t (S.R*H)) := by
  let c := max (-S.Q) (min S.Q y)
  let t := σ*S.R*c
  let f (z : ℝ) := kernel t (S.R*H) (σ*S.R*z)
  let P := oriented F.plus F.minus σ
  have hc : |c| ≤ S.Q := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [S.depth])
    (min_le_left _ _)⟩
  have hm : |σ*S.R| = S.R := by rcases hb with rfl|rfl <;> simp [abs_of_pos S.span]
  refine ⟨t,label_span hm.le hc,?_⟩
  have hf : Continuous f := (kernel_smooth _ _).continuous.comp (continuous_const.mul continuous_id)
  have he : MeasurableSet {z : Segment S.Q | y-H ≤ z.val ∧ z.val ≤ y+H} :=
    (measurableSet_le measurable_const continuous_subtypeVal.measurable).inter
      (measurableSet_le continuous_subtypeVal.measurable measurable_const)
  have hl : F.closedBand σ (y-H) (y+H) ≤ trace P (fun z => 2*f z) := by
    rw [Flux.closedBand,← integral_indicator_one he]
    refine integral_mono ((integrable_const (1:ℝ)).indicator he)
      (trace_integrable P (continuous_const.mul hf)) ?_
    intro z
    by_cases hz : y-H ≤ z.val ∧ z.val ≤ y+H
    · rw [indicator_of_mem hz]
      have h₁ : z.val-H ≤ c := le_max_of_le_right (le_min
        (by linarith only [z.property.2,hp]) (by linarith only [hz.2]))
      have h₂ : c ≤ z.val+H := max_le (by linarith only [z.property.1,hp])
        (min_le_of_right_le (by linarith only [hz.1]))
      have hd : |σ*S.R*z.val-t| ≤ S.R*H := by
        unfold t
        rw [← mul_sub,abs_mul,hm]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩)
          S.span.le
      change 1 ≤ 2*kernel t (S.R*H) (σ*S.R*z.val)
      linarith only [kernel_half (mul_pos S.span hp) hd]
    rw [indicator_of_notMem hz]
    exact mul_nonneg (by norm_num) (kernel_pos _ _ _).le
  rw [trace_scale] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (covered_trace F hb t (S.R*H)) (by norm_num))

theorem shadow.band (h : shadow F k ζ s C) (hz : 0 ≤ ζ) (hc : 0 < C) (hs : s ∈ Ioc 0 (1/4))
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q)
    (hh : resolutionCost C s*(S.a+S.R*ζ) ≤ H) (y : ℝ) :
    ∃ t, F.closedBand σ (y-H) (y+H) ≤ 4 * envelope S k t (S.R*H) := by
  obtain ⟨t,ht,he⟩ := projected_trace F hb hp y
  have hu := (abs_le.mp (h.resolve hz hc hs.1 ht hp (by linarith only [hH,S.depth]) hh).1).2
  have hm := mul_le_mul_of_nonneg_right hs.2 (envelope_range S k t (S.R*H)).1
  exact ⟨t,by linarith only [he,hu,hm,(envelope_range S k t (S.R*H)).1]⟩

theorem shadow.upper {R Q Θ ν l : ℝ} (hc : 0 < C) (hs : s ∈ Ioc 0 (1/4))
    (ht : ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q →
      F.shelteredFlow k θ Θ ν l ζ v → shadow F k ζ s C) :
    shearUpper R Q Θ ν l s (resolutionCost C s) := by
  rintro S F k θ ζ v rfl rfl hf
  have h := ht S F k θ ζ v rfl rfl hf
  refine ⟨h.reserve hf.valid hf.cross.1 hc hs.1,?_⟩
  intro σ hb H hp hH hh y
  obtain ⟨t,he⟩ := h.band hf.cross.1 hc hs hb hp hH hh y
  have hd := mul_pos S.span hp
  refine ⟨?_,?_,?_⟩
  · intro u hw hu hs'
    exact he.trans ((mul_le_mul_of_nonneg_left (transverse_envelope hf.valid.1 hw hu hs' t hd)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  · intro hm hu hw hp' hr
    exact he.trans ((mul_le_mul_of_nonneg_left (edge_envelope hf.valid.1 hm hu hw hp' hr t hd)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  · intro hm hu q j hq hq' hj hw
    exact he.trans ((mul_le_mul_of_nonneg_left (fold_envelope hf.valid.1 hm hu hq hq' t hd hj hw)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end Island

end Fusion.Transport
