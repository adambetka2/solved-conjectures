module

public import Fusion.Transport.ShearTransfer

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Set

def resolutionCost (C e : ℝ) : ℝ := max (max 1 C) (2*C/e)

def shadow {S : Cell} (F : Flux S) (k ζ s C : ℝ) : Prop :=
  ∀ t H : ℝ, |t| ≤ S.R*S.Q → 0 < H → H ≤ 2*S.Q →
    C*(S.a+S.R*ζ) ≤ H →
    let e := shearError S k ζ t H C
    |F.output (focus t (S.R*H))-envelope S k t (S.R*H)| ≤ e ∧
    2*s*S.spotMean k t H-e ≤ F.openBand 1 (t/S.R-H) (t/S.R+H) ∧
    2*s*S.spotMean k t H-e ≤ F.escape

variable {S : Cell} {F : Flux S} {k θ ζ t H C e s : ℝ}

theorem resolution_one (C e : ℝ) : 1 ≤ resolutionCost C e :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem resolution_pos (C e : ℝ) : 0 < resolutionCost C e :=
  zero_lt_one.trans_le (resolution_one _ _)

theorem resolution_small (hz : 0 ≤ ζ) (hp : 0 < H) (_hc : 0 < C) (he : 0 < e)
    (hh : resolutionCost C e*(S.a+S.R*ζ) ≤ H) :
    C*(S.a+S.R*ζ) ≤ H ∧ C*shearScale S ζ H ≤ e := by
  have hr : C ≤ resolutionCost C e := (le_max_right _ _).trans (le_max_left _ _)
  have hl := add_nonneg S.layer.le (mul_nonneg S.span.le hz)
  have hm := scale_small hz hp (resolution_one _ _) hh
  have hu : 2*C/e ≤ resolutionCost C e := le_max_right _ _
  have hv := (mul_le_mul_of_nonneg_right hu (scale_nonneg S hz hp)).trans hm
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hv
  exact ⟨(mul_le_mul_of_nonneg_right hr hl).trans hh,by linarith only [hv]⟩

theorem shadow.resolve (h : shadow F k ζ s C) (hz : 0 ≤ ζ) (hc : 0 < C) (he : 0 < e)
    (ht : |t| ≤ S.R*S.Q) (hp : 0 < H) (hH : H ≤ 2*S.Q)
    (hh : resolutionCost C e*(S.a+S.R*ζ) ≤ H) :
    let b := e*envelope S k t (S.R*H)
    |F.output (focus t (S.R*H))-envelope S k t (S.R*H)| ≤ b ∧
    2*s*S.spotMean k t H-b ≤ F.openBand 1 (t/S.R-H) (t/S.R+H) ∧
    2*s*S.spotMean k t H-b ≤ F.escape := by
  obtain ⟨h₁,h₂⟩ := resolution_small hz hp hc he hh
  have hm : shearError S k ζ t H C ≤ e*envelope S k t (S.R*H) :=
    mul_le_mul_of_nonneg_right h₂ (envelope_range _ _ _ _).1
  obtain ⟨hu,hv,hw⟩ := h t H ht hp hH h₁
  exact ⟨hu.trans hm,(sub_le_sub_left hm _).trans hv,(sub_le_sub_left hm _).trans hw⟩

theorem wide_spot (ha : admissible S k θ) : S.spotMean k 0 (2*S.Q) = 1 := by
  let f (x : ℝ) := spot S.R 1 0 (2*S.Q) (sampleLabel S k x)
  have hc : Continuous f := (spot_smooth _ _ _ _).continuous.comp (label_continuous S k)
  refine (S.incident_congr hc (continuous_const (y := 1)) ?_).trans (S.incident_const 1)
  intro x hx
  have hp := S.depth
  obtain ⟨h₀,h₁⟩ := ha.2.2.2 x hx
  refine spot_full S.span (Or.inl rfl) (by positivity) ?_
  rw [sub_zero,show S.R*(2*S.Q)/2 = S.R*S.Q by ring]
  exact label_span h₀ h₁

theorem shadow.reserve (h : shadow F k ζ s C) (ha : admissible S k θ)
    (hz : 0 ≤ ζ) (hc : 0 < C) (hs : 0 < s) (hh : resolutionCost C s*(S.a+S.R*ζ) ≤ S.Q) :
    s ≤ F.observed 0 ∧ s ≤ F.escape := by
  have hp := S.depth
  have hl : |(0 : ℝ)| ≤ S.R*S.Q := by rw [abs_zero]; exact (mul_pos S.span S.depth).le
  obtain ⟨_,hx,hy⟩ := h.resolve hz hc hs hl (by positivity : 0 < 2*S.Q) le_rfl
    (by linarith only [hh,hp])
  rw [wide_spot ha,mul_one] at hx hy
  have he := mul_le_of_le_one_right hs.le (envelope_range S k 0 (S.R*(2*S.Q))).2
  have hb : ∀ a b, F.openBand 1 a b ≤ F.observed 0 := by
    intro a b
    simp only [Flux.openBand,oriented,ite_true,Flux.observed]
    exact (measureReal_mono (subset_univ _)).trans (le_add_of_nonneg_right (load_nonneg _))
  exact ⟨le_trans (by linarith only [he]) (hx.trans (hb _ _)),by linarith only [he,hy]⟩

end Island

end Fusion.Transport
