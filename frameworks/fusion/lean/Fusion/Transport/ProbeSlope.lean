module

public import Fusion.Transport.RateShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology CellTest

variable {S : Cell} {F : Flux S} {k θ A b c L U h w r : ℝ} {v : Flow S}

theorem Island.dispersion_strict (ha : 0 < A) (hh : 0 < h) :
    dispersion A h < A*h/2 := by
  let f (z : ℝ) := (exp z-1)/(exp z+1)
  let g (z : ℝ) := 2*exp z/(exp z+1)^2
  have he (z : ℝ) : HasDerivAt f (g z) z := by
    refine (((Real.hasDerivAt_exp z).sub_const 1).div
      ((Real.hasDerivAt_exp z).add_const 1) (by positivity)).congr_deriv ?_
    unfold g
    ring
  have ht := mul_pos ha hh
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (he z).continuousAt
  obtain ⟨z,hz,he'⟩ := exists_hasDerivAt_eq_slope f g ht hc.continuousOn (fun t _ => he t)
  have hl : g z < 1/2 := by
    unfold g
    rw [div_lt_iff₀ (by positivity)]
    linarith only [sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hz.1))]
  have h₀ : f 0 = 0 := by simp [f]
  rw [h₀,sub_zero,sub_zero] at he'
  rw [he',div_lt_iff₀ ht] at hl
  change f (A*h) < _
  linarith only [hl]

theorem Island.dispersion_small (ha : 0 < A) (hw : 0 ≤ w) (hh : 0 < h)
    (ht : A*w ≤ 2) :
    0 < h-w*dispersion A h ∧ (1-A*w/2)*h ≤ h-w*dispersion A h := by
  have he := dispersion_strict ha hh
  have hh' := mul_le_mul_of_nonneg_left he.le hw
  refine ⟨?_,by linarith only [hh']⟩
  rcases hw.eq_or_lt with h₀|h₀
  · rwa [← h₀,zero_mul,sub_zero]
  linarith only [mul_lt_mul_of_pos_left he h₀,mul_le_mul_of_nonneg_right ht hh.le]

theorem Flux.rate_anchor (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hf : 0 < F.weighted) (hr : F.deltaProbe k r = 0) : F.spatialRate k v r = r := by
  have hz := mul_pos (exp_pos (-(S.R*S.Q*|r|))) (Flux.mass_pos ha hf r)
  rw [Flux.rate_law ha hs hf r] at hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hz.ne')

theorem Flux.scaled_mass (ha : Island.admissible S k θ) (F : Flux S) (b : ℝ) :
    exp (-(2*(S.R*S.Q)*|b|))*F.tiltMass k 0 ≤
      exp (-(S.R*S.Q*|b|))*F.tiltMass k b ∧
    exp (-(S.R*S.Q*|b|))*F.tiltMass k b ≤ F.tiltMass k 0 := by
  obtain ⟨hl,hu⟩ := F.mass_interval ha b
  have he := exp_pos (-(S.R*S.Q*|b|))
  constructor
  · have hh := mul_le_mul_of_nonneg_left hl he.le
    rw [← mul_assoc,← exp_add,show -(S.R*S.Q*|b|)+-(S.R*S.Q*|b|) = -(2*(S.R*S.Q)*|b|) by ring] at hh
    exact hh
  have hh := mul_le_mul_of_nonneg_left hu he.le
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul] at hh
  exact hh

theorem Flux.delta_step (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : sector k v L U) (hf : 0 < F.weighted) (ht : S.R*S.Q*(U-L) ≤ 2)
    (hr : F.deltaProbe k r = 0) (hb : b ≠ r) :
    let A := S.R*S.Q
    let w := U-L
    let h := |b-r|
    0 < h-w*dispersion A h ∧ (b < r → 0 < F.deltaProbe k b) ∧ (r < b → F.deltaProbe k b < 0) ∧
      exp (-(2*A*|b|))*F.tiltMass k 0*(h-w*dispersion A h) ≤ |F.deltaProbe k b| ∧
      |F.deltaProbe k b| ≤ F.tiltMass k 0*(h+w*dispersion A h) := by
  intro A w h
  have hh : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hb)
  have hm := (dispersion_small (mul_pos S.span S.depth) (sub_nonneg.mpr hv.1) hh ht).1
  have hc := Flux.rate_distance ha hs hv hf b r
  rw [Flux.rate_anchor ha hs hf hr] at hc
  change |F.spatialRate k v b-r| ≤ w*dispersion A h at hc
  have hu := abs_le.mp hc
  have hp := mul_pos (exp_pos (-(A*|b|))) (Flux.mass_pos ha hf b)
  have ht' : h-w*dispersion A h ≤ |F.spatialRate k v b-b| := by
    have hh' := abs_sub_le b (F.spatialRate k v b) r
    rw [abs_sub_comm b (F.spatialRate k v b)] at hh'
    unfold h
    linarith only [hh',hc]
  have hl : |F.spatialRate k v b-b| ≤ h+w*dispersion A h := by
    have hh' := abs_sub_le (F.spatialRate k v b) r b
    rw [abs_sub_comm r b] at hh'
    unfold h
    linarith only [hh',hc]
  rw [Flux.rate_law ha hs hf b,abs_mul,abs_of_pos hp]
  obtain ⟨hl',hu'⟩ := Flux.scaled_mass ha F b
  refine ⟨hm,?_,?_,mul_le_mul hl' ht' hm.le hp.le,mul_le_mul hu' hl (abs_nonneg _)
    (Flux.mass_pos ha hf 0).le⟩
  · intro hbr
    have he : h = r-b := by rw [show h = |b-r| from rfl,abs_of_neg (sub_neg.mpr hbr)]; ring
    exact mul_pos hp (by linarith only [hu.1,he,hm])
  intro hbr
  have he : h = b-r := abs_of_pos (sub_pos.mpr hbr)
  exact mul_neg_of_pos_of_neg hp (by linarith only [hu.2,he,hm])

end Fusion.Transport
