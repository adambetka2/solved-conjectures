module

public import Fusion.Geometry.PlateCapture

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem DriveRange.valid.nonneg (hd : d.valid) : 0 ≤ d.net :=
  add_nonneg (abs_nonneg _) hd.2.2.2

theorem DriveRange.valid.nominal (hd : d.valid) (c : Cell) (k θ : ℝ) :
    d.fits k θ (swirl c k θ d.e d.β d.ω) :=
  fun _ => ⟨_,_,by simpa using hd.2.2.1,by simpa using hd.2.2.2,rfl⟩

theorem net_bound (hw : |w-d.ω| ≤ d.ζ) : |w| ≤ d.net :=
  by have h := (le_abs_self _).trans ((abs_abs_sub_abs_le w d.ω).trans hw)
     unfold DriveRange.net
     linarith only [h]

theorem DriveRange.fits.transverse (hv : d.fits k θ v) (ha : admissible c k θ)
    (hd : d.valid) : Island.transverse v d.net := by
  refine ⟨hd.nonneg,fun z => ?_⟩
  obtain ⟨b,w,_,hw,hv⟩ := hv z
  have ht := (swirl_transverse ha hd.1 b (net_bound hw)).2 z
  simpa only [across,hv] using ht

theorem DriveRange.fits.speed (hv : d.fits k θ v) (ha : admissible c k θ)
    (hd : d.valid) : limited v (d.β+d.ν+d.net) := by
  have hβ := hd.2.1
  have hν := hd.2.2.1
  have hn := hd.nonneg
  refine ⟨by positivity,fun z => ?_⟩
  obtain ⟨b,w,hb,hw,hv⟩ := hv z
  have hh : |b| ≤ d.β+d.ν := by
    have h := (le_abs_self _).trans ((abs_abs_sub_abs_le b d.β).trans hb)
    rw [abs_of_nonneg hβ] at h
    linarith only [h]
  have he : |b|+|w| ≤ d.β+d.ν+d.net := add_le_add hh (net_bound hw)
  have hb' : (v z).1^2+(v z).2^2 ≤ (|b|+|w|)^2*(z.1.val^2+z.2.val^2) := by
    rw [hv]
    rcases le_total 0 b with hg | hg
    · rw [abs_of_nonneg hg]
      exact (swirl_limited ha hd.1 hg w).2 z
    have hh : swirl c k θ d.e b w z = swirl c k θ (-d.e) (-b) (-w) z := by
      rw [swirl_form,swirl_form]
      congr 1 <;> ring
    rw [hh,abs_of_nonpos hg,← abs_neg w]
    exact (swirl_limited ha (by rw [abs_neg,hd.1]) (neg_nonneg.mpr hg) (-w)).2 z
  exact hb'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2)
    (by positivity))


end Fusion.Geometry.Flight
