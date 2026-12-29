module

public import Fusion.Transport.ResolvedFlow
public import Fusion.Transport.EdgeStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Geometry Set

variable {S : Cell} {F : Flux S} {k θ ζ t H C q s τ h z : ℝ}

def focusCost (C s q τ : ℝ) : ℝ := resolutionCost C (s*τ/(2048*q))

theorem focus_pos (C s q τ : ℝ) : 0 < focusCost C s q τ := resolution_pos _ _

theorem spot_mean_slab (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hp : 0 < H)
    (ht : |deriv (sampleLabel S k) z| ≤ √(S.R*H)/2) :
    S.incident (slab S (√(S.R*H)/4) z) ≤ S.spotMean k (sampleLabel S k z) H := by
  let f (x : ℝ) := spot S.R 1 (sampleLabel S k z) H (sampleLabel S k x)
  have hc : Continuous f := (spot_smooth _ _ _ _).continuous.comp (label_continuous S k)
  change S.incident (slab S (√(S.R*H)/4) z) ≤ S.incident f
  rw [← one_mul (S.incident (slab S (√(S.R*H)/4) z))]
  refine slab_compare (S := S) (z := z) (f := f) zero_lt_one (sqrt_pos_of_pos (mul_pos S.span hp)) hc
    (fun x _ => (spot_range S.R 1 (sampleLabel S k z) H (sampleLabel S k x)).1) ?_
  intro x _ hx
  exact (spot_full (σ := 1) S.span (Or.inl rfl) hp (root_span hk hm hu hp ht hx)).ge

theorem shadow.slab_bound (h₀ : shadow F k ζ s C) (ha : admissible S k θ)
    (hz : 0 ≤ ζ) (hc : 0 < C) (hs : 0 < s) (hτ : 0 < τ)
    (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ S.m*q^2)
    (hp : 0 < H) (hH : H ≤ S.Q) (hr : focusCost C s q τ*(S.a+S.R*ζ) ≤ H)
    (ht : |deriv (sampleLabel S k) z| ≤ √(S.R*H)/2) (hx : |z-S.d| ≤ S.w+S.b)
    (hh : 0 < h) (hw : coversWidth S (√(S.R*H)) h) :
    let y := sampleLabel S k z/S.R
    2*s*S.incident (slab S (√(S.R*H)/4) z)-s*τ*h/32 ≤ F.openBand 1 (y-H) (y+H) := by
  have he : |sampleLabel S k z| ≤ S.R*S.Q :=
    label_span (ha.2.2.2 z hx).1 (ha.2.2.2 z hx).2
  have hq₀ := zero_lt_one.trans_le hq
  have hδ : 0 < s*τ/(2048*q) := by positivity
  have hb := (h₀.resolve hz hc hδ he hp (by linarith only [hH,S.depth]) hr).2.1
  have hv := fold_envelope ha.1 hm hu hq hq' (sampleLabel S k z) (mul_pos S.span hp) hh hw
  have hi := mul_le_mul_of_nonneg_left (spot_mean_slab ha.1 hm hu hp ht)
    (show 0 ≤ 2*s by positivity)
  have hj : s*τ/(2048*q)*envelope S k (sampleLabel S k z) (S.R*H) ≤ s*τ*h/32 :=
    (mul_le_mul_of_nonneg_left hv hδ.le).trans_eq (by field_simp; ring)
  exact (sub_le_sub hi hj).trans hb

theorem shadow.tail_bound (h₀ : shadow F k ζ s C) (ha : admissible S k θ)
    (hz : 0 ≤ ζ) (hc : 0 < C) (hs : 0 < s) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ S.m*q^2)
    (hp : 0 < H) (hH : H ≤ S.Q) (hr : focusCost C s q τ*(S.a+S.R*ζ) ≤ H)
    (ht : |deriv (sampleLabel S k) z| ≤ √(S.R*H)/2) (hw : S.b ≤ S.w)
    (hw' : √(S.R*H) ≤ S.w)
    (hx : ∀ t ∈ Icc (1-τ) 1, |z-S.d| ≤ S.w+S.b*t^S.p) :
    let y := sampleLabel S k z/S.R
    s*τ/32*(√(S.R*H)/S.w) ≤ F.openBand 1 (y-H) (y+H) := by
  have he := hx 1 (right_mem_Icc.mpr (sub_le_self _ hτ.le))
  rw [one_pow,mul_one] at he
  have hj := sqrt_pos_of_pos (mul_pos S.span hp)
  have hk := S.width.trans_le hw
  have hv := div_pos hj hk
  have hi := tail_floor hw hj hw' hτ hτ' hx
  have hh : coversWidth S (√(S.R*H)) (√(S.R*H)/S.w) := Or.inl (by rw [mul_div_cancel₀ _ hk.ne'])
  refine le_trans ?_ (h₀.slab_bound ha hz hc hs hτ hm hu hq hq' hp hH hr ht he hv hh)
  linarith only [mul_le_mul_of_nonneg_left hi hs.le,show 0 ≤ s*τ*(√(S.R*H)/S.w) by positivity]

end Island

end Fusion.Transport
