module

public import Fusion.Transport.JitterIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Set

variable {S : Cell} {r z u t τ δ : ℝ}

theorem jitter_floor (hw : 0 < S.w) (hr : 0 < r) (hm : r ≤ S.w) (hu : |u-z| ≤ S.w) :
    r/S.w/4 ≤ jitter (slab S (r/4) z) S.w u := by
  let h := r/S.w/4
  let v := (z-u)/S.w
  let a := min v (1-h)
  have hc : Continuous (fun t => slab S (r/4) z (u+S.w*t)) :=
    (slab_continuous _ _ _).comp (continuous_const.add (continuous_const.mul continuous_id))
  have hh : 0 ≤ h := by unfold h; positivity
  have hh' : h ≤ 1 := by unfold h; linarith [(div_le_one hw).mpr hm]
  have hv : -1 ≤ v ∧ v ≤ 1 := by
    unfold v
    rw [le_div_iff₀ hw,div_le_iff₀ hw]
    rw [abs_le] at hu
    constructor <;> linarith
  have ha : -1 ≤ a := le_min hv.1 (by linarith)
  have hb : a+h ≤ 1 := by linarith [show a ≤ 1-h from min_le_right _ _]
  have hl : a ≤ v := min_le_left _ _
  have hu' : v ≤ a+h := by
    rw [← sub_le_iff_le_add]
    exact le_min (sub_le_self _ hh) (by linarith)
  have he : (∫ t in a..a+h, slab S (r/4) z (u+S.w*t)) = h := by
    refine (intervalIntegral.integral_congr (g := fun _ => 1) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le (le_add_of_nonneg_right hh)] at ht
    have h₁ := mul_le_mul_of_nonneg_left (show v-h ≤ t by linarith [ht.1]) hw.le
    have h₂ := mul_le_mul_of_nonneg_left (show t ≤ v+h by linarith [ht.2]) hw.le
    have h₃ : S.w*v = z-u := by unfold v; field_simp
    have h₄ : S.w*h = r/4 := by unfold h; field_simp
    exact slab_one S (by positivity) (Or.inl (abs_le.mpr
      ⟨by linarith only [h₁,h₃,h₄],by linarith only [h₂,h₃,h₄]⟩))
  exact he.ge.trans (intervalIntegral.integral_mono_interval ha (le_add_of_nonneg_right hh) hb
    (Filter.Eventually.of_forall fun _ => (lowLabel_range _ _).1) (hc.intervalIntegrable _ _))

theorem arms_floor (hw : S.b ≤ S.w) (hr : 0 < r) (hm : r ≤ S.w) (ht : t ∈ Icc 0 1)
    (hu : |z-S.d| ≤ S.w+S.b*t^S.p) :
    r/S.w/16 ≤ arms S (slab S (r/4) z) t := by
  have hw' := S.width.trans_le hw
  have ha := mul_le_of_le_one_right S.width.le (pow_le_one₀ ht.1 ht.2 (n := S.p))
  have hn : ∀ x, 0 ≤ slab S (r/4) z x := fun _ => (lowLabel_range _ _).1
  rw [abs_le] at hu
  unfold arms
  rcases le_total S.d z with h | h
  · have he := jitter_floor hw' hr hm (show |S.d+S.b*t^S.p-z| ≤ S.w from
      abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [he,jitter_nonneg S.w (S.d-S.b*t^S.p) hn]
  · have he := jitter_floor hw' hr hm (show |S.d-S.b*t^S.p-z| ≤ S.w from
      abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [he,jitter_nonneg S.w (S.d+S.b*t^S.p) hn]

theorem tail_floor (hw : S.b ≤ S.w) (hr : 0 < r) (hm : r ≤ S.w)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (he : ∀ t ∈ Icc (1-τ) 1, |z-S.d| ≤ S.w+S.b*t^S.p) :
    τ*(r/S.w)/16 ≤ S.incident (slab S (r/4) z) := by
  have hf := slab_continuous S (r/4) z
  have hc := arms_continuous S hf
  have hl : 0 ≤ 1-τ := by linarith
  have hh : 1-τ ≤ 1 := by linarith
  rw [incident_arms S hf]
  have hn : ∀ x, 0 ≤ slab S (r/4) z x := fun _ => (lowLabel_range _ _).1
  refine le_trans ?_ (intervalIntegral.integral_mono_interval hl hh le_rfl
    (Filter.Eventually.of_forall fun _ => arms_nonneg S hn _) (hc.intervalIntegrable _ _))
  have hi := intervalIntegral.integral_mono_on (μ := volume) hh intervalIntegrable_const
    (hc.intervalIntegrable _ _) fun t ht => arms_floor hw hr hm ⟨hl.trans ht.1,ht.2⟩ (he t ht)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  exact le_trans (le_of_eq (by ring)) hi

end Island

end Fusion.Transport
