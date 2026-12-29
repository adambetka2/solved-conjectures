module

public import Fusion.Transport.LocalizedPower
public import Fusion.Geometry.Fringe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry Filter Topology

variable {S : Cell} {t d k h : ℝ}

theorem kernel_larger (hd : 0 < d) (t x : ℝ) :
    kernel t d x ≤ lowLabel (4*d) (x-t)+(1/8)*kernel t (4*d) x := by
  rcases le_total |x-t| (4*d) with h | h
  · rw [lowLabel_full (by positivity) h]
    exact (kernel_one _ _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (kernel_pos _ _ _).le))
  have hs : 4 ≤ |(x-t)/d| := by
    rw [abs_div,abs_of_pos hd]
    exact (le_div_iff₀ hd).mpr h
  have he := pow_le_pow_left₀ (by norm_num) hs 2
  rw [sq_abs] at he
  refine le_trans ?_ (le_add_of_nonneg_left (lowLabel_range _ _).1)
  unfold kernel
  rw [show (x-t)/(4*d) = ((x-t)/d)/4 by ring,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

def coreMass (S : Cell) (k t d : ℝ) : ℝ :=
  S.incident fun x => lowLabel (4*d) (sampleLabel S k x-t)

theorem core_continuous (S : Cell) (k t d : ℝ) :
    Continuous (fun x => lowLabel (4*d) (sampleLabel S k x-t)) :=
  (lowLabel_cont _).comp ((label_continuous _ _).sub continuous_const)

theorem envelope_step (S : Cell) (k t : ℝ) (hd : 0 < d) :
    envelope S k t d ≤ coreMass S k t d + (1/8)*envelope S k t (4*d) := by
  let f (z x : ℝ) := kernel t z (sampleLabel S k x)
  let g (x : ℝ) := lowLabel (4*d) (sampleLabel S k x-t)
  have hc (z : ℝ) : Continuous (f z) :=
    (kernel_smooth _ _).continuous.comp (label_continuous _ _)
  have hg : Continuous g := core_continuous S k t d
  change S.incident (f d) ≤ S.incident g+(1/8)*S.incident (f (4*d))
  have hj : Continuous (fun x => 1/8*f (4*d) x) := continuous_const.mul (hc (4*d))
  rw [← S.incident_scale,← S.incident_add hg hj]
  exact S.incident_compare (hc d) (hg.add hj)
    fun x _ => kernel_larger hd t (sampleLabel S k x)

theorem envelope_bound (S : Cell) (k t : ℝ) {P : ℝ → ℝ → Prop}
    (hu : ∀ a b, 0 < a → P a b → 0 ≤ b ∧ coreMass S k t a ≤ b ∧
      ∃ c, c ≤ 4*b ∧ P (4*a) c) (hd : 0 < d) (hp : P d h) : envelope S k t d ≤ 2*h := by
  have hi (n : ℕ) : ∀ a b, 0 < a → P a b → envelope S k t a ≤ 2*b+(1/8)^n := by
    induction n with
    | zero =>
      intro a b ha hb
      rw [pow_zero]
      exact (envelope_range _ _ _ _).2.trans
        (le_add_of_nonneg_left (mul_nonneg (by norm_num) (hu a b ha hb).1))
    | succ n ih =>
      intro a b ha hb
      obtain ⟨_,he,c,hc,hc'⟩ := hu a b ha hb
      rw [pow_succ]
      linarith only [envelope_step S k t ha,he,hc,ih _ c (by positivity) hc']
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
  simpa only [add_zero] using ge_of_tendsto (ht.const_add (2*h))
    (Eventually.of_forall fun n => hi n d h hd hp)

end Island

end Fusion.Transport
