module

public import Fusion.Transport.StreamScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K d : ℝ} {f : ℝ → ℝ} {v : Flow S}

theorem Rapid.loss (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (t : ℝ) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (marked (stream S e) (kernel t d)) z ≤
      -(β*gainFloor S.R S.Q Θ)*density t d z := by
  obtain ⟨he,hb,ho,_⟩ := ht
  have hw := (kernel_pos t d (z.1.val*z.2.val)).le
  have he' := (le_abs_self _).trans (p.mark_rate (swirl_transverse p.valid he β ho) he t z)
  have hc := mul_le_mul_of_nonneg_right (stream_bound p.valid p.ceiling p.layer he hb ω z) hw
  have hh := mul_le_mul_of_nonneg_right p.estimate (density_pos t d z)
  unfold density at he' hh ⊢
  linarith only [he',hc,hh]

theorem Rapid.heat (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (t : ℝ) :
    β*gainFloor S.R S.Q Θ*localHeat F t d ≤ 2*S.diameterSq*envelope S k t d := by
  let u := marked (stream S e) (kernel t d)
  have hu : ContDiff ℝ 2 u := marked_smooth (stream_regular S e) (kernel_smooth t d)
  have hs := ht.2.2.2
  obtain ⟨hi,he⟩ := hs u hu
  have ho := F.output_compare (continuous_const (y := 0)) hu.continuous fun x y hx hy =>
    mul_nonneg (stream_range ht.1 hx hy).1 (kernel_pos _ _ _).le
  rw [F.moving_const hs,he] at ho
  have h₁ : bentInput S k (fun x y => u (x,y)) ≤ 2*S.diameterSq * envelope S k t d := by
    let g (x : ℝ) := kernel t d (sampleLabel S k x)
    have hg : Continuous g := (kernel_smooth _ _).continuous.comp (label_continuous S k)
    change _ ≤ 2*S.diameterSq * S.incident g
    rw [← S.incident_scale]
    refine S.incident_compare (hu.continuous.comp (S.bent_continuous k))
      ((continuous_const (y := 2*S.diameterSq)).mul hg) ?_
    intro x hx
    obtain ⟨hl,hr⟩ := p.valid.2.2.2 x hx
    exact mul_le_mul_of_nonneg_right (stream_range ht.1 hl hr).2 (kernel_pos _ _ _).le
  have h₂ := integral_mono hi ((density_integrable F t d).const_mul _) (p.loss ht t)
  rw [integral_const_mul] at h₂
  change _ ≤ -(β*gainFloor S.R S.Q Θ)*localHeat F t d at h₂
  linarith only [ho,h₁,h₂]

theorem Rapid.localize (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (t : ℝ) :
    (84*(K^2+Ω*d)/d^2)*localHeat F t d ≤ envelope S k t d := by
  have hh : 0 ≤ localHeat F t d := integral_nonneg (density_pos t d)
  have hu := (mul_le_mul_of_nonneg_right p.margin hh).trans (p.heat ht t)
  rw [mul_assoc] at hu
  exact le_of_mul_le_mul_left hu (mul_pos (by norm_num) (size_pos S))

theorem Rapid.lift (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (t : ℝ) :
    F.output (focus t d) ≤ 2*envelope S k t d := by
  obtain ⟨hi,ho⟩ := ht.2.2.2 (carried (Island.kernel t d)) (carried_smooth (kernel_smooth _ _))
  have hs := swirl_transverse p.valid ht.1 β ht.2.2.1
  have hd := p.width
  have he (z : Rect S) : moving k θ (swirl S k θ e β ω) (carried (Island.kernel t d)) z ≤
      (84*(K^2+Ω*d)/d^2)*density t d z := by
    refine (le_abs_self _).trans (p.carried_rate hs (kernel_smooth _ _) z ?_ ?_)
    · refine (kernel_rates hd t _).1.trans (div_le_div_of_nonneg_right ?_ hd.le)
      linarith only [kernel_pos t d (z.1.val*z.2.val)]
    · refine (kernel_rates hd t _).2.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg d))
      linarith only [kernel_pos t d (z.1.val*z.2.val)]
  have hm := integral_mono hi ((density_integrable F t d).const_mul _) he
  rw [integral_const_mul] at hm
  change F.output (focus t d) = envelope S k t d + _ at ho
  rw [ho,two_mul]
  exact add_le_add le_rfl (hm.trans (p.localize ht t))

theorem Rapid.band (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (a b : ℝ) (hf : ContDiff ℝ 2 f)
    (h₁ : ∀ t, |deriv f t| ≤ 8*(kernel a d t+kernel b d t)/d)
    (h₂ : ∀ t, |deriv (deriv f) t| ≤ 76*(kernel a d t+kernel b d t)/d^2) :
    |F.output (carried f)-bentInput S k (fun x y => f (x*y))| ≤
      envelope S k a d+envelope S k b d := by
  obtain ⟨hi,ho⟩ := ht.2.2.2 (carried f) (carried_smooth hf)
  have hs := swirl_transverse p.valid ht.1 β ht.2.2.1
  have he (z : Rect S) : |moving k θ (swirl S k θ e β ω) (carried f) z| ≤
      (84*(K^2+Ω*d)/d^2)*(density a d z+density b d z) := by
    unfold density
    rw [← mul_add]
    exact p.carried_rate hs hf z (h₁ _) (h₂ _)
  change F.output (carried f) = bentInput S k (fun x y => f (x*y)) + _ at ho
  rw [ho,add_sub_cancel_left]
  have ha := density_integrable F a d
  have hb := density_integrable F b d
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs ((ha.add hb).const_mul _) he).trans ?_)
  simp only [integral_const_mul,Pi.add_apply,integral_add ha hb]
  rw [mul_add]
  exact add_le_add (p.localize ht a) (p.localize ht b)

end Island

end Fusion.Transport
