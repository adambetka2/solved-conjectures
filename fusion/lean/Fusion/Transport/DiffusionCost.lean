module

public import Fusion.Transport.CollectorTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest LabelTest

variable {S : Cell} {F : Flux S} {K : Coefficients S} {ρ θ x y σ P J : ℝ}

def budget (K : Coefficients S) (ρ P J : ℝ) (z : Rect S) : ℝ :=
  P * (S.a / ρ)^2 * (z.1.val^2 + z.2.val^2) + J * (S.R + S.Q) * K.V / ρ

def penalty (F : Flux S) (K : Coefficients S) (θ ρ P J : ℝ) : ℝ :=
  P * F.radial θ K.V * (S.a / ρ)^2 + J * (S.R+S.Q) * K.V * load F.heat / ρ

theorem ratio_nonneg {D : ℝ} (hd : 1 ≤ D) :
    0 ≤ secondRatio D ∧ 0 ≤ firstRatio D := by
  have hd' := zero_lt_one.trans_le hd
  unfold secondRatio secondWeight firstRatio firstWeight
  constructor <;> positivity

private theorem drift_part {b v R X : ℝ} (hρ : 0 < ρ) (hj : 0 ≤ J) (hv : |v| ≤ K.V)
    (hx : |X| ≤ R) (hb : ρ * |b| ≤ J * |X|) : |v * b| ≤ J * R * K.V / ρ := by
  rw [le_div_iff₀ hρ, abs_mul]
  calc
    _ = |v| * (ρ * |b|) := by ring
    _ ≤ K.V * (J * R) := mul_le_mul hv (hb.trans (mul_le_mul_of_nonneg_left hx hj))
      (by positivity) K.speed
    _ = _ := by ring

theorem budget_bound (K : Coefficients S) (hρ : 0 < ρ) (hj : 0 ≤ J) (z : Rect S)
    {l b c : ℝ} (hl : ρ^2 * |l| ≤ P * (z.1.val^2+z.2.val^2))
    (hb : ρ * |b| ≤ J * |z.2.val|) (hc : ρ * |c| ≤ J * |z.1.val|) :
    |S.a^2 * l + K.driftX z * b + K.driftY z * c| ≤ budget K ρ P J z := by
  have hp := drift_part hρ hj (K.range z).2.2.2.1 (abs_le.mpr z.2.property) hb
  have hq := drift_part hρ hj (K.range z).2.2.2.2 (abs_le.mpr z.1.property) hc
  have ht : |S.a^2 * l| ≤ P * (S.a / ρ)^2 * (z.1.val^2+z.2.val^2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg S.a)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ht hp)) hq).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

theorem integrated (hθ : 0 ≤ θ) (hk : K.guided θ) (hs : F.steady K) (hp : 0 ≤ P)
    {u : Test} {m : Rect S → ℝ} (hm : F.Tests u m) (hb : ∀ z, |m z| ≤ budget K ρ P J z) :
    |F.net u| ≤ penalty F K θ ρ P J := by
  have hi := F.weighted_integrable.const_mul (P * (S.a / ρ)^2)
  have hc : Integrable (fun _ : Rect S => J * (S.R+S.Q)*K.V/ρ)
      (F.heat : Measure (Rect S)) := integrable_const _
  rw [hm.law]
  refine abs_integral_le_integral_abs.trans ((integral_mono hm.int.abs (hi.add hc) hb).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hi hc, integral_const_mul, integral_const, smul_eq_mul, ← load, ← Flux.weighted]
  unfold penalty
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (Flux.radial_bound hθ hk hs)
    (show 0 ≤ P * (S.a / ρ)^2 by positivity)) _).trans (le_of_eq (by ring))

theorem share_error (hθ : 0 ≤ θ) (hk : K.guided θ) (hs : F.steady K)
    (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) (hb : branch σ) :
    |F.net (carriedShare S θ ρ σ)| ≤
      penalty F K θ ρ (secondRatio (S.factor θ)) (firstRatio (S.factor θ)) := by
  obtain ⟨hp,hj⟩ := ratio_nonneg (S.factor_one hθ)
  refine integrated hθ hk hs hp (carried_test hs hθ hρ σ) ?_
  intro z
  rcases lt_or_ge |pinch (S.R*S.Q) (z.1.val*z.2.val)| (ρ/4) with h | h
  · rw [quiet_generate K θ σ hρ z h, abs_zero]
    have := S.span
    have := S.depth
    have := K.speed
    unfold budget
    positivity
  obtain ⟨hx,hy,hl⟩ := ratio_rates S hθ hρ hr (abs_le.mpr z.1.property) (abs_le.mpr z.2.property) h
  rw [active_generate hk hθ hρ hb z h, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (flag_bound _ _)).trans (budget_bound K hρ hj z hl hx hy)

def carriedCut (S : Cell) (ρ : ℝ) : Test :=
  carried (cutoff (S.R * S.Q) ρ) (fun _ => 1) (fun _ => 1)

theorem cut_value (S : Cell) (ρ x y : ℝ) :
    carriedCut S ρ (x,y) = cutoff (S.R*S.Q) ρ (x*y) := by simp [carriedCut, carried]

theorem cut_continuous (S : Cell) (ρ : ℝ) : Continuous (carriedCut S ρ) :=
  (((cutoff_smooth _ _).continuous.comp (continuous_fst.mul continuous_snd)).mul
    (continuous_const.mul continuous_const))

theorem cut_error (hθ : 0 ≤ θ) (hk : K.guided θ) (hs : F.steady K)
    (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) :
    |F.net (carriedCut S ρ)| ≤ penalty F K θ ρ 2016 32 := by
  refine integrated hθ hk hs (by norm_num : (0:ℝ) ≤ 2016)
    (weighted_product (f := fun _ => 1) (g := fun _ => 1) hs
      contDiff_const contDiff_const (cutoff_smooth (S.R*S.Q) ρ)) ?_
  intro z
  obtain ⟨hp,hq⟩ := cutoff_rates hρ hr (label_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))
  let p := cutoff (S.R*S.Q) ρ
  let t := z.1.val*z.2.val
  have hx (x : ℝ) : ρ * |deriv p t * x| ≤ 32 * |x| := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg x)
  have hl : ρ^2 * |deriv (deriv p) t * (z.1.val^2+z.2.val^2)| ≤ 2016*(z.1.val^2+z.2.val^2) := by
    rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg z.1.val) (sq_nonneg z.2.val)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have he := budget_bound K hρ (by norm_num : (0:ℝ) ≤ 32) z hl (hx _) (hx _)
  refine le_trans (le_of_eq ?_) he
  congr 1
  simp [mix, Coefficients.operate, projected, slopeCost, curvature, p, t]
  ring

end Gate

end Fusion.Transport
