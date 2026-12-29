module

public import Fusion.Transport.Aperture

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S}

theorem Coefficients.regular_of_normalized {g : ℝ} (hg : 0 < g) (hn : K.normalized g)
    (hv : K.V = 0) : K.regular := by
  have hw : K.weight = fun z => Geometry.weight g z.1 z.2 := funext fun z => (hn z).1
  have hh : K.variation = fun z => Geometry.variation g z.1 z.2 := funext fun z => (hn z).2
  have hx : K.driftX = fun _ => 0 := funext fun z =>
    abs_nonpos_iff.mp ((K.range z).2.2.2.1.trans hv.le)
  have hy : K.driftY = fun _ => 0 := funext fun z =>
    abs_nonpos_iff.mp ((K.range z).2.2.2.2.trans hv.le)
  unfold regular
  rw [hw, hh, hx, hy]
  have c := continuous_fst (X := Segment S.R) (Y := Segment S.Q)
  have d := continuous_snd (X := Segment S.R) (Y := Segment S.Q)
  have e := ((continuous_const (y := g ^ 2)).add (c.subtypeVal.pow 2)).add (d.subtypeVal.pow 2)
  have den (z : Rect S) : g ^ 2 + z.1.val ^ 2 + z.2.val ^ 2 ≠ 0 := by positivity
  have w := (continuous_const (y := g ^ 2)).div e den
  exact ⟨w, ((continuous_const.mul w).mul ((c.subtypeVal.pow 2).sub
    (d.subtypeVal.pow 2))).div e den, continuous_const, continuous_const⟩

namespace Cell

def litPair (p : ℕ) (b : ℝ) (f : ℝ → ℝ) (u t : ℝ) : ℝ :=
  (f (u + b * t ^ p) + f (u - b * t ^ p)) / 2

def fan (p : ℕ) (b : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, litPair p b f u t

variable {f g : ℝ → ℝ}

private theorem lit_continuous (p : ℕ) (b u : ℝ) (hf : Continuous f) :
    Continuous (litPair p b f u) :=
  ((hf.comp (continuous_const.add (continuous_const.mul (continuous_id.pow p)))).add
    (hf.comp (continuous_const.sub (continuous_const.mul (continuous_id.pow p))))).div_const 2

private theorem fan_continuous (p : ℕ) (b : ℝ) (hf : Continuous f) :
    Continuous (fan p b f) := by
  have h : Continuous (Function.uncurry (litPair p b f)) :=
    ((hf.comp (continuous_fst.add (continuous_const.mul (continuous_snd.pow p)))).add
      (hf.comp (continuous_fst.sub (continuous_const.mul (continuous_snd.pow p))))).div_const 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h 0 1

private theorem fan_add (p : ℕ) (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    fan p b (fun x => f x + g x) = fun u => fan p b f u + fan p b g u := by
  funext u
  unfold fan
  rw [← intervalIntegral.integral_add ((lit_continuous p b u hf).intervalIntegrable _ _)
    ((lit_continuous p b u hg).intervalIntegrable _ _)]
  congr 1
  ext t
  unfold litPair
  ring

private theorem fan_scale (p : ℕ) (b c : ℝ) :
    fan p b (fun x => c * f x) = fun u => c * fan p b f u := by
  funext u
  unfold fan
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  ext t
  unfold litPair
  ring

private theorem fan_lower (p : ℕ) {b l u : ℝ} (hb : 0 ≤ b) (hf : Continuous f)
    (h : ∀ x, |x - u| ≤ b → l ≤ f x) : l ≤ fan p b f u := by
  have he : l = ∫ _ in (0 : ℝ)..1, l := by simp
  rw [he]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((lit_continuous p b u hf).intervalIntegrable _ _) ?_
  intro t ht
  have hbt : b * t ^ p ≤ b := mul_le_of_le_one_right hb (pow_le_one₀ ht.1 ht.2)
  have hpos := mul_nonneg hb (pow_nonneg ht.1 p)
  unfold litPair
  linarith [h (u + b * t ^ p) (by rw [abs_le]; constructor <;> linarith),
    h (u - b * t ^ p) (by rw [abs_le]; constructor <;> linarith)]

variable (S : Cell)

theorem incident_fan (f : ℝ → ℝ) :
    S.incident f = fan 1 S.w (fan S.p S.b f) S.d := by
  simp only [incident, fan, spread, litPair, pow_one]

theorem incident_add (hf : Continuous f) (hg : Continuous g) :
    S.incident (fun x => f x + g x) = S.incident f + S.incident g := by
  rw [incident_fan, fan_add S.p S.b hf hg,
    fan_add 1 S.w (fan_continuous _ _ hf) (fan_continuous _ _ hg), incident_fan, incident_fan]

theorem incident_scale (c : ℝ) (f : ℝ → ℝ) :
    S.incident (fun x => c * f x) = c * S.incident f := by
  rw [incident_fan, fan_scale, fan_scale, incident_fan]

theorem incident_floor {l : ℝ} (hf : Continuous f)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → l ≤ f x) : l ≤ S.incident f := by
  rw [incident_fan]
  apply fan_lower 1 S.thickness (fan_continuous _ _ hf)
  intro u hu
  apply fan_lower _ S.width.le hf
  intro x hx
  exact h x ((abs_sub_le x u S.d).trans (by linarith))

theorem source_bounds {x : ℝ} (hx : |x - S.d| ≤ S.w + S.b) :
    |x| ≤ |S.d| + S.w + S.b ∧ |S.sourceY x| ≤ |S.c| + |S.m| * (S.w + S.b) := by
  have t := abs_sub_le x S.d 0
  rw [sub_zero, sub_zero] at t
  refine ⟨by linarith, (abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hx (abs_nonneg S.m)) _

theorem source_continuous : Continuous S.sourceY :=
  continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))

end Cell

end Fusion.Transport
