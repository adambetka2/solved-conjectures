module

public import Fusion.Transport.Resistance
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Set

namespace Cell

variable {f g : ℝ → ℝ} {a b d : ℝ} {p : ℕ}

private theorem measurable_pair (hf : Measurable f) :
    Measurable (Function.uncurry (litPair p b f)) :=
  ((hf.comp (measurable_fst.add (measurable_const.mul (measurable_snd.pow_const p)))).add
    (hf.comp (measurable_fst.sub (measurable_const.mul (measurable_snd.pow_const p))))).div_const 2

private theorem measurable_fan (hf : Measurable f) : Measurable (fan p b f) := by
  unfold fan
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact ((measurable_pair hf).stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

private theorem pair_on (p : ℕ) (hb : 0 ≤ b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |d + b * t ^ p - d| ≤ b ∧ |d - b * t ^ p - d| ≤ b := by
  have hp := mul_nonneg hb (pow_nonneg ht.1 p)
  have he := mul_le_of_le_one_right hb (pow_le_one₀ ht.1 ht.2 (n := p))
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

private theorem pair_range (p : ℕ) (hb : 0 ≤ b) (h : ∀ x, |x-d| ≤ b → 0 ≤ f x ∧ f x ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ litPair p b f d t ∧ litPair p b f d t ≤ 1 := by
  obtain ⟨hl,hr⟩ := pair_on (d := d) p hb ht
  unfold litPair
  constructor <;> linarith [h _ hl, h _ hr]

private theorem pair_int (p : ℕ) (hb : 0 ≤ b) (hf : Measurable f)
    (h : ∀ x, |x-d| ≤ b → 0 ≤ f x ∧ f x ≤ 1) :
    IntervalIntegrable (litPair p b f d) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  have hm : Measurable (litPair p b f d) :=
    (measurable_pair hf).comp (measurable_const.prodMk measurable_id)
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨hp, hq⟩ := pair_range p hb h ht
  rwa [Real.norm_eq_abs, abs_of_nonneg hp]

private theorem fan_order (p : ℕ) (hb : 0 ≤ b) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, |x-d| ≤ b → 0 ≤ f x ∧ f x ≤ g x ∧ g x ≤ 1) :
    0 ≤ fan p b f d ∧ fan p b f d ≤ fan p b g d ∧ fan p b g d ≤ 1 := by
  have h₁ (x : ℝ) (hx : |x-d| ≤ b) : 0 ≤ f x ∧ f x ≤ 1 :=
    ⟨(h x hx).1, (h x hx).2.1.trans (h x hx).2.2⟩
  have h₂ (x : ℝ) (hx : |x-d| ≤ b) : 0 ≤ g x ∧ g x ≤ 1 :=
    ⟨(h x hx).1.trans (h x hx).2.1, (h x hx).2.2⟩
  have hi := pair_int p hb hf h₁
  have hj := pair_int p hb hg h₂
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun _ ht => (pair_range p hb h₁ ht).1,
    intervalIntegral.integral_mono_on zero_le_one hi hj ?_, ?_⟩
  · intro t ht
    obtain ⟨hl,hr⟩ := pair_on (d := d) p hb ht
    unfold litPair
    linarith [(h _ hl).2.1,(h _ hr).2.1]
  · have hu := intervalIntegral.integral_mono_on zero_le_one hj intervalIntegrable_const
      (fun t ht => (pair_range p hb h₂ ht).2)
    simpa [fan] using hu

variable (S : Cell)

theorem incident_order (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → 0 ≤ f x ∧ f x ≤ g x ∧ g x ≤ 1) :
    0 ≤ S.incident f ∧ S.incident f ≤ S.incident g ∧ S.incident g ≤ 1 := by
  rw [incident_fan, incident_fan]
  apply fan_order 1 S.thickness (measurable_fan hf) (measurable_fan hg)
  intro x hx
  exact fan_order _ S.width.le hf hg fun t ht =>
    h t ((abs_sub_le t x S.d).trans (by linarith))

theorem incident_sub (hf : Continuous f) (hg : Continuous g) :
    S.incident (fun x => f x - g x) = S.incident f - S.incident g := by
  simp only [sub_eq_add_neg, ← neg_one_mul (g _)]
  rw [incident_add S hf (show Continuous (fun x => -1 * g x) from continuous_const.mul hg),
    incident_scale, neg_one_mul]

theorem incident_compare (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → f x ≤ g x) : S.incident f ≤ S.incident g := by
  have he := S.incident_floor (hg.sub hf) (fun x hx => sub_nonneg.mpr (h x hx))
  change 0 ≤ S.incident (fun x => g x - f x) at he
  rw [S.incident_sub hg hf] at he
  exact sub_nonneg.mp he

theorem incident_bracket {p : ℝ → ℝ} (hm : Measurable p)
    (hr : ∀ x, |x - S.d| ≤ S.w + S.b → 0 ≤ p x ∧ p x ≤ 1)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → f x ≤ p x ∧ p x ≤ g x) :
    S.incident f ≤ S.incident p ∧ S.incident p ≤ S.incident g := by
  have hu : Continuous (fun x => max 0 (f x)) := continuous_const.max hf
  have hv : Continuous (fun x => min 1 (g x)) := continuous_const.min hg
  have hl := S.incident_order hu.measurable hm fun x hx =>
    ⟨le_max_left _ _, max_le (hr x hx).1 (h x hx).1, (hr x hx).2⟩
  have hh := S.incident_order hm hv.measurable fun x hx =>
    ⟨(hr x hx).1, le_min (hr x hx).2 (h x hx).2, min_le_left _ _⟩
  exact ⟨(S.incident_compare hf hu (fun _ _ => le_max_right _ _)).trans hl.2.1,
    hh.2.1.trans (S.incident_compare hv hg (fun _ _ => min_le_right _ _))⟩

theorem incident_congr (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → f x = g x) : S.incident f = S.incident g :=
  le_antisymm (S.incident_compare hf hg fun x hx => (h x hx).le)
    (S.incident_compare hg hf fun x hx => (h x hx).ge)

theorem in_cell {x : ℝ} (hx : |x - S.d| ≤ S.w + S.b) :
    |x| ≤ S.R ∧ |S.sourceY x| ≤ S.Q :=
  ⟨(S.source_bounds hx).1.trans S.insideX, (S.source_bounds hx).2.trans S.insideY⟩

end Cell

end Fusion.Transport
