module

public import Fusion.Transport.CrossingOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry

theorem crossing_unit (k θ Q x y : ℝ) :
    curvedCrossing k θ Q x y =
      (log Q - log y) * ∫ t in (0:ℝ)..1,
      lineWeight k θ (x * exp (-(t * (log Q - log y)))) (y * exp (t * (log Q - log y))) := by
  simpa only [curvedCrossing,smul_eq_mul,zero_mul,one_mul] using
    (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun t => lineWeight k θ (x*exp (-t)) (y*exp t)) (log Q-log y)).symm

theorem crossing_measurable (k θ Q : ℝ) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => curvedCrossing k θ Q (f x) (g x)) := by
  have hm : Measurable (fun z : ℝ × ℝ => lineWeight k θ
      (f z.1 * exp (-(z.2 * (log Q - log (g z.1)))))
      (g z.1 * exp (z.2 * (log Q - log (g z.1))))) := by
    unfold lineWeight heightSq Geometry.normSq
    have hu : Measurable fun z : ℝ × ℝ => f z.1 := hf.comp measurable_fst
    have hv : Measurable fun z : ℝ × ℝ => g z.1 := hg.comp measurable_fst
    measurability
  simp only [crossing_unit, intervalIntegral.integral_of_le zero_le_one]
  exact (measurable_const.sub hg.log).mul
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 1))).measurable

namespace Cell

variable (S : Cell) {k θ : ℝ}

theorem bent_continuous (k : ℝ) :
    Continuous (fun x => (bentX k x (S.sourceY x),bentY k x (S.sourceY x))) := by
  have h := S.source_continuous
  unfold bentX bentY bend
  fun_prop

theorem curved_measurable (k θ σ : ℝ) :
    Measurable fun x => curvedShare k θ S.R S.Q σ
      (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x)) := by
  have hf : Measurable fun x => bentX k x (S.sourceY x) := (S.bent_continuous k).fst.measurable
  have hg : Measurable fun x => bentY k x (S.sourceY x) := (S.bent_continuous k).snd.measurable
  have hp := crossing_measurable k θ S.Q hf hg
  have hs : MeasurableSet {x : ℝ | σ = 0 ∨ 0 < σ*bentX k x (S.sourceY x)} := by
    by_cases hz : σ = 0
    · simp [hz]
    · simp only [hz, false_or]
      exact measurableSet_lt measurable_const (measurable_const.mul hf)
  have ht := continuous_abs.measurable.comp (hf.mul hg)
  unfold curvedShare
  exact Measurable.ite ((measurableSet_lt measurable_const ht).inter
    ((measurableSet_lt ht measurable_const).inter hs))
    (hp.div (hp.add (crossing_measurable k θ S.R hg hf))) measurable_const

theorem curved_at (ha : Island.admissible S k θ) (σ : ℝ) (hb : branch σ)
    (x : ℝ) (hx : |x - S.d| ≤ S.w+S.b) :
    0 ≤ curvedShare k θ S.R S.Q σ (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x)) ∧
    curvedShare k θ S.R S.Q σ (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x)) ≤ 1 := by
  obtain ⟨hl,hu⟩ := ha.2.2.2 x hx
  have he := (curved_odds k θ S.R S.Q _ _ S.span S.depth ha.1.le ha.2.1 ha.2.2.1 hl hu).2 σ hb
  exact ⟨he.1,he.2.1⟩

theorem curved_bounds (ha : Island.admissible S k θ) (σ : ℝ) (hb : branch σ) :
    0 ≤ S.curvedReference k θ σ ∧ S.curvedReference k θ σ ≤ 1 := by
  have hm := S.curved_measurable k θ σ
  have he := S.incident_order hm hm fun x hx =>
    let h := S.curved_at ha σ hb x hx
    ⟨h.1,le_rfl,h.2⟩
  unfold curvedReference bentInput
  exact ⟨he.1,he.2.2⟩

theorem curved_compare (ha : Island.admissible S k θ) (σ : ℝ) (hb : branch σ)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x-S.d| ≤ S.w+S.b →
      f x ≤ curvedShare k θ S.R S.Q σ (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x)) ∧
      curvedShare k θ S.R S.Q σ (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x)) ≤ g x) :
    S.incident f ≤ S.curvedReference k θ σ ∧ S.curvedReference k θ σ ≤ S.incident g := by
  unfold curvedReference bentInput
  exact S.incident_bracket (S.curved_measurable k θ σ) (S.curved_at ha σ hb) hf hg h

end Cell

end Fusion.Transport
