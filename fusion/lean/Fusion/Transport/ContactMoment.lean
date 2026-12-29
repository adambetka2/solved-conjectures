module

public import Fusion.Transport.ContactMarks
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Flux

open Island CellTest Set ProbabilityTheory

variable {S : Cell} {F G : Flux S} {k θ C : ℝ} {v w : Flow S} {f : Marks S}

def distribution (F : Flux S) (f : Marks S) : Measure ℝ :=
  (F.plus : Measure (Segment S.Q)).map f.1.1 + (F.minus : Measure (Segment S.Q)).map f.1.2 +
  (F.high : Measure (Segment S.R)).map f.2.1 + (F.low : Measure (Segment S.R)).map f.2.2

theorem distribution_int (F : Flux S) (f : Marks S) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂F.distribution f) =
      F.read (fun y => g (f.1.1 y)) (fun y => g (f.1.2 y))
        (fun x => g (f.2.1 x)) (fun x => g (f.2.2 x)) := by
  have hi {r : ℝ} (μ : FiniteMeasure (Segment r)) (u : Side r) :
      Integrable g ((μ : Measure (Segment r)).map u) :=
    (integrable_map_measure hg.aestronglyMeasurable u.continuous.aemeasurable).mpr
      ((hg.comp u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hl := hi F.plus f.1.1
  have hr := hi F.minus f.1.2
  have hu := hi F.high f.2.1
  have hd := hi F.low f.2.2
  rw [distribution,integral_add_measure ((hl.add_measure hr).add_measure hu) hd,
    integral_add_measure (hl.add_measure hr) hu,integral_add_measure hl hr,
    integral_map f.1.1.continuous.aemeasurable hg.aestronglyMeasurable,
    integral_map f.1.2.continuous.aemeasurable hg.aestronglyMeasurable,
    integral_map f.2.1.continuous.aemeasurable hg.aestronglyMeasurable,
    integral_map f.2.2.continuous.aemeasurable hg.aestronglyMeasurable,read]

theorem distribution_prob (hs : F.movingSteady k θ v) (f : Marks S) :
    IsProbabilityMeasure (F.distribution f) := by
  have he := F.distribution_int f (continuous_const (y := (1:ℝ)))
  rw [integral_const,smul_eq_mul,mul_one] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp (he.trans (F.score_const hs 1))⟩

theorem distribution_unit (F : Flux S) (hf : ‖f‖ ≤ 1) :
    ∀ᵐ x ∂F.distribution f, x ∈ Icc (-1:ℝ) 1 := by
  have he {r : ℝ} (μ : FiniteMeasure (Segment r)) (g : Side r) (hg : ‖g‖ ≤ ‖f‖) :
      ∀ᵐ x ∂(μ : Measure (Segment r)).map g, x ∈ Icc (-1:ℝ) 1 := by
    refine (ae_map_iff g.continuous.aemeasurable measurableSet_Icc).mpr (ae_of_all _ fun x => ?_)
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using
      ((g.norm_coe_le_norm x).trans hg).trans hf)
  simp only [distribution,ae_add_measure_iff]
  exact ⟨⟨⟨he _ _ ((norm_fst_le f.1).trans (norm_fst_le f)),
    he _ _ ((norm_snd_le f.1).trans (norm_fst_le f))⟩,
    he _ _ ((norm_fst_le f.2).trans (norm_snd_le f))⟩,
    he _ _ ((norm_snd_le f.2).trans (norm_snd_le f))⟩

theorem centered_charge (hs : F.movingSteady k θ v) (hf : ‖f‖ ≤ 1) (t : ℝ) :
    F.score (Marks.uniform S (-(t*F.score f))+t • f).exponential ≤ exp (t^2/2) := by
  let _ := F.distribution_prob hs f
  have he := (hasSubgaussianMGF_of_mem_Icc (X := fun x : ℝ => x)
    measurable_id.aemeasurable (F.distribution_unit hf)).mgf_le t
  have hm : (∫ x, x ∂F.distribution f) = F.score f := F.distribution_int f continuous_id
  rw [mgf,hm] at he
  have hj : (fun x => exp (t*(x-F.score f))) = fun x => exp (-(t*F.score f)+t*x) := by
    funext x
    congr 1
    ring
  rw [hj,F.distribution_int f (by fun_prop)] at he
  norm_num [Real.norm_eq_abs] at he
  exact he

theorem score_cost (hs : F.movingSteady k θ v) (hg : G.movingSteady k θ w)
    (hc : ∀ f : Marks S, exp (F.score f-C) ≤ G.score f.exponential)
    (hf : ‖f‖ ≤ 1) : (F.score f-G.score f)^2 ≤ 2*C := by
  let t := F.score f-G.score f
  have he := exp_le_exp.mp ((hc _).trans (G.centered_charge hg hf t))
  rw [F.score_add,F.score_const hs,F.score_scale] at he
  unfold t at he
  linarith only [he]

end Flux

end Fusion.Transport
