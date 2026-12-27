module

public import SquareGap.Range.RadialComparison

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {U : X → SU2} {w : X → ℝ}

lemma exp_int {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun n : ℕ => ∫ p, f p * (g p ^ n / n.factorial) ∂μ)
      (∫ p, f p * Real.exp (g p) ∂μ) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply hasSum_integral_of_dominated_convergence (fun n _ => B * (C ^ n / n.factorial))
  · intro n
    exact (hf.mul ((hg.pow n).div_const _)).aestronglyMeasurable
  · intro n
    filter_upwards with p
    have d := hC p (Set.mem_univ _)
    rw [norm_mul, norm_div, norm_pow, Real.norm_natCast]
    exact mul_le_mul (hB p (Set.mem_univ _)) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) d _) (by positivity)) (by positivity)
      ((norm_nonneg _).trans (hB p (Set.mem_univ _)))
  · exact ae_of_all _ fun _ => ((NormedSpace.expSeries_div_hasSum_exp C).mul_left B).summable
  · exact integrable_const _
  · filter_upwards with p
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (g p)).mul_left (f p)

def Positive (μ : Measure X) (K : X × X → ℝ) : Prop :=
  ∀ w : X → ℝ, Continuous w → 0 ≤ ∫ p, w p.1 * w p.2 * K p ∂μ.prod μ

variable {K : X × X → ℝ}

omit [OpensMeasurableSpace X] in
lemma unit_pos : Positive μ (fun _ => 1) := by
  intro w _
  simp only [mul_one,integral_prod_mul]
  exact mul_self_nonneg _

omit [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
lemma Positive.sq (hK : Positive μ K) {f : X → ℝ} (hf : Continuous f) :
    Positive μ (fun p => K p * (f p.1 * f p.2)) := by
  intro g hg
  refine (hK _ (hg.mul hf)).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with p
  dsimp
  ring

variable [SecondCountableTopology X]

lemma Positive.plus (hK : Positive μ K) (ck : Continuous K)
    {G : X × X → ℝ} (hG : Positive μ G) (cg : Continuous G) :
    Positive μ (fun p => K p + G p) := by
  intro f hf
  have h := (hf.comp (@continuous_fst X X _ _)).mul (hf.comp continuous_snd)
  simp_rw [mul_add]
  rw [integral_add]
  · exact add_nonneg (hK _ hf) (hG _ hf)
  · exact fin_int (h.mul ck)
  · exact fin_int (h.mul cg)

def pair (U : X → SU2) (p : X × X) : ℝ := Sheet.dot (U p.1) (U p.2)

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
lemma pair_cont (hU : Continuous U) : Continuous (pair U) :=
  Sheet.dot_cont.comp ((hU.comp continuous_fst).prodMk (hU.comp continuous_snd))

lemma Positive.dot (hK : Positive μ K) (ck : Continuous K) (hU : Continuous U) :
    Positive μ (fun p => K p * pair U p) := by
  let f (i : Fin 4) (p : X) := (U p).1 i
  have ci' (i) : Continuous (f i) := (continuous_apply i).comp (continuous_subtypeVal.comp hU)
  have cq (i) : Continuous (fun p : X × X => K p * (f i p.1 * f i p.2)) :=
    ck.mul (((ci' i).comp continuous_fst).mul ((ci' i).comp continuous_snd))
  have a := (hK.sq (ci' 0)).plus (cq 0) (hK.sq (ci' 1)) (cq 1)
  have g := a.plus ((cq 0).add (cq 1)) (hK.sq (ci' 2)) (cq 2)
  have b := g.plus (((cq 0).add (cq 1)).add (cq 2)) (hK.sq (ci' 3)) (cq 3)
  simpa only [pair,Sheet.dot,qdot,mul_add,f] using b

lemma Positive.exp_pair (hK : Positive μ K) (ck : Continuous K)
    (hU : Continuous U) {b : ℝ} (hb : 0 ≤ b) :
    Positive μ (fun p => K p * Real.exp (b * pair U p)) := by
  have pow (n : ℕ) : Positive μ (fun p => K p * pair U p ^ n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using hK
    | succ n ih =>
      simpa only [pow_succ,← mul_assoc] using ih.dot (ck.mul ((pair_cont hU).pow n)) hU
  intro f hf
  simp_rw [← mul_assoc]
  have h : Continuous (fun p : X × X => f p.1 * f p.2 * K p) :=
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).mul ck
  have g : Continuous (fun p => b * pair U p) := continuous_const.mul (pair_cont hU)
  refine HasSum.nonneg ?_ (exp_int h g)
  intro n
  let t := b^n / n.factorial
  have eq (p : X × X) : f p.1 * f p.2 * K p * ((b * pair U p) ^ n / n.factorial) =
      t * (f p.1 * f p.2 * (K p * pair U p ^ n)) := by
    unfold t
    rw [mul_pow]
    ring
  simp_rw [eq,integral_const_mul]
  exact mul_nonneg (by unfold t; positivity) (pow n f hf)

end Results.YMSquareBound.Range.Ball
