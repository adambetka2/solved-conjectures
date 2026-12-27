module

public import MassGap.Torus.Chain
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Real Filter Matrix Gromov.Quantum.ThermalScale YMMassGap.Torus

namespace YMMassGap.GramTrace

variable {X ι : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ} {F : ι → X → ℝ}

def kernel (F : ι → X → ℝ) (x y : X) := ∑ i, F i x * F i y

def gram (μ : Measure X) (F : ι → X → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ x, F i x * F j x ∂μ

def defect (Z : ℕ → ℝ) (s : ℕ) := 2 * log (Z s) - log (Z (2*s))

def moment (μ : Measure X) (F : ι → X → ℝ) (s : ℕ) := ((gram μ F)^s).trace

def upper (μ : Measure X) (F : ι → X → ℝ) (q : ℝ) (s : ℕ) :=
  defect (moment μ F) s - 2 * s * log q

omit [DecidableEq ι] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem kernel_cont (hf : ∀ i, Continuous (F i)) :
    Continuous (fun p : X × X => kernel F p.1 p.2) :=
  continuous_finsetSum _ fun i _ => ((hf i).comp continuous_fst).mul ((hf i).comp continuous_snd)

omit [DecidableEq ι] [SecondCountableTopology X] in
private theorem integrate_row (hf : ∀ i, Continuous (F i)) (i : ι) (v : ι → ℝ) :
    (∫ x, F i x * (∑ j, F j x * v j) ∂μ) = (gram μ F *ᵥ v) i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum]
  swap
  · exact fun j _ => (ci ((hf i).mul (hf j))).mul_const (v j)
  simp_rw [integral_mul_const]
  rfl

omit [SecondCountableTopology X] in
theorem iter_expansion (hf : ∀ i, Continuous (F i)) (n : ℕ) (x y : X) :
    iter μ (kernel F) n x y =
      ∑ i, F i x * ((gram μ F)^n *ᵥ (fun j => F j y)) i := by
  induction n generalizing x with
  | zero => simp [iter,kernel]
  | succ n ih =>
    rw [iter]
    let v := (gram μ F)^n *ᵥ (fun j => F j y)
    have cv : Continuous (fun z => ∑ j, F j z * v j) :=
      continuous_finsetSum _ fun j _ => (hf j).mul continuous_const
    have e (z : X) : kernel F x z * iter μ (kernel F) n z y =
        ∑ i, F i x * (F i z * (∑ j, F j z * v j)) := by
      rw [ih,kernel,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    simp_rw [e]
    rw [integral_finsetSum, pow_succ', ← Matrix.mulVec_mulVec]
    swap
    · exact fun i _ => (ci ((hf i).mul cv)).const_mul (F i x)
    simp_rw [integral_const_mul, integrate_row hf]
    rfl

theorem circle_eq_moment (hf : ∀ i, Continuous (F i)) {s : ℕ} (hs : 0 < s) :
    circle μ (kernel F) s = moment μ F s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [circle_eq (kernel_cont hf)]
  let M := (gram μ F)^n
  have e (x : X) : iter μ (kernel F) n x x =
      ∑ i, F i x * (∑ j, F j x * M i j) := by
    rw [iter_expansion hf]
    refine Finset.sum_congr rfl fun i _ => congrArg (F i x * ·) ?_
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [e]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => ci ((hf i).mul
    (continuous_finsetSum _ fun j _ => (hf j).mul continuous_const))
  unfold moment
  rw [pow_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integrate_row hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  change gram μ F i j * M i j = M i j * gram μ F j i
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (F i x) (F j x))

private theorem circle_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (s : ℕ) :
    Integrable (fun x : Fin s → X => ∏ i, K (x i) (x (finRotate s i)))
      (Measure.pi fun _ => μ) :=
  ci (continuous_finsetProd _ fun i _ =>
    hc.comp (f := fun x : Fin s → X => (x i, x (finRotate s i)))
      ((continuous_apply i).prodMk (continuous_apply _)))

theorem trace_bounds (μ : Measure X) [IsProbabilityMeasure μ]
    (hc : Continuous (fun p : X × X => K p.1 p.2)) (hp : ∀ x y, 0 ≤ K x y)
    (hf : ∀ i, Continuous (F i)) {q : ℝ} (hq : 0 < q)
    (bound : ∀ x y, q * K x y ≤ kernel F x y ∧ kernel F x y ≤ K x y)
    {s : ℕ} (hs : 0 < s) :
    q^s * circle μ K s ≤ moment μ F s ∧ moment μ F s ≤ circle μ K s := by
  rw [← circle_eq_moment hf hs]
  have hi := circle_integrable μ hc s
  have ha := circle_integrable μ (kernel_cont hf) s
  unfold circle
  rw [← integral_const_mul]
  constructor
  · refine integral_mono (hi.const_mul _) ha fun x => ?_
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => mul_nonneg hq.le (hp (x i) (x (finRotate s i))))
      (fun i _ => (bound (x i) (x (finRotate s i))).1)
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  · refine integral_mono ha hi fun x => ?_
    exact Finset.prod_le_prod₀ (fun i _ => (mul_nonneg hq.le (hp _ _)).trans (bound _ _).1)
      (fun i _ => (bound _ _).2)

theorem defect_bounds {Z R : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (hz : ∀ j, 0 < j → 0 < Z j)
    (h : ∀ j, 0 < j → q^j * Z j ≤ R j ∧ R j ≤ Z j) {s : ℕ} (hs : 0 < s) :
    defect Z s ≤ defect R s - 2*s*log q ∧
    defect R s - 2*s*log q ≤ defect Z s - 4*s*log q := by
  have l (j : ℕ) (hj : 0 < j) : j * log q + log (Z j) ≤ log (R j) ∧ log (R j) ≤ log (Z j) := by
    have hp := mul_pos (pow_pos hq j) (hz j hj)
    have hl := Real.log_le_log hp (h j hj).1
    rw [log_mul (pow_pos hq j).ne' (hz j hj).ne', log_pow] at hl
    exact ⟨hl, Real.log_le_log (hp.trans_le (h j hj).1) (h j hj).2⟩
  have l₁ := l s hs
  have l₂ := l (2*s) (by omega)
  push_cast at l₂
  unfold defect
  constructor <;> linarith

end YMMassGap.GramTrace
