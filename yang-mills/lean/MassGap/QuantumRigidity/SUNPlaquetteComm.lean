module

public import MassGap.QuantumRigidity.SUNCompleteness
public import MassGap.QuantumRigidity.SUNHaarIBP

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap.QuantumRigidity.SUNPlaquetteComm

variable {N : ℕ} [Fact (2 ≤ N)]

def fundamentalCasimir (N : ℕ) : ℝ := ((N^2-1:ℕ):ℝ)/(N:ℝ)

theorem fundamentalCasimir_pos (N : ℕ) [Fact (2 ≤ N)] : 0 < fundamentalCasimir N := by
  have h : 2 ≤ N := Fact.out
  unfold fundamentalCasimir
  have hpow := Nat.pow_le_pow_left h 2
  have h1 : (0:ℝ) < ((N^2-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < N^2-1)
  have h2 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity

def stapleTrace (a u : SUN N) : ℝ := normTrace (a*u)

def stapleGrad (a : SUN N) (i : Axis N) (u : SUN N) : ℝ :=
  ((sunLieBasis N i).val*(u*a).val).trace.re/(N:ℝ)

def stapleSecond (a : SUN N) (i : Axis N) (u : SUN N) : ℝ :=
  ((sunLieBasis N i).val*(sunLieBasis N i).val*(u*a).val).trace.re/(N:ℝ)

theorem stapleTrace_cont (a : SUN N) : Continuous (stapleTrace a) :=
  continuous_normTrace.comp (continuous_const.mul continuous_id)

theorem stapleGrad_cont (a : SUN N) (i : Axis N) : Continuous (stapleGrad a i) := by
  unfold stapleGrad
  exact ((traceRealCLM N).continuous.comp
    (continuous_const.matrix_mul (continuous_subtypeVal.comp (continuous_id.mul continuous_const)))).div_const _

theorem stapleSecond_cont (a : SUN N) (i : Axis N) : Continuous (stapleSecond a i) := by
  unfold stapleSecond
  exact ((traceRealCLM N).continuous.comp
    (continuous_const.matrix_mul (continuous_subtypeVal.comp (continuous_id.mul continuous_const)))).div_const _

theorem stapleTrace_hasDeriv (a u : SUN N) (i : Axis N) :
    HasDerivAt (fun t : ℝ => stapleTrace a (axisPath N i t*u)) (stapleGrad a i u) 0 := by
  have h := normTrace_hasDeriv (sunLieBasis N i) (u*a)
  have heq : (fun t : ℝ => stapleTrace a (axisPath N i t*u)) =
      fun t => normTrace (lieFlow (sunLieBasis N i) t * (u*a)) := by
    funext t
    unfold stapleTrace axisPath
    rw [normTrace_mul_comm a, mul_assoc]
  rw [heq]
  exact h

theorem stapleGrad_hasDeriv (a u : SUN N) (i : Axis N) :
    HasDerivAt (fun t : ℝ => stapleGrad a i (axisPath N i t*u)) (stapleSecond a i u) 0 := by
  let X := sunLieBasis N i
  have h := ((lieFlow_deriv_zero X).mul_const (u*a).val).const_mul X.val
  have h' := (traceRealCLM N).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have hh := h'.div_const (N:ℝ)
  convert hh using 1
  · funext t
    unfold stapleGrad axisPath X
    rw [mul_assoc (lieFlow _ t) u a]
    rfl
  · change ((sunLieBasis N i).val*(sunLieBasis N i).val*(u*a).val).trace.re/_ =
      (X.val*(X.val*(u*a).val)).trace.re/_
    rw [mul_assoc]

theorem stapleSecond_sum (a u : SUN N) :
    -(∑ i : Axis N, stapleSecond a i u) = fundamentalCasimir N * stapleTrace a u := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  unfold stapleSecond fundamentalCasimir stapleTrace
  rw [normTrace_mul_comm a u]
  unfold normTrace
  -- Extract the sum of matrices before taking real trace.
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Finset.sum_mul]
  change -((casimirMatrix N*(u*a).val).trace.re * (N:ℝ)⁻¹) = _
  rw [casimir_exact hN, Matrix.smul_mul, one_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re]
  simp
  ring

theorem stapleGrad_sq_le (a u : SUN N) :
    ∑ i : Axis N, stapleGrad a i u ^ 2 ≤ 1/(N:ℝ) := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  unfold stapleGrad
  simp_rw [div_pow,div_eq_mul_inv,← Finset.sum_mul]
  have hh : (∑ i : Axis N, ((sunLieBasis N i).val * (u*a).val).trace.re^2) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ i : Axis N, ‖((sunLieBasis N i).val * (u*a).val).trace‖^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _))
      _ = (N:ℝ)-‖(u*a).val.trace‖^2/(N:ℝ) := trace_norm_contraction hN (u*a)
      _ ≤ _ := sub_le_self _ (by positivity)
  change (∑ i : Axis N, ((sunLieBasis N i).val*(u*a).val).trace.re^2)*((N:ℝ)^2)⁻¹ ≤ 1/(N:ℝ)
  calc
    _ ≤ (N:ℝ)*((N:ℝ)^2)⁻¹ := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by field_simp

/-- Twice axis-differentiable genuine real states. -/
structure TwiceState (N : ℕ) where
  wave : SUN N → ℝ
  first : Axis N → SUN N → ℝ
  second : Axis N → SUN N → ℝ
  cont : Continuous wave
  first_cont : ∀ i, Continuous (first i)
  second_cont : ∀ i, Continuous (second i)
  first_eq : ∀ i u, HasDerivAt (fun t : ℝ => wave (axisPath N i t*u)) (first i u) 0
  second_eq : ∀ i u, HasDerivAt (fun t : ℝ => first i (axisPath N i t*u)) (second i u) 0

def axisDeriv (i : Axis N) (f : SUN N → ℝ) (u : SUN N) : ℝ :=
  deriv (fun t : ℝ => f (axisPath N i t*u)) 0

def linkLaplace (f : SUN N → ℝ) (u : SUN N) : ℝ :=
  - ∑ i : Axis N, axisDeriv i (axisDeriv i f) u

theorem TwiceState.axis (f : TwiceState N) (i : Axis N) : axisDeriv i f.wave = f.first i :=
  funext fun u => (f.first_eq i u).deriv

theorem TwiceState.laplace (f : TwiceState N) (u : SUN N) :
    linkLaplace f.wave u = -∑ i : Axis N, f.second i u := by
  unfold linkLaplace
  simp_rw [f.axis]
  unfold axisDeriv
  simp_rw [(f.second_eq _ _).deriv]

def traceJet (a : SUN N) : TwiceState N where
  wave := stapleTrace a
  first := stapleGrad a
  second := stapleSecond a
  cont := stapleTrace_cont a
  first_cont := stapleGrad_cont a
  second_cont := stapleSecond_cont a
  first_eq := fun i u => stapleTrace_hasDeriv a u i
  second_eq := fun i u => stapleGrad_hasDeriv a u i

theorem staple_laplace (a u : SUN N) :
    linkLaplace (stapleTrace a) u = fundamentalCasimir N * stapleTrace a u := by
  rw [show stapleTrace a = (traceJet a).wave by rfl, TwiceState.laplace]
  exact stapleSecond_sum a u

def TwiceState.mul (g f : TwiceState N) : TwiceState N where
  wave := fun u => g.wave u*f.wave u
  first := fun i u => g.first i u*f.wave u+g.wave u*f.first i u
  second := fun i u => g.second i u*f.wave u+2*g.first i u*f.first i u+
    g.wave u*f.second i u
  cont := g.cont.mul f.cont
  first_cont := fun i => ((g.first_cont i).mul f.cont).add (g.cont.mul (f.first_cont i))
  second_cont := fun i => (((g.second_cont i).mul f.cont).add
    ((continuous_const.mul (g.first_cont i)).mul (f.first_cont i))).add
      (g.cont.mul (f.second_cont i))
  first_eq := fun i u => by
    have hh := (g.first_eq i u).mul (f.first_eq i u)
    exact hh.congr_deriv (by simp only [axisPath_zero,one_mul])
  second_eq := fun i u => by
    have hh := ((g.second_eq i u).mul (f.first_eq i u)).add
      ((g.first_eq i u).mul (f.second_eq i u))
    exact hh.congr_deriv (by simp only [axisPath_zero,one_mul]; ring)

theorem TwiceState.laplace_mul (g f : TwiceState N) (u : SUN N) :
    linkLaplace (g.mul f).wave u =
      linkLaplace g.wave u*f.wave u + g.wave u*linkLaplace f.wave u -
      2*∑ i : Axis N, g.first i u*f.first i u := by
  rw [(g.mul f).laplace,g.laplace,f.laplace]
  simp only [TwiceState.mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul,mul_assoc]
  ring

theorem staple_commutator (a : SUN N) (f : TwiceState N) (u : SUN N) :
    linkLaplace ((traceJet a).mul f).wave u - stapleTrace a u*linkLaplace f.wave u =
      fundamentalCasimir N*stapleTrace a u*f.wave u -
        2*∑ i : Axis N, stapleGrad a i u*f.first i u := by
  rw [TwiceState.laplace_mul]
  change linkLaplace (stapleTrace a) u*f.wave u + stapleTrace a u*linkLaplace f.wave u -
    2*∑ i : Axis N, stapleGrad a i u*f.first i u -
    stapleTrace a u*linkLaplace f.wave u = _
  rw [staple_laplace]
  ring

theorem staple_commutator_remainder (a : SUN N) (f : TwiceState N) (u : SUN N) :
    (linkLaplace ((traceJet a).mul f).wave u-stapleTrace a u*linkLaplace f.wave u -
      fundamentalCasimir N*stapleTrace a u*f.wave u)^2 ≤
        (4/(N:ℝ))*∑ i : Axis N, (f.first i u)^2 := by
  rw [staple_commutator]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Axis N => stapleGrad a i u) (fun i => f.first i u)
  have hb := mul_le_mul_of_nonneg_right (stapleGrad_sq_le a u)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (f.first i u))
  rw [show fundamentalCasimir N*stapleTrace a u*f.wave u - 2*∑ i : Axis N, stapleGrad a i u*f.first i u -
      fundamentalCasimir N*stapleTrace a u*f.wave u = -2*∑ i : Axis N, stapleGrad a i u*f.first i u by ring]
  calc
    _ = 4*(∑ i : Axis N, stapleGrad a i u*f.first i u)^2 := by ring
    _ ≤ 4*(1/(N:ℝ)*∑ i : Axis N, (f.first i u)^2) := mul_le_mul_of_nonneg_left (h.trans hb) (by norm_num)
    _ = _ := by ring

end YMMassGap.QuantumRigidity.SUNPlaquetteComm
