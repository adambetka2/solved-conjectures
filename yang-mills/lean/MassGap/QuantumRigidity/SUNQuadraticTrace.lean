module

public import MassGap.QuantumRigidity.SUNPlaquetteComm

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
open YMMassGap.QuantumRigidity.SUNPlaquetteComm (fundamentalCasimir TwiceState)
namespace YMMassGap.QuantumRigidity.SUNQuadraticTrace

variable {N : ℕ} [Fact (2 ≤ N)]

def traceCLM (N : ℕ) : Mat N →L[ℝ] ℂ :=
  (Matrix.traceLinearMap (n := Fin N) (R := ℂ) (α := ℝ)).toContinuousLinearMap

theorem traceCLM_apply (A : Mat N) : traceCLM N A = A.trace := rfl

/-- Complex twice axis-differentiable functions; both derivatives are actual
one-parameter path derivatives. -/
structure CJet (N : ℕ) where
  wave : SUN N → ℂ
  first : Axis N → SUN N → ℂ
  second : Axis N → SUN N → ℂ
  cont : Continuous wave
  first_cont : ∀ i, Continuous (first i)
  second_cont : ∀ i, Continuous (second i)
  first_eq : ∀ i u, HasDerivAt (fun t : ℝ => wave (axisPath N i t*u)) (first i u) 0
  second_eq : ∀ i u, HasDerivAt (fun t : ℝ => first i (axisPath N i t*u)) (second i u) 0

def CJet.lap (f : CJet N) (u : SUN N) : ℂ := -∑ i : Axis N, f.second i u

theorem CJet.lap_actual (f : CJet N) (u : SUN N) :
    f.lap u = -∑ i : Axis N, deriv (fun t : ℝ =>
      deriv (fun s : ℝ => f.wave (axisPath N i s * (axisPath N i t*u))) 0) 0 := by
  unfold CJet.lap
  simp_rw [(f.first_eq _ _).deriv,(f.second_eq _ _).deriv]

def CJet.mul (g f : CJet N) : CJet N where
  wave := fun u => g.wave u*f.wave u
  first := fun i u => g.first i u*f.wave u+g.wave u*f.first i u
  second := fun i u => g.second i u*f.wave u+2*g.first i u*f.first i u+g.wave u*f.second i u
  cont := g.cont.mul f.cont
  first_cont := fun i => ((g.first_cont i).mul f.cont).add (g.cont.mul (f.first_cont i))
  second_cont := fun i => (((g.second_cont i).mul f.cont).add
    ((continuous_const.mul (g.first_cont i)).mul (f.first_cont i))).add
      (g.cont.mul (f.second_cont i))
  first_eq := fun i u => ((g.first_eq i u).mul (f.first_eq i u)).congr_deriv
    (by simp only [axisPath_zero,one_mul])
  second_eq := fun i u =>
    (((g.second_eq i u).mul (f.first_eq i u)).add
      ((g.first_eq i u).mul (f.second_eq i u))).congr_deriv
      (by simp only [axisPath_zero,one_mul]; ring)

theorem CJet.lap_mul (g f : CJet N) (u : SUN N) :
    (g.mul f).lap u = g.lap u*f.wave u+g.wave u*f.lap u -
      2*∑ i : Axis N, g.first i u*f.first i u := by
  unfold CJet.lap
  simp only [CJet.mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mul_assoc]
  ring

def CJet.conj (g : CJet N) : CJet N where
  wave := fun u => star (g.wave u)
  first := fun i u => star (g.first i u)
  second := fun i u => star (g.second i u)
  cont := continuous_star.comp g.cont
  first_cont := fun i => continuous_star.comp (g.first_cont i)
  second_cont := fun i => continuous_star.comp (g.second_cont i)
  first_eq := fun i u => Complex.conjLIE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (g.first_eq i u)
  second_eq := fun i u => Complex.conjLIE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (g.second_eq i u)

theorem CJet.lap_conj (g : CJet N) (u : SUN N) : g.conj.lap u = star (g.lap u) := by
  simp [CJet.lap,CJet.conj,star_sum]

def CJet.realPart (g : CJet N) : TwiceState N where
  wave := fun u => (g.wave u).re
  first := fun i u => (g.first i u).re
  second := fun i u => (g.second i u).re
  cont := Complex.continuous_re.comp g.cont
  first_cont := fun i => Complex.continuous_re.comp (g.first_cont i)
  second_cont := fun i => Complex.continuous_re.comp (g.second_cont i)
  first_eq := fun i u => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (g.first_eq i u)
  second_eq := fun i u => Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (g.second_eq i u)

theorem CJet.real_lap (g : CJet N) (u : SUN N) :
    SUNPlaquetteComm.linkLaplace g.realPart.wave u = (g.lap u).re := by
  rw [TwiceState.laplace]
  simp [CJet.lap,CJet.realPart,Complex.neg_re,Complex.re_sum]

def matWord (a u : SUN N) : Mat N := (u*a).val

theorem matWord_cont (a : SUN N) : Continuous (matWord a) :=
  continuous_subtypeVal.comp (continuous_id.mul continuous_const)

theorem matWord_deriv (a u : SUN N) (i : Axis N) :
    HasDerivAt (fun t : ℝ => matWord a (axisPath N i t*u))
      ((sunLieBasis N i).val*matWord a u) 0 := by
  have h := (lieFlow_deriv_zero (sunLieBasis N i)).mul_const (matWord a u)
  convert h using 1 <;> try rfl
  funext t
  change ((lieFlow (sunLieBasis N i) t*u)*a).val = (lieFlow (sunLieBasis N i) t).val*(u*a).val
  rw [mul_assoc]; rfl

/-- z = trace of the actual four-link holonomy with fixed three-link staple. -/
def zJet (a : SUN N) : CJet N where
  wave := fun u => (matWord a u).trace
  first := fun i u => ((sunLieBasis N i).val*matWord a u).trace
  second := fun i u => ((sunLieBasis N i).val*(sunLieBasis N i).val*matWord a u).trace
  cont := (traceCLM N).continuous.comp (matWord_cont a)
  first_cont := fun i => (traceCLM N).continuous.comp (continuous_const.matrix_mul (matWord_cont a))
  second_cont := fun i => (traceCLM N).continuous.comp (continuous_const.matrix_mul (matWord_cont a))
  first_eq := fun i u => (traceCLM N).hasFDerivAt.comp_hasDerivAt 0 (matWord_deriv a u i)
  second_eq := fun i u => by
    have hh := (traceCLM N).hasFDerivAt.comp_hasDerivAt 0
      ((matWord_deriv a u i).const_mul (sunLieBasis N i).val)
    convert hh using 1
    · rfl
    · change _ = ((_ * (_ * matWord a u))).trace
      rw [mul_assoc]

/-- w = trace of the square of the same actual holonomy. -/
def wJet (a : SUN N) : CJet N where
  wave := fun u => (matWord a u*matWord a u).trace
  first := fun i u => 2*((sunLieBasis N i).val*matWord a u*matWord a u).trace
  second := fun i u => 2*((sunLieBasis N i).val*(sunLieBasis N i).val*matWord a u*matWord a u+
      (sunLieBasis N i).val*matWord a u*(sunLieBasis N i).val*matWord a u).trace
  cont := (traceCLM N).continuous.comp ((matWord_cont a).matrix_mul (matWord_cont a))
  first_cont := fun i => continuous_const.mul ((traceCLM N).continuous.comp
    ((continuous_const.matrix_mul (matWord_cont a)).matrix_mul (matWord_cont a)))
  second_cont := fun i => continuous_const.mul ((traceCLM N).continuous.comp
    (((continuous_const.matrix_mul (matWord_cont a)).matrix_mul (matWord_cont a)).add
      (((continuous_const.matrix_mul (matWord_cont a)).matrix_mul continuous_const).matrix_mul (matWord_cont a))))
  first_eq := fun i u => by
    have hh := (traceCLM N).hasFDerivAt.comp_hasDerivAt 0
      ((matWord_deriv a u i).mul (matWord_deriv a u i))
    apply hh.congr_deriv
    simp only [traceCLM_apply,axisPath_zero,one_mul,Matrix.trace_add]
    rw [Matrix.trace_mul_comm (matWord a u)]
    ring
  second_eq := fun i u => by
    have hh := ((traceCLM N).hasFDerivAt.comp_hasDerivAt 0
      (((matWord_deriv a u i).const_mul (sunLieBasis N i).val).mul (matWord_deriv a u i))).const_mul (2:ℂ)
    convert hh using 1
    · rfl
    · simp only [traceCLM_apply,axisPath_zero,one_mul,mul_assoc]

theorem z_lap (a u : SUN N) :
    (zJet a).lap u = (fundamentalCasimir N:ℂ)*(zJet a).wave u := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  unfold CJet.lap zJet fundamentalCasimir
  simp only
  rw [← Matrix.trace_sum,← Finset.sum_mul]
  change -(casimirMatrix N * matWord a u).trace = _
  rw [casimir_exact hN,Matrix.smul_mul,one_mul,Matrix.trace_smul,smul_eq_mul]
  simp [Complex.ofReal_neg,neg_div]

/-- The fundamental squared trace and square-word trace form an exact
two-dimensional invariant sector. -/
theorem z_square_lap (a u : SUN N) :
    ((zJet a).mul (zJet a)).lap u =
      (2*(fundamentalCasimir N:ℂ)-2/(N:ℂ))*((zJet a).wave u)^2 + 2*(wJet a).wave u := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  rw [CJet.lap_mul,z_lap]
  change (fundamentalCasimir N:ℂ)*(matWord a u).trace*(matWord a u).trace +
    (matWord a u).trace*((fundamentalCasimir N:ℂ)*(matWord a u).trace) -
      2*∑ i : Axis N, ((sunLieBasis N i).val*matWord a u).trace*
        ((sunLieBasis N i).val*matWord a u).trace = _
  rw [trace_pair_contraction hN]
  change _ = _ * (matWord a u).trace^2 + 2*(matWord a u*matWord a u).trace
  ring

theorem w_lap (a u : SUN N) :
    (wJet a).lap u =
      (2*(fundamentalCasimir N:ℂ)-2/(N:ℂ))*(wJet a).wave u + 2*((zJet a).wave u)^2 := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  unfold CJet.lap wJet zJet
  simp only
  simp_rw [← Finset.mul_sum, Matrix.trace_add, Finset.sum_add_distrib, ← Matrix.trace_sum,
    ← Finset.sum_mul]
  change -(2*((casimirMatrix N*matWord a u*matWord a u).trace+
      ((∑ i : BasisIndex N, (sunLieBasis N i).val*matWord a u*(sunLieBasis N i).val)*matWord a u).trace)) = _
  rw [casimir_exact hN,casimir_sandwich hN,Matrix.smul_mul,one_mul,Matrix.smul_mul,
    Matrix.trace_smul,smul_eq_mul,add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  simp only [fundamentalCasimir,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_neg]
  ring

theorem z_norm_lap (a u : SUN N) :
    ((zJet a).mul (zJet a).conj).lap u =
      2*(N:ℂ)*((zJet a).wave u*star (zJet a).wave u-1) := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [CJet.lap_mul,CJet.lap_conj,z_lap]
  change (fundamentalCasimir N:ℂ)*(matWord a u).trace*star (matWord a u).trace +
    (matWord a u).trace*star ((fundamentalCasimir N:ℂ)*(matWord a u).trace) -
    2*∑ i : Axis N, ((sunLieBasis N i).val*matWord a u).trace*
      star ((sunLieBasis N i).val*matWord a u).trace = _
  have hh := trace_norm_contraction hN (u*a)
  have hc : star (fundamentalCasimir N:ℂ) = (fundamentalCasimir N:ℂ) := by
    rw [Complex.star_def,Complex.conj_ofReal]
  have hsum : (∑ i : Axis N, ((sunLieBasis N i).val*matWord a u).trace *
      star ((sunLieBasis N i).val*matWord a u).trace) =
      (N:ℂ)-((‖(matWord a u).trace‖^2:ℝ):ℂ)/(N:ℂ) := by
    simp_rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_sum]
    rw [show (∑ i : Axis N, ‖((sunLieBasis N i).val*matWord a u).trace‖^2) =
      (N:ℝ)-‖(matWord a u).trace‖^2/(N:ℝ) from hh]
    push_cast
    rfl
  have hp : (matWord a u).trace*star (matWord a u).trace = ((‖(matWord a u).trace‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj',Complex.ofReal_pow]
  have hcast : ((N^2-1:ℕ):ℂ) = (N:ℂ)^2-1 := by
    have h : 1 ≤ N^2 := by have h' := Nat.pow_le_pow_left (by omega : 1 ≤ N) 2; simpa using h'
    exact_mod_cast (Nat.cast_sub h : ((N^2-1:ℕ):ℂ) = _)
  have hc' : (fundamentalCasimir N:ℂ) = (N:ℂ)-1/(N:ℂ) := by
    unfold fundamentalCasimir
    push_cast
    rw [hcast]
    field_simp
  rw [star_mul,hc,hsum]
  change _ = 2*(N:ℂ)*((matWord a u).trace*star (matWord a u).trace-1)
  have he : (fundamentalCasimir N:ℂ)*(matWord a u).trace*star (matWord a u).trace +
      (matWord a u).trace*(star (matWord a u).trace*(fundamentalCasimir N:ℂ)) =
        2*(fundamentalCasimir N:ℂ)*((matWord a u).trace*star (matWord a u).trace) := by ring
  rw [he,hp,hc']
  ring

end YMMassGap.QuantumRigidity.SUNQuadraticTrace
