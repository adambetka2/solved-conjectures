module

public import MassGap.QuantumRigidity.SUNQuadraticTrace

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
open YMMassGap.QuantumRigidity.SUNPlaquetteComm
open YMMassGap.QuantumRigidity.SUNQuadraticTrace
namespace YMMassGap.QuantumRigidity.SUNPlaquettePoisson

variable {N : ℕ} [Fact (2 ≤ N)]

def TwiceState.add (g f : TwiceState N) : TwiceState N where
  wave := fun u => g.wave u+f.wave u
  first := fun i u => g.first i u+f.first i u
  second := fun i u => g.second i u+f.second i u
  cont := g.cont.add f.cont
  first_cont := fun i => (g.first_cont i).add (f.first_cont i)
  second_cont := fun i => (g.second_cont i).add (f.second_cont i)
  first_eq := fun i u => (g.first_eq i u).add (f.first_eq i u)
  second_eq := fun i u => (g.second_eq i u).add (f.second_eq i u)

def TwiceState.scale (c : ℝ) (g : TwiceState N) : TwiceState N where
  wave := fun u => c*g.wave u
  first := fun i u => c*g.first i u
  second := fun i u => c*g.second i u
  cont := continuous_const.mul g.cont
  first_cont := fun i => continuous_const.mul (g.first_cont i)
  second_cont := fun i => continuous_const.mul (g.second_cont i)
  first_eq := fun i u => (g.first_eq i u).const_mul c
  second_eq := fun i u => (g.second_eq i u).const_mul c

theorem lap_add (g f : TwiceState N) (u : SUN N) :
    linkLaplace (TwiceState.add g f).wave u = linkLaplace g.wave u+linkLaplace f.wave u := by
  rw [TwiceState.laplace,TwiceState.laplace,TwiceState.laplace]
  simp [TwiceState.add, Finset.sum_add_distrib,add_comm]

theorem lap_scale (c : ℝ) (g : TwiceState N) (u : SUN N) :
    linkLaplace (TwiceState.scale c g).wave u = c*linkLaplace g.wave u := by
  rw [TwiceState.laplace,TwiceState.laplace]
  simp [TwiceState.scale,← Finset.mul_sum,mul_neg]

def absJet (a : SUN N) : TwiceState N := ((zJet a).mul (zJet a).conj).realPart
def reSquareJet (a : SUN N) : TwiceState N := ((zJet a).mul (zJet a)).realPart
def squareWordJet (a : SUN N) : TwiceState N := (wJet a).realPart

def alphaCas (N : ℕ) : ℝ := 2*fundamentalCasimir N-2/(N:ℝ)

theorem alphaCas_cast : (alphaCas N:ℂ) = 2*(fundamentalCasimir N:ℂ)-2/(N:ℂ) := by
  unfold alphaCas
  push_cast
  rfl

theorem alphaCas_gt_two (hN : 3 ≤ N) : 2 < alphaCas N := by
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hn3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hs : ((N^2-1:ℕ):ℝ) = (N:ℝ)^2-1 := by
    have h : 1 ≤ N^2 := by have hp := Nat.pow_le_pow_left (by omega : 1 ≤ N) 2; simpa using hp
    exact_mod_cast (Nat.cast_sub h : ((N^2-1:ℕ):ℝ) = _)
  unfold alphaCas fundamentalCasimir
  rw [hs]
  field_simp
  nlinarith

theorem absJet_lap (a u : SUN N) :
    linkLaplace (absJet a).wave u = 2*(N:ℝ)*((absJet a).wave u-1) := by
  unfold absJet
  rw [CJet.real_lap,z_norm_lap]
  change ((2*(N:ℂ)*((zJet a).wave u*star (zJet a).wave u-1))).re =
    2*(N:ℝ)*(((zJet a).wave u*star (zJet a).wave u).re-1)
  simp [Complex.mul_re,Complex.sub_re,Complex.sub_im]

theorem reSquareJet_lap (a u : SUN N) :
    linkLaplace (reSquareJet a).wave u =
      alphaCas N*(reSquareJet a).wave u+2*(squareWordJet a).wave u := by
  unfold reSquareJet squareWordJet
  rw [CJet.real_lap,z_square_lap,← alphaCas_cast]
  change ((alphaCas N:ℂ)*((zJet a).wave u)^2+2*(wJet a).wave u).re =
    alphaCas N*((zJet a).wave u*(zJet a).wave u).re+2*((wJet a).wave u).re
  simp [pow_two,Complex.add_re,Complex.mul_re]

theorem squareWordJet_lap (a u : SUN N) :
    linkLaplace (squareWordJet a).wave u =
      alphaCas N*(squareWordJet a).wave u+2*(reSquareJet a).wave u := by
  unfold squareWordJet reSquareJet
  rw [CJet.real_lap,w_lap,← alphaCas_cast]
  change ((alphaCas N:ℂ)*(wJet a).wave u+2*((zJet a).wave u)^2).re =
    alphaCas N*((wJet a).wave u).re+2*((zJet a).wave u*(zJet a).wave u).re
  simp [pow_two,Complex.add_re,Complex.mul_re]

theorem trace_square_identity (a u : SUN N) :
    (absJet a).wave u + (reSquareJet a).wave u =
      2*(N:ℝ)^2*(stapleTrace a u)^2 := by
  unfold absJet reSquareJet CJet.realPart CJet.mul CJet.conj zJet stapleTrace
  rw [normTrace_mul_comm a u]
  unfold normTrace matWord
  simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  have hn : (N:ℝ) ≠ 0 := by
    have h : 2 ≤ N := Fact.out
    exact_mod_cast (by omega : N ≠ 0)
  field_simp
  ring

theorem su2_trace_im_zero (U : SUN 2) : U.val.trace.im = 0 := by
  have ha : U.val.adjugate * U.val = 1 := by rw [Matrix.adjugate_mul, determinant_eq, one_smul]
  have hb : U.val.adjugate = U.valᴴ := by
    calc
      _ = U.val.adjugate * (U.val * U.valᴴ) := by rw [unitary_eq, mul_one]
      _ = U.valᴴ := by rw [← mul_assoc, ha, one_mul]
  have hc := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).im) hb
  rw [Matrix.adjugate_fin_two] at hc
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_im] at hc
  unfold Matrix.trace
  simp [Fin.sum_univ_two,Complex.add_im,hc]

local instance : Fact (2 ≤ 2) := ⟨by decide⟩

theorem trace_square_identity_two (a u : SUN 2) :
    (absJet a).wave u = 4*(stapleTrace a u)^2 := by
  unfold absJet CJet.realPart CJet.mul CJet.conj zJet stapleTrace matWord
  rw [normTrace_mul_comm a u]
  unfold normTrace
  have h := su2_trace_im_zero (u*a)
  change (u.val*a.val).trace.im = 0 at h
  simp [Complex.mul_re,Complex.conj_re,Complex.conj_im,h]
  ring

/-- Exact, explicitly constructed Poisson test for the centered squared
fundamental plaquette trace. Unlike a global Haar Poincare estimate, it
uses only the degree-two tensor sector. -/
def secondPoisson (a : SUN N) : TwiceState N :=
  if N=2 then TwiceState.scale (1/16) (absJet a)
  else
    TwiceState.scale (1/(2*(N:ℝ)^2)) (TwiceState.add
      (TwiceState.scale (1/(2*(N:ℝ))) (absJet a))
      (TwiceState.add
        (TwiceState.scale (alphaCas N/((alphaCas N)^2-4)) (reSquareJet a))
        (TwiceState.scale (-2/((alphaCas N)^2-4)) (squareWordJet a))))

def haarTraceVariance (N : ℕ) : ℝ := if N=2 then 1/4 else 1/(2*(N:ℝ)^2)

theorem secondPoisson_lap (a u : SUN N) :
    linkLaplace (secondPoisson a).wave u = (stapleTrace a u)^2-haarTraceVariance N := by
  classical
  by_cases h : N=2
  · subst N
    simp only [secondPoisson,haarTraceVariance,ite_true]
    rw [lap_scale,absJet_lap,trace_square_identity_two]
    norm_num
    ring
  · have hh : 3 ≤ N := by have h2 : 2 ≤ N := Fact.out; omega
    have ha := alphaCas_gt_two hh
    have hd : (alphaCas N)^2-4 ≠ 0 := by nlinarith
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp only [secondPoisson,haarTraceVariance,ite_eq_right h]
    rw [lap_scale,lap_add,lap_scale,lap_add,lap_scale,lap_scale,absJet_lap,reSquareJet_lap,squareWordJet_lap]
    have hsum := trace_square_identity a u
    field_simp
    nlinarith

theorem haarTraceVariance_pos (N : ℕ) [Fact (2 ≤ N)] : 0 < haarTraceVariance N := by
  unfold haarTraceVariance
  split_ifs
  · norm_num
  · have h : 2 ≤ N := Fact.out
    have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity

-- The gradient is right-translation invariant in the staple argument.
theorem secondPoisson_first_translate (a u : SUN N) (i : Axis N) :
    (secondPoisson a).first i u = (secondPoisson (1:SUN N)).first i (u*a) := by
  unfold secondPoisson
  split_ifs <;>
    simp [TwiceState.scale,TwiceState.add,absJet,reSquareJet,squareWordJet,CJet.realPart,CJet.mul,CJet.conj,zJet,wJet,matWord]

/-- Uniform boundedness of the explicitly constructed Poisson derivative
over the actual compact gauge group, independent of all lattice volume. -/
theorem secondPoisson_grad_bound (N : ℕ) [Fact (2 ≤ N)] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a u : SUN N,
      ∑ i : Axis N, ((secondPoisson a).first i u)^2 ≤ B := by
  let G : SUN N → ℝ := fun u => ∑ i : Axis N, ((secondPoisson (1:SUN N)).first i u)^2
  have hc : Continuous G := continuous_finsetSum _ fun i _ =>
    ((secondPoisson (1:SUN N)).first_cont i).pow 2
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro a u
  simp_rw [secondPoisson_first_translate a u]
  exact (le_abs_self (G (u*a))).trans ((Real.norm_eq_abs _ ▸ hB (u*a) (mem_univ _)).trans (le_max_left _ _))

end YMMassGap.QuantumRigidity.SUNPlaquettePoisson
