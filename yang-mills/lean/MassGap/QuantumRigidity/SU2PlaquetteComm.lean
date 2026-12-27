module

public import MassGap.QuantumRigidity.SU2ElectricPacket

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MeasureTheory Set Real Topology
open YMMassGap.QuantumRigidity.SU2ElectricPacket

namespace YMMassGap.QuantumRigidity.SU2PlaquetteComm

/-- The selected-link normalized trace of a Wilson plaquette with frozen staple. -/
def stapleTrace (a u : SU2) : ℝ := SU2.normTrace (a*u)

/-- Actual directional derivative along the i-th left rotation, proved below. -/
def stapleGrad (a : SU2) (i : Fin 3) (u : SU2) : ℝ := -(u*a).1 i.succ

theorem stapleTrace_cont (a : SU2) : Continuous (stapleTrace a) :=
  SU2.continuous_normTrace.comp (continuous_const.mul continuous_id)

theorem stapleGrad_cont (a : SU2) (i : Fin 3) : Continuous (stapleGrad a i) :=
  ((continuous_su2_coord i.succ).comp (continuous_id.mul continuous_const)).neg

theorem stapleTrace_rot (a u : SU2) (i : Fin 3) (t : ℝ) :
    stapleTrace a (rotPath i t*u) =
      Real.cos t*stapleTrace a u + Real.sin t*stapleGrad a i u := by
  unfold stapleTrace stapleGrad
  rw [SU2.normTrace_mul_comm a (rotPath i t*u), mul_assoc, SU2.normTrace_mul_comm a u]
  change SU2.qmul (rotPath i t).1 (u*a).1 0 =
    Real.cos t*(u*a).1 0 + Real.sin t*(-(u*a).1 i.succ)
  fin_cases i <;> simp [rotPath, SU2.qmul] <;> ring

theorem stapleGrad_rot (a u : SU2) (i : Fin 3) (t : ℝ) :
    stapleGrad a i (rotPath i t*u) =
      Real.cos t*stapleGrad a i u - Real.sin t*stapleTrace a u := by
  unfold stapleGrad stapleTrace
  rw [mul_assoc, SU2.normTrace_mul_comm a u]
  change -(SU2.qmul (rotPath i t).1 (u*a).1 i.succ) =
    Real.cos t*(-(u*a).1 i.succ) - Real.sin t*(u*a).1 0
  fin_cases i <;> simp [rotPath, SU2.qmul] <;> ring

theorem stapleTrace_hasDeriv (a u : SU2) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => stapleTrace a (rotPath i t*u)) (stapleGrad a i u) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h := (hc.mul_const (stapleTrace a u)).add (hs.mul_const (stapleGrad a i u))
  have hfun : (fun t : ℝ => stapleTrace a (rotPath i t*u)) =
      fun t => Real.cos t*stapleTrace a u + Real.sin t*stapleGrad a i u :=
    funext fun t => stapleTrace_rot a u i t
  rw [hfun]
  exact h.congr_deriv (by ring)

theorem stapleGrad_hasDeriv (a u : SU2) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => stapleGrad a i (rotPath i t*u)) (-stapleTrace a u) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h := (hc.mul_const (stapleGrad a i u)).sub (hs.mul_const (stapleTrace a u))
  have hfun : (fun t : ℝ => stapleGrad a i (rotPath i t*u)) =
      fun t => Real.cos t*stapleGrad a i u - Real.sin t*stapleTrace a u :=
    funext fun t => stapleGrad_rot a u i t
  rw [hfun]
  exact h.congr_deriv (by ring)

/-- Exact round SU(2) gradient identity for any true staple, not a bound
postulated by the strong-coupling argument. -/
theorem stapleGrad_sq (a u : SU2) :
    ∑ i : Fin 3, stapleGrad a i u^2 = 1-stapleTrace a u^2 := by
  unfold stapleGrad stapleTrace
  rw [SU2.normTrace_mul_comm a u]
  have h := (u*a).2
  simp [Fin.sum_univ_succ, SU2.normTrace]
  linarith

theorem stapleGrad_sq_le (a u : SU2) :
    ∑ i : Fin 3, stapleGrad a i u^2 ≤ 1 := by
  rw [stapleGrad_sq]
  nlinarith [sq_nonneg (stapleTrace a u)]

theorem stapleTrace_mean (a : SU2) : ∫ u, stapleTrace a u ∂su2Haar = 0 := by
  unfold stapleTrace
  rw [integral_su2Haar_mul_left a SU2.normTrace, integral_su2Haar_normTrace]

/-- Exact Haar variance of the normalized fundamental plaquette trace. -/
theorem trace_sq_mean : ∫ u : SU2, u.1 0^2 ∂su2Haar = (1:ℝ)/4 := by
  have h0 := packetMoment_step 0
  have h1 := packetMoment_step 1
  rw [packetMoment_zero] at h0
  norm_num at h0 h1
  have ht : ∫ u : SU2, u.1 0 ∂su2Haar = 0 := integral_su2Haar_normTrace
  have hi : Integrable (fun u : SU2 => u.1 0^2) su2Haar :=
    ((continuous_su2_coord 0).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htI : Integrable (fun u : SU2 => u.1 0) su2Haar :=
    (continuous_su2_coord 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun u : SU2 => (1+u.1 0)^2) = fun u => 1+2*u.1 0+u.1 0^2 := by funext u; ring
  have h2 : packetMoment 2 = 1+(∫ u : SU2, u.1 0^2 ∂su2Haar) := by
    unfold packetMoment
    rw [hfun, integral_add (f := fun u : SU2 => 1+2*u.1 0) (g := fun u => u.1 0^2)
      ((integrable_const 1).add (htI.const_mul 2)) hi,
      integral_add (f := fun _ : SU2 => (1:ℝ)) (g := fun u => 2*u.1 0)
      (integrable_const 1) (htI.const_mul 2), integral_const_mul, ht]
    simp [integral_const,probReal_univ]
  linarith

theorem stapleTrace_sq_mean (a : SU2) : ∫ u, stapleTrace a u^2 ∂su2Haar = (1:ℝ)/4 := by
  unfold stapleTrace
  rw [integral_su2Haar_mul_left a (fun u => SU2.normTrace u^2)]
  exact trace_sq_mean

/-- Left differentiation along the actual quaternion group rotations. -/
def axisDeriv (i : Fin 3) (f : SU2 → ℝ) (u : SU2) : ℝ :=
  deriv (fun t : ℝ => f (rotPath i t*u)) 0

/-- Actual positive (minus) round-link Laplace differential expression. -/
def linkLaplace (f : SU2 → ℝ) (u : SU2) : ℝ :=
  - ∑ i : Fin 3, axisDeriv i (axisDeriv i f) u

theorem staple_axisDeriv (a : SU2) (i : Fin 3) (u : SU2) :
    axisDeriv i (stapleTrace a) u = stapleGrad a i u :=
  (stapleTrace_hasDeriv a u i).deriv

theorem staple_laplace (a u : SU2) :
    linkLaplace (stapleTrace a) u = 3*stapleTrace a u := by
  unfold linkLaplace
  have h (i : Fin 3) : axisDeriv i (stapleTrace a) = stapleGrad a i := funext (staple_axisDeriv a i)
  simp_rw [h]
  unfold axisDeriv
  simp_rw [(stapleGrad_hasDeriv a u _).deriv]
  simp [nsmul_eq_mul]

/-- Twice differentiable actual left-rotation state (the derivatives are
witnessed, not assumed in the commutator identity). -/
structure TwiceState where
  wave : SU2 → ℝ
  first : Fin 3 → SU2 → ℝ
  second : Fin 3 → SU2 → ℝ
  cont : Continuous wave
  first_cont : ∀ i, Continuous (first i)
  second_cont : ∀ i, Continuous (second i)
  first_eq : ∀ i u, HasDerivAt (fun t : ℝ => wave (rotPath i t*u)) (first i u) 0
  second_eq : ∀ i u, HasDerivAt (fun t : ℝ => first i (rotPath i t*u)) (second i u) 0

theorem TwiceState.axis (f : TwiceState) (i : Fin 3) :
    axisDeriv i f.wave = f.first i :=
  funext fun u => (f.first_eq i u).deriv

theorem TwiceState.laplace (f : TwiceState) (u : SU2) :
    linkLaplace f.wave u = -∑ i : Fin 3, f.second i u := by
  unfold linkLaplace
  simp_rw [f.axis]
  unfold axisDeriv
  simp_rw [(f.second_eq _ _).deriv]

/-- Multiplication by the actual plaquette trace, with genuine first and
second left-rotation derivatives. -/
def TwiceState.traceMul (a : SU2) (f : TwiceState) : TwiceState where
  wave := fun u => stapleTrace a u*f.wave u
  first := fun i u => stapleGrad a i u*f.wave u+stapleTrace a u*f.first i u
  second := fun i u => -stapleTrace a u*f.wave u+2*stapleGrad a i u*f.first i u+
    stapleTrace a u*f.second i u
  cont := (stapleTrace_cont a).mul f.cont
  first_cont := fun i => ((stapleGrad_cont a i).mul f.cont).add ((stapleTrace_cont a).mul (f.first_cont i))
  second_cont := fun i => (((stapleTrace_cont a).neg.mul f.cont).add
    ((continuous_const.mul (stapleGrad_cont a i)).mul (f.first_cont i))).add
      ((stapleTrace_cont a).mul (f.second_cont i))
  first_eq := fun i u => by
    have hh := (stapleTrace_hasDeriv a u i).mul (f.first_eq i u)
    have hzero : rotPath i 0 = 1 := by
      apply Subtype.ext; funext j
      change (rotPath i 0).1 j = SU2.qone j
      fin_cases i <;> fin_cases j <;> simp [rotPath, SU2.qone]
    refine hh.congr_deriv ?_
    simp only [hzero,one_mul]
  second_eq := fun i u => by
    have hh := ((stapleGrad_hasDeriv a u i).mul (f.first_eq i u)).add
      ((stapleTrace_hasDeriv a u i).mul (f.second_eq i u))
    have hzero : rotPath i 0 = 1 := by
      apply Subtype.ext; funext j
      change (rotPath i 0).1 j = SU2.qone j
      fin_cases i <;> fin_cases j <;> simp [rotPath, SU2.qone]
    refine hh.congr_deriv ?_
    simp only [hzero,one_mul]
    ring

/-- Exact non-Abelian selected-link commutator, the local differential identity
behind the strong-coupling non-vacuum plaquette band. -/
theorem staple_commutator (a : SU2) (f : TwiceState) (u : SU2) :
    linkLaplace (f.traceMul a).wave u - stapleTrace a u*linkLaplace f.wave u =
      3*stapleTrace a u*f.wave u - 2*∑ i : Fin 3, stapleGrad a i u*f.first i u := by
  rw [(f.traceMul a).laplace, f.laplace]
  simp only [TwiceState.traceMul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Pointwise squared commutator remainder controlled by the true local
electric gradient, not by the full volume's magnetic operator norm. -/
theorem staple_commutator_remainder (a : SU2) (f : TwiceState) (u : SU2) :
    (linkLaplace (f.traceMul a).wave u - stapleTrace a u*linkLaplace f.wave u -
      3*stapleTrace a u*f.wave u)^2 ≤ 4*∑ i : Fin 3, (f.first i u)^2 := by
  rw [staple_commutator]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin 3 => stapleGrad a i u) (fun i => f.first i u)
  have hb := mul_le_mul_of_nonneg_right (stapleGrad_sq_le a u)
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (f.first i u))
  nlinarith

end YMMassGap.QuantumRigidity.SU2PlaquetteComm
