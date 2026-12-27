module

public import MassGap.Lattice.Wilson4D
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators
open MeasureTheory Set Real Filter Topology

namespace YMMassGap.QuantumRigidity.SU2ElectricPacket

/-- Actual unit left rotation; same quaternion rotation as
`MasterAssembly.SU2SchwingerDyson.rotPath`. The basic private calculus
lemmas below reproduce the repository's `LoopEquations`/`ClassKernel`
identity at the lighter Haar import boundary. -/
def rotPath (i : Fin 3) (t : ℝ) : SU2 :=
  ⟨fun k => if k = 0 then Real.cos t else if k = i.succ then Real.sin t else 0, by
    fin_cases i <;> simp [Real.cos_sq_add_sin_sq]⟩

private theorem rotPath_add (i : Fin 3) (t s : ℝ) :
    rotPath i (t + s) = rotPath i s * rotPath i t := by
  apply Subtype.ext; funext k
  change (rotPath i (t + s)).1 k = SU2.qmul (rotPath i s).1 (rotPath i t).1 k
  fin_cases i <;> fin_cases k <;>
    simp [rotPath, SU2.qmul, Real.cos_add, Real.sin_add] <;> ring

private lemma rotPath_zero (i : Fin 3) : rotPath i 0 = 1 := by
  apply Subtype.ext; funext k
  change (rotPath i 0).1 k = SU2.qone k
  fin_cases i <;> fin_cases k <;> simp [rotPath, SU2.qone]
private lemma integrable_su2 {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma rotPath_left_deriv (i : Fin 3) (u : SU2) (k : Fin 4) :
    HasDerivAt (fun t : ℝ => (rotPath i t * u).1 k) (SU2.qmul (fun l => if l = i.succ then 1 else 0) u.1 k) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have key : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => Real.cos t * a + Real.sin t * b) b 0 := fun a b => by
    exact ((hc.mul_const a).add (hs.mul_const b)).congr_deriv (by ring)
  have hfun : (fun t : ℝ => (rotPath i t * u).1 k) = fun t => Real.cos t * u.1 k +
      Real.sin t * SU2.qmul (fun l => if l = i.succ then 1 else 0) u.1 k := by
    funext t
    change SU2.qmul (rotPath i t).1 u.1 k = _
    fin_cases i <;> fin_cases k <;> simp [rotPath, SU2.qmul] <;> ring
  rw [hfun]
  exact key _ _

private theorem su2Haar_left_ibp (i : Fin 3) {G G' : SU2 → ℝ}
    (hG : Continuous G) (hG' : Continuous G')
    (hderiv : ∀ u : SU2, HasDerivAt (fun t : ℝ => G (rotPath i t * u)) (G' u) 0) :
    ∫ u : SU2, G' u ∂su2Haar = 0 := by
  have hderiv_all : ∀ (u : SU2) (t : ℝ),
      HasDerivAt (fun s : ℝ => G (rotPath i s * u)) (G' (rotPath i t * u)) t := by
    intro u t
    have hst : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hshift : HasDerivAt (fun s : ℝ => G (rotPath i (s - t) * (rotPath i t * u)))
        (G' (rotPath i t * u)) t := by
      have h0 : HasDerivAt (fun s : ℝ => G (rotPath i s * (rotPath i t * u)))
          (G' (rotPath i t * u)) (t - t) := by
        simpa only [sub_self] using hderiv (rotPath i t * u)
      simpa only [Function.comp_def, mul_one] using
        HasDerivAt.comp (h₂ := fun s : ℝ => G (rotPath i s * (rotPath i t * u)))
          (h := fun s : ℝ => s - t) t h0 hst
    have heq : (fun s : ℝ => G (rotPath i (s - t) * (rotPath i t * u))) =
        fun s : ℝ => G (rotPath i s * u) := by
      funext s
      rw [← mul_assoc, ← rotPath_add, add_sub_cancel]
    rwa [heq] at hshift
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG'.continuousOn
  have hbound : ∀ (u : SU2) (t : ℝ), ‖G' (rotPath i t * u)‖ ≤ C := fun u t =>
    hC (rotPath i t * u) (mem_univ _)
  have hF_const : ∀ t : ℝ, ∫ u : SU2, G (rotPath i t * u) ∂su2Haar = ∫ u : SU2, G u ∂su2Haar :=
    fun t => integral_su2Haar_mul_left (rotPath i t) G
  have hderiv_zero : HasDerivAt (fun t : ℝ => ∫ u : SU2, G (rotPath i t * u) ∂su2Haar) 0 0 := by
    have heq : (fun t : ℝ => ∫ u : SU2, G (rotPath i t * u) ∂su2Haar) =
        fun _ => ∫ u : SU2, G u ∂su2Haar := funext hF_const
    rw [heq]; exact hasDerivAt_const 0 _
  have hderiv_int :
      HasDerivAt (fun t : ℝ => ∫ u : SU2, G (rotPath i t * u) ∂su2Haar)
        (∫ u : SU2, G' u ∂su2Haar) 0 := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := su2Haar)
      (F := fun t u => G (rotPath i t * u))
      (F' := fun t u => G' (rotPath i t * u))
      (bound := fun _ => C)
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Eventually.of_forall fun t => (hG.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      ((hG.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hG'.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun u t _ => hbound u t)
      (integrable_const C)
      (Eventually.of_forall fun u t _ => hderiv_all u t)
    simpa only [rotPath_zero, one_mul] using h.2
  exact hderiv_int.unique hderiv_zero


/-- Polynomial Haar moments of the true normalized SU(2) Haar measure. -/
def packetMoment (n : ℕ) : ℝ :=
  ∫ u : SU2, (1 + u.1 0) ^ n ∂su2Haar

private theorem contpow (n : ℕ) :
    Continuous (fun u : SU2 => (1 + u.1 0) ^ n) :=
  (continuous_const.add (continuous_su2_coord 0)).pow n

private theorem dcoord0 (i : Fin 3) (u : SU2) :
    HasDerivAt (fun t : ℝ => (rotPath i t * u).1 0) (-(u.1 i.succ)) 0 := by
  convert rotPath_left_deriv i u 0 using 1
  fin_cases i <;> simp [SU2.qmul]

private theorem dcoordi (i : Fin 3) (u : SU2) :
    HasDerivAt (fun t : ℝ => (rotPath i t * u).1 i.succ) (u.1 0) 0 := by
  convert rotPath_left_deriv i u i.succ using 1
  fin_cases i <;> simp [SU2.qmul]

private theorem sphere_sum (u : SU2) :
    (∑ i : Fin 3, (u.1 i.succ)^2) = 1 - (u.1 0)^2 := by
  have h := u.2
  simp [Fin.sum_univ_succ]
  linarith

theorem packetMoment_zero : packetMoment 0 = 1 := by
  simp [packetMoment, integral_const, probReal_univ]

/-- Exact, analytic shifted Haar-moment recurrence, by invariant integration by parts. -/
theorem packetMoment_step (n : ℕ) :
    ((n : ℝ) + 3) * packetMoment (n+1) = (2*(n : ℝ)+3) * packetMoment n := by
  cases n with
  | zero =>
    have ht : ∫ u : SU2, u.1 0 ∂su2Haar = 0 := integral_su2Haar_normTrace
    simp [packetMoment, integral_add (integrable_const _) (integrable_su2 (continuous_su2_coord 0)),
      probReal_univ, ht]
  | succ k =>
    let F (i : Fin 3) (u : SU2) : ℝ :=
      u.1 0 * (1 + u.1 0)^(k+1) - ((k:ℝ)+1) * (u.1 i.succ)^2 * (1 + u.1 0)^k
    have hc (i : Fin 3) : Continuous (F i) :=
      ((continuous_su2_coord 0).mul (contpow (k+1))).sub
        ((continuous_const.mul ((continuous_su2_coord i.succ).pow 2)).mul (contpow k))
    have hz (i : Fin 3) : ∫ u : SU2, F i u ∂su2Haar = 0 := by
      apply su2Haar_left_ibp i (G := fun u => u.1 i.succ * (1 + u.1 0)^(k+1))
        ((continuous_su2_coord i.succ).mul (contpow (k+1))) (hc i)
      intro u
      have hh := (dcoordi i u).mul (((dcoord0 i u).const_add 1).pow (k+1))
      have hzero : rotPath i 0 = 1 := rotPath_zero i
      refine hh.congr_deriv ?_
      simp only [Pi.pow_apply, hzero, one_mul, F, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    have hs : (∫ u : SU2, (∑ i : Fin 3, F i u) ∂su2Haar) = 0 := by
      rw [integral_finsetSum]
      · simp [hz]
      · intro i hi
        exact integrable_su2 (hc i)
    have hpt : (fun u : SU2 => ∑ i : Fin 3, F i u) =
        fun u => ((k:ℝ)+4) * (1+u.1 0)^(k+2) -
          (2*(k:ℝ)+5) * (1+u.1 0)^(k+1) := by
      funext u
      have h := sphere_sum u
      simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [h]
      have hpow : (1 + u.1 0)^(k+2) = (1 + u.1 0)^k * (1+u.1 0)^2 := by
        rw [pow_add]
      rw [hpow, pow_succ (1+u.1 0) k]
      ring
    rw [hpt, integral_sub ((integrable_su2 (contpow (k+2))).const_mul _)
      ((integrable_su2 (contpow (k+1))).const_mul _), integral_const_mul, integral_const_mul] at hs
    simp only [packetMoment, Nat.cast_succ]
    linarith

theorem packetMoment_pos (n : ℕ) : 0 < packetMoment n := by
  induction n with
  | zero => rw [packetMoment_zero]; norm_num
  | succ n ih =>
    have h := packetMoment_step n
    have hpos : 0 < (2*(n:ℝ)+3)*packetMoment n := mul_pos (by positivity) ih
    have hm : 0 < ((n:ℝ)+3)*packetMoment (n+1) := by rw [h]; exact hpos
    exact pos_of_mul_pos_right hm (by positivity : 0 ≤ (n:ℝ)+3)

/-- True radial unit packet, not a numerically certified approximation. -/
def packet (m : ℕ) (u : SU2) : ℝ :=
  (1 + u.1 0)^m / Real.sqrt (packetMoment (2*m))

theorem packet_continuous (m : ℕ) : Continuous (packet m) :=
  (contpow m).div_const _

private theorem packet_sq (m : ℕ) (u : SU2) :
    packet m u ^ 2 = (1 + u.1 0)^(2*m) / packetMoment (2*m) := by
  rw [packet, div_pow, Real.sq_sqrt (packetMoment_pos (2*m)).le, ← pow_mul, Nat.mul_comm]

theorem packet_normalized (m : ℕ) :
    ∫ u : SU2, packet m u ^ 2 ∂su2Haar = 1 := by
  simp_rw [packet_sq]
  rw [integral_div]
  exact div_self (packetMoment_pos (2*m)).ne'

/-- Exact Haar expectation of the identity-centered packet. -/
theorem packet_mean (m : ℕ) :
    (∫ u : SU2, u.1 0 * packet m u ^ 2 ∂su2Haar) = (2*(m:ℝ))/(2*(m:ℝ)+3) := by
  simp_rw [packet_sq, ← mul_div_assoc]
  rw [integral_div]
  have hfun : (fun u : SU2 => u.1 0 * (1 + u.1 0)^(2*m)) =
      fun u => (1 + u.1 0)^(2*m+1) - (1 + u.1 0)^(2*m) := by
    funext u; rw [pow_succ]; ring
  rw [hfun, integral_sub (integrable_su2 (contpow (2*m+1))) (integrable_su2 (contpow (2*m)))]
  change (packetMoment (2*m+1) - packetMoment (2*m)) / packetMoment (2*m) = _
  have h := packetMoment_step (2*m)
  push_cast at h
  field_simp [ne_of_gt (packetMoment_pos (2*m)), show 2*(m:ℝ)+3 ≠ 0 by positivity]
  nlinarith


/-- All imaginary quaternion means vanish by exact Haar inversion symmetry. -/
theorem packet_imag_mean (m : ℕ) (i : Fin 3) :
    ∫ u : SU2, u.1 i.succ * packet m u^2 ∂su2Haar = 0 := by
  have hh := integral_su2Haar_inv (fun u => u.1 i.succ * packet m u^2)
  have heq : (fun u : SU2 => (u⁻¹).1 i.succ * packet m (u⁻¹) ^ 2) =
      fun u => -(u.1 i.succ * packet m u^2) := by
    funext u
    have h0 : (u⁻¹).1 0 = u.1 0 := rfl
    have hi : (u⁻¹).1 i.succ = -u.1 i.succ := by
      change SU2.qconj u.1 i.succ = _
      fin_cases i <;> rfl
    simp only [packet, h0, hi]
    ring
  rw [heq, integral_neg] at hh
  linarith

/-- Actual left-invariant derivative of the positive polynomial packet. -/
theorem packet_hasDeriv (m : ℕ) (i : Fin 3) (u : SU2) :
    HasDerivAt (fun t : ℝ => packet (m+1) (rotPath i t * u))
      (-((m:ℝ)+1) * u.1 i.succ * (1+u.1 0)^m /
        Real.sqrt (packetMoment (2*(m+1)))) 0 := by
  have hh := (((dcoord0 i u).const_add 1).pow (m+1)).div_const (Real.sqrt (packetMoment (2*(m+1))))
  have hzero : rotPath i 0 = 1 := rotPath_zero i
  refine hh.congr_deriv ?_
  simp only [hzero, one_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- The round S³ electric Dirichlet form, defined by derivatives in all three actual left rotations. -/
def dirichlet (f : SU2 → ℝ) : ℝ :=
  ∫ u : SU2, ∑ i : Fin 3, (deriv (fun t : ℝ => f (rotPath i t * u)) 0)^2 ∂su2Haar

/-- Exact kinetic energy of the normalized global polynomial packet. -/
theorem packet_dirichlet (m : ℕ) :
    dirichlet (packet (m+1)) = 3*((m:ℝ)+1)^2/(4*((m:ℝ)+1)+1) := by
  unfold dirichlet
  simp_rw [(packet_hasDeriv m _ _).deriv]
  have hpt : (fun u : SU2 => ∑ i : Fin 3,
      (-((m:ℝ)+1) * u.1 i.succ * (1+u.1 0)^m /
        Real.sqrt (packetMoment (2*(m+1))))^2) =
      fun u => (((m:ℝ)+1)^2 / packetMoment (2*(m+1))) *
        (2*(1+u.1 0)^(2*m+1) - (1+u.1 0)^(2*m+2)) := by
    funext u
    simp only [div_pow, Real.sq_sqrt (packetMoment_pos (2*(m+1))).le, mul_pow, Even.neg_pow (by decide : Even 2)]
    rw [← Finset.sum_div]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [sphere_sum]
    rw [← pow_mul, Nat.mul_comm m 2]
    have hp : (1+u.1 0)^(2*m+2) = (1+u.1 0)^(2*m)*(1+u.1 0)^2 := by rw [pow_add]
    rw [hp, pow_succ (1+u.1 0) (2*m)]
    ring
  rw [hpt, integral_const_mul, integral_sub ((integrable_su2 (contpow (2*m+1))).const_mul _)
    (integrable_su2 (contpow (2*m+2))), integral_const_mul]
  change (((m:ℝ)+1)^2 / packetMoment (2*(m+1))) *
    (2*packetMoment (2*m+1) - packetMoment (2*m+2)) = _
  rw [show 2*(m+1) = 2*m+2 by omega]
  have h := packetMoment_step (2*m+1)
  push_cast at h
  field_simp [ne_of_gt (packetMoment_pos (2*m+2)), show 4*((m:ℝ)+1)+1 ≠ 0 by positivity]
  nlinarith


/-- Bounded pole moment of true Haar, used to measure concentration without sharp caps. -/
def scaledMoment (n : ℕ) : ℝ := packetMoment n / 2^n

theorem scaledMoment_integral (n : ℕ) :
    scaledMoment n = ∫ u : SU2, ((1+u.1 0)/2)^n ∂su2Haar := by
  unfold scaledMoment packetMoment
  simp_rw [div_pow, integral_div]

theorem scaledMoment_pos (n : ℕ) : 0 < scaledMoment n := div_pos (packetMoment_pos n) (by positivity)

theorem scaledMoment_step (n : ℕ) :
    2*((n:ℝ)+3)*scaledMoment (n+1) = (2*(n:ℝ)+3)*scaledMoment n := by
  unfold scaledMoment
  rw [pow_succ]
  have h := packetMoment_step n
  field_simp
  nlinarith

/-- Sharp cubic power of the squared pole moment, directly from the exact recurrence. -/
theorem scaledMoment_cubic (n : ℕ) :
    ((n:ℝ)+2)^3 * scaledMoment n ^ 2 ≤ 8 := by
  induction n with
  | zero => norm_num [scaledMoment, packetMoment_zero]
  | succ n ih =>
    have h := scaledMoment_step n
    have h' : scaledMoment (n+1) = (2*(n:ℝ)+3)*scaledMoment n/(2*((n:ℝ)+3)) := by
      apply (eq_div_iff (by positivity : 2*((n:ℝ)+3) ≠ 0)).2
      linarith
    simp only [Nat.cast_succ]
    rw [h']
    calc
      (((n:ℝ)+1)+2)^3 * ((2*(n:ℝ)+3)*scaledMoment n/(2*((n:ℝ)+3)))^2
          ≤ ((n:ℝ)+2)^3*scaledMoment n^2 := by
        have hn : 0 ≤ (n:ℝ) := by positivity
        have hc : ((n:ℝ)+3)*(2*(n:ℝ)+3)^2 ≤ 4*((n:ℝ)+2)^3 := by nlinarith
        have hprod := mul_le_mul_of_nonneg_right hc (sq_nonneg (scaledMoment n))
        rw [div_pow, ← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < (2*((n:ℝ)+3))^2)).2
        have hmult := mul_le_mul_of_nonneg_right hprod (sq_nonneg ((n:ℝ)+3))
        nlinarith
      _ ≤ 8 := ih

/-- An orthonormal finite frame of genuine continuous functions whose span is
stable under all left translations. This includes any complete real matrix
coefficient truncation, not an assumption about pointwise density. -/
structure TranslationFrame (ι : Type*) [Fintype ι] [DecidableEq ι] where
  basis : ι → SU2 → ℝ
  continuous_basis : ∀ i, Continuous (basis i)
  ortho : ∀ i j, (∫ u : SU2, basis i u * basis j u ∂su2Haar) = if i=j then 1 else 0
  translate : ∀ (a : SU2) (c : ι → ℝ), ∃ d : ι → ℝ,
      ∀ u : SU2, (∑ i, d i * basis i u) = ∑ i, c i * basis i (a*u)

/-- For every real Haar-normalized differentiable state, a small actual trace
deficit forces large electric Dirichlet energy. The regularity assumptions are
the existence and continuity of the genuine left derivatives, not a spectral
or coercivity assumption. -/
theorem radial_uncertainty
    (f : SU2 → ℝ) (g : Fin 3 → SU2 → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hder : ∀ i u, HasDerivAt (fun t : ℝ => f (rotPath i t * u)) (g i u) 0)
    (hnorm : ∫ u : SU2, f u^2 ∂su2Haar = 1) :
    9 * (1-(∫ u : SU2, (1-u.1 0)*f u^2 ∂su2Haar))^2 ≤
      8*(∫ u : SU2, (1-u.1 0)*f u^2 ∂su2Haar)*dirichlet f := by
  let A := ∑ i : Fin 3, ∫ u : SU2, (u.1 i.succ*f u)^2 ∂su2Haar
  let C := ∑ i : Fin 3, ∫ u : SU2, (u.1 i.succ*f u)*g i u ∂su2Haar
  let K := ∑ i : Fin 3, ∫ u : SU2, (g i u)^2 ∂su2Haar
  let δ := ∫ u : SU2, (1-u.1 0)*f u^2 ∂su2Haar
  have hcA (i : Fin 3) : Continuous (fun u : SU2 => (u.1 i.succ*f u)^2) :=
    ((continuous_su2_coord i.succ).mul hf).pow 2
  have hcC (i : Fin 3) : Continuous (fun u : SU2 => (u.1 i.succ*f u)*g i u) :=
    ((continuous_su2_coord i.succ).mul hf).mul (hg i)
  have hcK (i : Fin 3) : Continuous (fun u : SU2 => (g i u)^2) := (hg i).pow 2
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hquad (z : ℝ) : 0 ≤ A*(z*z) + (2*C)*z + K := by
    have hi (i : Fin 3) :
        0 ≤ (∫ u : SU2, (u.1 i.succ*f u)^2 ∂su2Haar)*(z*z) +
          (2*(∫ u : SU2, (u.1 i.succ*f u)*g i u ∂su2Haar))*z +
          (∫ u : SU2, (g i u)^2 ∂su2Haar) := by
      have hh := integral_nonneg (μ := su2Haar)
        (f := fun u : SU2 => (z*(u.1 i.succ*f u)+g i u)^2) fun u => sq_nonneg _
      have hfun : (fun u : SU2 => (z*(u.1 i.succ*f u)+g i u)^2) =
          fun u => (z*z)*(u.1 i.succ*f u)^2 + (2*z)*((u.1 i.succ*f u)*g i u) +
            (g i u)^2 := by funext u; ring
      rw [hfun, integral_add (f := fun u : SU2 => (z*z)*(u.1 i.succ*f u)^2 + (2*z)*((u.1 i.succ*f u)*g i u))
        (g := fun u : SU2 => (g i u)^2)
        (((integrable_su2 (hcA i)).const_mul _).add ((integrable_su2 (hcC i)).const_mul _))
        (integrable_su2 (hcK i)),
        integral_add (f := fun u : SU2 => (z*z)*(u.1 i.succ*f u)^2)
          (g := fun u : SU2 => (2*z)*((u.1 i.succ*f u)*g i u))
          ((integrable_su2 (hcA i)).const_mul _) ((integrable_su2 (hcC i)).const_mul _),
        integral_const_mul, integral_const_mul] at hh
      nlinarith
    have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => hi i
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, A,C,K] using hs
  have hcs : C^2 ≤ A*K := by
    have h := discrim_le_zero hquad
    unfold discrim at h
    nlinarith
  have hAd : A ≤ 2*δ := by
    unfold A δ
    rw [← integral_finsetSum (s := Finset.univ) (fun i _ => integrable_su2 (hcA i)), ← integral_const_mul]
    apply integral_mono
    · exact integrable_su2 (continuous_finsetSum _ (fun i _ => hcA i))
    · exact integrable_su2 (continuous_const.mul ((continuous_const.sub (continuous_su2_coord 0)).mul (hf.pow 2)))
    intro u
    change (∑ i : Fin 3, (u.1 i.succ*f u)^2) ≤ 2*((1-u.1 0)*f u^2)
    simp_rw [mul_pow]
    rw [← Finset.sum_mul, sphere_sum]
    have h := mul_le_mul_of_nonneg_right (show 1-(u.1 0)^2 ≤ 2*(1-u.1 0) by nlinarith [sq_nonneg (1-u.1 0)])
      (sq_nonneg (f u))
    nlinarith
  have hIBP (i : Fin 3) :
      ∫ u : SU2, u.1 0*f u^2 + 2*((u.1 i.succ*f u)*g i u) ∂su2Haar = 0 := by
    apply su2Haar_left_ibp i (G := fun u => u.1 i.succ*f u^2)
      ((continuous_su2_coord i.succ).mul (hf.pow 2))
      (((continuous_su2_coord 0).mul (hf.pow 2)).add (continuous_const.mul (hcC i)))
    intro u
    have hh := (dcoordi i u).mul ((hder i u).pow 2)
    refine hh.congr_deriv ?_
    simp only [Pi.pow_apply, rotPath_zero, one_mul, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    change u.1 0*f u^2 + u.1 i.succ*(2*f u*g i u) = _
    change _ = u.1 0*f u^2 + 2*((u.1 i.succ*f u)*g i u)
    ring
  have htrace : (∫ u : SU2, u.1 0*f u^2 ∂su2Haar) = 1-δ := by
    unfold δ
    have hfun : (fun u : SU2 => (1-u.1 0)*f u^2) = fun u => f u^2-u.1 0*f u^2 := by
      funext u; ring
    rw [hfun, integral_sub (f := fun u : SU2 => f u^2) (g := fun u : SU2 => u.1 0*f u^2)
      (integrable_su2 (hf.pow 2))
      (integrable_su2 ((continuous_su2_coord 0).mul (hf.pow 2))), hnorm]
    ring
  have hcTrace : 3*(1-δ) = -2*C := by
    have hi (i : Fin 3) : (1-δ) + 2*(∫ u : SU2, (u.1 i.succ*f u)*g i u ∂su2Haar)=0 := by
      have h := hIBP i
      rw [integral_add (f := fun u : SU2 => u.1 0*f u^2) (g := fun u : SU2 => 2*((u.1 i.succ*f u)*g i u))
        (integrable_su2 ((continuous_su2_coord 0).mul (hf.pow 2)))
        ((integrable_su2 (hcC i)).const_mul 2), integral_const_mul, htrace] at h
      exact h
    have h : (∑ i : Fin 3, ((1-δ) + 2*(∫ u : SU2, (u.1 i.succ*f u)*g i u ∂su2Haar))) = 0 := by
      simp only [hi, Finset.sum_const_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum] at h
    change (3:ℝ)*(1-δ)+2*C=0 at h
    linarith
  have hK : dirichlet f = K := by
    unfold dirichlet K
    simp_rw [(hder _ _).deriv]
    rw [integral_finsetSum _ (fun i _ => integrable_su2 (hcK i))]
  change 9*(1-δ)^2 ≤ 8*δ*dirichlet f
  rw [hK]
  have hmul := mul_le_mul_of_nonneg_right hAd hK0
  have hh := congrArg (fun x : ℝ => x^2) hcTrace
  nlinarith

/-- A concrete frame witness: constant modes in actual Haar L². -/
def constantFrame : TranslationFrame Unit where
  basis := fun _ _ => 1
  continuous_basis := fun _ => continuous_const
  ortho := by intro i j; cases i; cases j; simp [integral_const, probReal_univ]
  translate := by intro a c; exact ⟨c, fun _ => rfl⟩

namespace TranslationFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (W : TranslationFrame ι)

def synth (c : ι → ℝ) (u : SU2) : ℝ := ∑ i, c i * W.basis i u

def diagonal (u : SU2) : ℝ := ∑ i, (W.basis i u)^2

theorem continuous_synth (c : ι → ℝ) : Continuous (W.synth c) := by
  unfold synth
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (W.continuous_basis i))

theorem synth_norm_sq (c : ι → ℝ) :
    ∫ u : SU2, (W.synth c u)^2 ∂su2Haar = ∑ i, c i^2 := by
  classical
  have hpt : (fun u : SU2 => W.synth c u ^ 2) =
      fun u => ∑ i, ∑ j, (c i*c j)*(W.basis i u * W.basis j u) := by
    funext u
    unfold synth
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hc (i j : ι) : Continuous (fun u : SU2 => (c i*c j)*(W.basis i u * W.basis j u)) :=
    continuous_const.mul ((W.continuous_basis i).mul (W.continuous_basis j))
  rw [hpt, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, W.ortho]
      simp [mul_ite, pow_two]
    · intro j hj; exact integrable_su2 (hc i j)
  · intro i hi
    exact integrable_su2 (continuous_finsetSum _ (fun j _ => hc i j))

theorem synth_eval_bound (c : ι → ℝ) (u : SU2) :
    (W.synth c u)^2 ≤ (∑ i, c i^2)*W.diagonal u := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => W.basis i u)

theorem diagonal_nonneg (u : SU2) : 0 ≤ W.diagonal u := by
  unfold diagonal; positivity

theorem diagonal_le (x y : SU2) : W.diagonal x ≤ W.diagonal y := by
  classical
  let c : ι → ℝ := fun i => W.basis i x
  obtain ⟨d, hd⟩ := W.translate (x*y⁻¹) c
  have hval : W.synth d y = W.diagonal x := by
    have h := hd y
    simpa [synth, diagonal, c, mul_assoc, pow_two] using h
  have hdFun : W.synth d = fun u => W.synth c ((x*y⁻¹)*u) := by
    funext u; exact hd u
  have hnorm : (∑ i, d i^2) = W.diagonal x := by
    rw [← W.synth_norm_sq d, hdFun, integral_su2Haar_mul_left (x*y⁻¹) (fun u => W.synth c u^2),
      W.synth_norm_sq c]
    rfl
  have hcs := W.synth_eval_bound d y
  rw [hval, hnorm] at hcs
  by_cases hx : W.diagonal x = 0
  · rw [hx]; exact W.diagonal_nonneg y
  · have hxpos : 0 < W.diagonal x := lt_of_le_of_ne (W.diagonal_nonneg x) (Ne.symm hx)
    exact le_of_mul_le_mul_left (by simpa [pow_two] using hcs) hxpos

/-- Exact Haar reproducing-kernel diagonal, derived from translation stability. -/
theorem diagonal_eq_dim (u : SU2) : W.diagonal u = (Fintype.card ι : ℝ) := by
  classical
  have hconst : W.diagonal = fun _ => W.diagonal u := by
    funext v
    exact le_antisymm (W.diagonal_le v u) (W.diagonal_le u v)
  have heq : ∫ v : SU2, W.diagonal v ∂su2Haar = (Fintype.card ι : ℝ) := by
    unfold diagonal
    rw [integral_finsetSum]
    · simp_rw [pow_two, W.ortho]; simp
    · intro i hi; exact integrable_su2 ((W.continuous_basis i).pow 2)
  rw [hconst, integral_const, probReal_univ, one_smul] at heq
  exact heq

/-- No separately assumed `L∞` estimate: the frame hypotheses imply this exact pointwise bound. -/
theorem eval_density (c : ι → ℝ) (u : SU2) :
    W.synth c u ^ 2 ≤ (Fintype.card ι : ℝ) * (∫ v : SU2, W.synth c v ^ 2 ∂su2Haar) := by
  rw [W.synth_norm_sq c]
  simpa [W.diagonal_eq_dim u, mul_comm] using W.synth_eval_bound c u

/-- Universal observable obstruction for actual Haar states in a translation-stable
frame, with no spectral-gap hypothesis. It uses a smooth pole moment rather than
a numerical cap certificate. -/
theorem deficit_bound (c : ι → ℝ) (m : ℕ) :
    (1-(Fintype.card ι : ℝ)*scaledMoment m) *
      (∫ u : SU2, W.synth c u ^ 2 ∂su2Haar) ≤
      ((m:ℝ)/2) * (∫ u : SU2, (1-u.1 0)*W.synth c u ^ 2 ∂su2Haar) := by
  let M := ∫ u : SU2, W.synth c u ^ 2 ∂su2Haar
  let P (u : SU2) := ((1+u.1 0)/2)^m
  have hP : Continuous P := ((continuous_const.add (continuous_su2_coord 0)).div_const _).pow _
  have hC := W.continuous_synth c
  have hP0 (u : SU2) : 0 ≤ P u := by
    have h := u.2
    have h0 : -1 ≤ u.1 0 := by nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
    have hb : 0 ≤ (1 + u.1 0)/2 := by linarith
    exact pow_nonneg hb _
  have hupper : (∫ u : SU2, P u * W.synth c u ^ 2 ∂su2Haar) ≤
      ((Fintype.card ι : ℝ)*M) * scaledMoment m := by
    rw [scaledMoment_integral, ← integral_const_mul]
    apply integral_mono (integrable_su2 (hP.mul (hC.pow 2)))
      (integrable_su2 (continuous_const.mul hP))
    intro u
    have h := mul_le_mul_of_nonneg_left (W.eval_density c u) (hP0 u)
    exact (by simpa [M, mul_comm] using h)
  have hbern (u : SU2) : 1 - ((m:ℝ)/2)*(1-u.1 0) ≤ P u := by
    have h := u.2
    have h0 : -1 ≤ u.1 0 := by nlinarith [sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]
    have hb := one_add_mul_le_pow (a := (u.1 0-1)/2) (by linarith : -2 ≤ (u.1 0-1)/2) m
    rw [show 1 + (u.1 0-1)/2 = (1+u.1 0)/2 by ring] at hb
    change 1 - ((m:ℝ)/2)*(1-u.1 0) ≤ ((1+u.1 0)/2)^m
    linarith
  have hlower : M - (m:ℝ)/2 * (∫ u : SU2, (1-u.1 0)*W.synth c u^2 ∂su2Haar) ≤
      ∫ u : SU2, P u * W.synth c u^2 ∂su2Haar := by
    dsimp only [M]
    rw [← integral_const_mul]
    rw [← integral_sub (f := fun u : SU2 => W.synth c u^2)
      (g := fun u : SU2 => (m:ℝ)/2*((1-u.1 0)*W.synth c u^2))
      (integrable_su2 (hC.pow 2))
      ((integrable_su2 ((continuous_const.sub (continuous_su2_coord 0)).mul (hC.pow 2))).const_mul _)]
    apply integral_mono (integrable_su2 ((hC.pow 2).sub (continuous_const.mul
      ((continuous_const.sub (continuous_su2_coord 0)).mul (hC.pow 2)))))
      (integrable_su2 (hP.mul (hC.pow 2)))
    intro u
    have h := mul_le_mul_of_nonneg_right (hbern u) (sq_nonneg (W.synth c u))
    change W.synth c u^2 - (m:ℝ)/2*((1-u.1 0)*W.synth c u^2) ≤ P u*W.synth c u^2
    nlinarith
  change (1-(Fintype.card ι : ℝ)*scaledMoment m)*M ≤ _
  nlinarith

/-- The cubic lower bound on local Hilbert dimension. When a genuine normalized
retained state has plaquette-coordinate deficit at most 1/m, the usual local
dimension must grow at least as m^(3/2). -/
theorem cutoff_dim_cubic (c : ι → ℝ) (m : ℕ)
    (hnorm : (∫ u : SU2, W.synth c u ^ 2 ∂su2Haar) = 1)
    (hdef : (m:ℝ) * (∫ u : SU2, (1-u.1 0)*W.synth c u^2 ∂su2Haar) ≤ 1) :
    ((m:ℝ)+2)^3 ≤ 32*(Fintype.card ι : ℝ)^2 := by
  have h := W.deficit_bound c m
  rw [hnorm, mul_one] at h
  have hp : (1:ℝ)/2 ≤ (Fintype.card ι : ℝ)*scaledMoment m := by linarith
  have hc := scaledMoment_cubic m
  have hs : (1:ℝ)/4 ≤ (Fintype.card ι : ℝ)^2 * scaledMoment m^2 := by
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ)*scaledMoment m-1/2)]
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((m:ℝ)+2)^3)
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (Fintype.card ι : ℝ))
  nlinarith


/-- The same obstruction for an arbitrary plaquette staple at a fixed link fibre. -/
theorem translated_deficit_bound (c : ι → ℝ) (m : ℕ) (a : SU2) :
    (1-(Fintype.card ι : ℝ)*scaledMoment m) *
      (∫ u : SU2, W.synth c u ^ 2 ∂su2Haar) ≤
      ((m:ℝ)/2) * (∫ u : SU2, (1-(a*u).1 0)*W.synth c u ^ 2 ∂su2Haar) := by
  obtain ⟨d,hd⟩ := W.translate a⁻¹ c
  have hd' (u : SU2) : W.synth d (a*u) = W.synth c u := by
    have h := hd (a*u)
    simpa [synth, ← mul_assoc] using h
  have hm : (∫ u : SU2, W.synth d u^2 ∂su2Haar) =
      ∫ u : SU2, W.synth c u^2 ∂su2Haar := by
    rw [← integral_su2Haar_mul_left a (fun u => W.synth d u^2)]
    simp_rw [hd']
  have hb : (∫ u : SU2, (1-u.1 0)*W.synth d u^2 ∂su2Haar) =
      ∫ u : SU2, (1-(a*u).1 0)*W.synth c u^2 ∂su2Haar := by
    rw [← integral_su2Haar_mul_left a (fun u => (1-u.1 0)*W.synth d u^2)]
    simp_rw [hd']
  simpa only [hm,hb] using W.deficit_bound d m

/-- Four actual oriented quaternion link factors (chosen retained link in the
second positive slot), with arbitrary environment and full entanglement across
that product. The coefficients specify the retained link space on each fibre,
not any restriction on the remaining-link distribution. -/
theorem plaquette_product_deficit_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : X → ι → ℝ) (a b k : X → SU2) (m : ℕ)
    (hM : Integrable (fun x => ∫ u : SU2, W.synth (c x) u^2 ∂su2Haar) μ)
    (hD : Integrable (fun x => ∫ u : SU2, (1-SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹)) *
      W.synth (c x) u^2 ∂su2Haar) μ) :
    (1-(Fintype.card ι : ℝ)*scaledMoment m) *
      (∫ x, ∫ u : SU2, W.synth (c x) u^2 ∂su2Haar ∂μ) ≤
      ((m:ℝ)/2) * (∫ x, ∫ u : SU2, (1-SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹)) *
        W.synth (c x) u^2 ∂su2Haar ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hM.const_mul _) (hD.const_mul _)
  intro x
  have htrace (u : SU2) : SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹) =
      (((b x)⁻¹*(k x)⁻¹*a x)*u).1 0 := by
    change SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹) =
      SU2.normTrace (((b x)⁻¹*(k x)⁻¹*a x)*u)
    rw [show a x*u*(b x)⁻¹*(k x)⁻¹ = (a x*u)*((b x)⁻¹*(k x)⁻¹) by simp [mul_assoc],
      SU2.normTrace_mul_comm]
    simp [mul_assoc]
  simp_rw [htrace]
  exact W.translated_deficit_bound (c x) m ((b x)⁻¹*(k x)⁻¹*a x)

/-- A genuine entangled product-Haar plaquette observable obstruction:
a local deficit ≤1/m implies cubic growth of squared local Hilbert dimension. -/
theorem plaquette_product_cutoff_dim {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (c : X → ι → ℝ) (a b k : X → SU2) (m : ℕ)
    (hM : Integrable (fun x => ∫ u : SU2, W.synth (c x) u^2 ∂su2Haar) μ)
    (hD : Integrable (fun x => ∫ u : SU2, (1-SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹)) *
      W.synth (c x) u^2 ∂su2Haar) μ)
    (hnorm : (∫ x, ∫ u : SU2, W.synth (c x) u^2 ∂su2Haar ∂μ) = 1)
    (hdef : (m:ℝ) * (∫ x, ∫ u : SU2, (1-SU2.normTrace (a x*u*(b x)⁻¹*(k x)⁻¹)) *
      W.synth (c x) u^2 ∂su2Haar ∂μ) ≤ 1) :
    ((m:ℝ)+2)^3 ≤ 32*(Fintype.card ι : ℝ)^2 := by
  have h := W.plaquette_product_deficit_bound μ c a b k m hM hD
  rw [hnorm, mul_one] at h
  have hp : (1:ℝ)/2 ≤ (Fintype.card ι : ℝ)*scaledMoment m := by linarith
  have hc := scaledMoment_cubic m
  have hs : (1:ℝ)/4 ≤ (Fintype.card ι : ℝ)^2 * scaledMoment m^2 := by
    nlinarith [sq_nonneg ((Fintype.card ι : ℝ)*scaledMoment m-1/2)]
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((m:ℝ)+2)^3)
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg (Fintype.card ι : ℝ))
  nlinarith

end TranslationFrame

end YMMassGap.QuantumRigidity.SU2ElectricPacket
