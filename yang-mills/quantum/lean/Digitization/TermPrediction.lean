module

public import Digitization.OperatorLiebRobinson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open scoped InnerProductSpace
open Finset Set Filter Topology
open Digitization.AgmonWeight Digitization.LocalPrediction Digitization.HardWall

namespace Digitization.OperatorLiebRobinson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M P : ℕ}

def termBall (d : Fin M → ℕ) (n : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun e => d e ≤ n

def magneticGroup (sys : ShellSystem H M P) (owner : Fin P → Fin M) (e : Fin M) : H →L[ℂ] H :=
  (sys.g ^ 2)⁻¹ • ∑ p ∈ Finset.univ.filter (fun p => owner p = e), sys.V p

def evolution (A : H →L[ℂ] H) (t : ℝ) :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)

def LocalTermPrediction : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M P : ℕ} (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win] (E R : ℝ), 0 ≤ E → 0 ≤ R →
    (∀ ψ ∈ Win, sys.A ψ ∈ Win) → (∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖) →
    ∀ owner : Fin P → Fin M, (∀ p, owner p ∈ sys.supp p) →
    let T := fun e => sys.T e + magneticGroup sys owner e
    let C := fun e => cappedKin sys e R + magneticGroup sys owner e
    ∀ (adj : Fin M → Finset (Fin M)) (Δ : ℕ), (∀ e, (adj e).card ≤ Δ) →
    (∀ e f, f ∉ adj e → Commute (T e) (C f) ∧ Commute (C e) (C f)) →
    ∀ (O : H →L[ℂ] H), IsSelfAdjoint O → ‖O‖ ≤ 1 →
    ∀ d : Fin M → ℕ, (∀ e, 0 < d e → Commute (T e) O ∧ Commute (C e) O) →
    (∀ e, ∀ f ∈ adj e, d e ≤ d f + 1) →
    ∀ (n : ℕ) (ψ : H), ψ ∈ Win → ‖ψ‖ = 1 → ∀ t : ℝ, 0 ≤ t →
    let A := ∑ e, sys.T e + (sys.g ^ 2)⁻¹ • ∑ p, sys.V p
    let U := evolution A
    let V := evolution (∑ e ∈ termBall d (n+1), C e)
    let a := sys.agmonAlpha
    let L := Real.sqrt 2 * (2 + 12 / a + 576 / a ^ 2) * Real.exp (2*a*(E + (sys.C0 + 1)))
    let δ := (a / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)
    let b := (sys.g ^ 2)⁻¹ * (sys.kMax * 2 : ℝ)
    let J := R ^ 2 + b
    let ringError := 2 * J * t * ((termBall d (n+1) \ termBall d n).card : ℝ) *
      Real.exp (2 * Real.exp 1 * J * Δ * t - ((n+1 : ℕ) : ℝ))
    |(⟪U t ψ, O (U t ψ)⟫_ℂ - ⟪ψ, (V (-t) * O * V t) ψ⟫_ℂ).re| ≤
      2 * t * (((termBall d (n+1)).card : ℝ) * (L * Real.exp (-δ)) +
        ((termBall d (n+2) \ termBall d (n+1)).card : ℝ) * (L + b) * ringError)

private lemma grouped_sum (sys : ShellSystem H M P) (owner : Fin P → Fin M) :
    ∑ e, magneticGroup sys owner e = (sys.g ^ 2)⁻¹ • ∑ p, sys.V p := by
  simp only [magneticGroup, ← Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

private lemma grouped_sa (sys : ShellSystem H M P) (owner : Fin P → Fin M) (e : Fin M) :
    IsSelfAdjoint (magneticGroup sys owner e) := by
  rw [magneticGroup, IsSelfAdjoint, star_smul, star_trivial, star_sum]
  exact congrArg _ (sum_congr rfl fun p _ => (sys.V_sa p).star_eq)

private lemma grouped_norm (sys : ShellSystem H M P) (owner : Fin P → Fin M)
    (ho : ∀ p, owner p ∈ sys.supp p) (e : Fin M) :
    ‖magneticGroup sys owner e‖ ≤ (sys.g ^ 2)⁻¹ * (sys.kMax * 2 : ℝ) := by
  let s := Finset.univ.filter fun p => owner p = e
  have hc : s.card ≤ sys.kMax := by
    refine le_trans (Finset.card_le_card ?_) (sys.hdeg e)
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2 ▸ ho p⟩
  rw [magneticGroup, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  calc
    _ ≤ ∑ _p ∈ s, (2 : ℝ) := sum_le_sum fun p _ => sys.V_norm p
    _ = s.card * (2 : ℝ) := by simp
    _ ≤ _ := by gcongr

private lemma evolved_window (sys : ShellSystem H M P) (W : Submodule ℂ H)
    [FiniteDimensional ℂ W] (hinv : ∀ ψ ∈ W, sys.A ψ ∈ W) (s : ℝ) (ψ : H) (hψ : ψ ∈ W) :
    evolution ((∑ e, sys.T e) + (sys.g ^ 2)⁻¹ • ∑ p, sys.V p) s ψ ∈ W := by
  let A := (∑ e, sys.T e) + (sys.g ^ 2)⁻¹ • ∑ p, sys.V p
  let c := -Complex.I * (s : ℂ)
  have hi : ∀ φ ∈ W, A φ ∈ W := by
    intro φ hφ
    have h : A φ = sys.A φ + (sys.E0 : ℂ) • φ := by
      change (∑ e, sys.T e) φ + (sys.g ^ 2)⁻¹ • (∑ p, sys.V p) φ = _
      rw [clm_sum_apply, clm_sum_apply, sys.A_def, clm_real_smul_eq_complex sys.E0]
      abel
    rw [h]
    exact W.add_mem (hinv φ hφ) (W.smul_mem _ hφ)
  have hp (k : ℕ) : ((c • A) ^ k) ψ ∈ W := by
    induction k with
    | zero => simpa using hψ
    | succ k ih =>
      rw [pow_succ', clm_mul_apply, clm_smul_apply]
      exact W.smul_mem _ (hi _ ih)
  have hs : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((c • A) ^ k) ψ)
      (NormedSpace.exp (c • A) ψ) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • A)
    simpa [ContinuousLinearMap.apply_apply, clm_smul_apply] using
      (ContinuousLinearMap.apply ℂ H ψ).hasSum h
  exact W.isClosed_of_finiteDimensional.mem_of_tendsto hs.tendsto_sum_nat
    (Eventually.of_forall fun _ => W.sum_mem fun k _ => W.smul_mem _ (hp k))

private lemma ball_comm {T C : Fin M → H →L[ℂ] H} {O : H →L[ℂ] H}
    {adj : Fin M → Finset (Fin M)} {d : Fin M → ℕ}
    (hfar : ∀ e f, f ∉ adj e → Commute (T e) (C f) ∧ Commute (C e) (C f))
    (hO : ∀ e, 0 < d e → Commute (T e) O ∧ Commute (C e) O)
    (hstep : ∀ e, ∀ f ∈ adj e, d e ≤ d f + 1)
    (n : ℕ) (e : Fin M) (he : n+1 < d e) (s : ℝ) :
    let U := evolution (∑ f ∈ termBall d n, C f)
    Commute (T e) (U (-s) * O * U s) := by
  intro U
  have h : Commute (T e) (∑ f ∈ termBall d n, C f) := by
    refine Commute.sum_right _ _ _ fun f hf => (hfar e f ?_).1
    have hl := (mem_filter.mp hf).2
    exact fun h => (not_le_of_gt he) ((hstep e f h).trans (Nat.succ_le_succ hl))
  exact ((comm_exp_of_comm h.symm _).symm.mul_right (hO e (by omega)).1).mul_right
    (comm_exp_of_comm h.symm _).symm

private lemma ball_sa (C : Fin M → H →L[ℂ] H) (hc : ∀ e, IsSelfAdjoint (C e))
    (s : Finset (Fin M)) : IsSelfAdjoint (∑ e ∈ s, C e) := by
  rw [IsSelfAdjoint, star_sum]
  exact sum_congr rfl fun e _ => (hc e).star_eq

private lemma ball_locality (C : Fin M → H →L[ℂ] H) (O : H →L[ℂ] H)
    (J : ℝ) (hJ : 0 ≤ J) (hc : ∀ e, IsSelfAdjoint (C e)) (hb : ∀ e, ‖C e‖ ≤ J)
    (adj : Fin M → Finset (Fin M)) (Δ : ℕ) (hdeg : ∀ e, (adj e).card ≤ Δ)
    (hfar : ∀ e f, f ∉ adj e → Commute (C e) (C f)) (hO : ‖O‖ ≤ 1)
    (d : Fin M → ℕ) (hcO : ∀ e, 0 < d e → Commute (C e) O)
    (hstep : ∀ e, ∀ f ∈ adj e, d e ≤ d f + 1)
    (n : ℕ) (s t : ℝ) (hs : s ∈ Icc 0 t) :
    let U := evolution (∑ e ∈ termBall d (n+1), C e)
    let V := evolution (∑ e ∈ termBall d n, C e)
    ‖U (-s) * O * U s - V (-s) * O * V s‖ ≤
      2 * J * t * ((termBall d (n+1) \ termBall d n).card : ℝ) *
        Real.exp (2 * Real.exp 1 * J * Δ * t - ((n+1 : ℕ) : ℝ)) := by
  let outer := termBall d (n+1)
  let core := termBall d n
  let shell := outer \ core
  let W := fun (e : Fin M) (_ : ℝ) => if e ∈ outer then C e else 0
  have hw (e : Fin M) (r : ℝ) : IsSelfAdjoint (W e r) := by
    unfold W; split
    · exact hc e
    · exact IsSelfAdjoint.zero _
  have hn (e : Fin M) (r : ℝ) : ‖W e r‖ ≤ J := by
    unfold W; split
    · exact hb e
    · simpa only [norm_zero] using hJ
  have hcomm (e f : Fin M) (hf : f ∉ adj e) (r u : ℝ) : Commute (W f r) (W e u) := by
    unfold W
    split_ifs <;> first | exact (hfar e f hf).symm | exact Commute.zero_left _ | exact Commute.zero_right _
  have hop (e : Fin M) (he : e ∉ termBall d 0) (u : ℝ) : Commute O (W e u) := by
    unfold W; split
    · exact (hcO e (by simp [termBall] at he; omega)).symm
    · exact Commute.zero_right _
  have hh := operator_lieb_robinson_restriction W J hJ (fun e => continuous_const) hw hn
    adj Δ hdeg hcomm O (termBall d 0) shellᶜ d hop
    (fun e he => Nat.eq_zero_of_le_zero (mem_filter.mp he).2) hstep s 0 hs.1
  have hfull (r : ℝ) : ∑ e, W e r = ∑ e ∈ outer, C e := by
    simp [W]
  have hsub (r : ℝ) : ∑ e ∈ shellᶜ, W e r = ∑ e ∈ core, C e := by
    unfold W
    rw [← sum_filter]
    congr 1
    ext e
    simp [shell, outer, core, termBall]
    omega
  have hsum : ∑ e ∈ shell, Real.exp (2 * Real.exp 1 * J * Δ * s - (d e : ℝ)) =
      (shell.card : ℝ) * Real.exp (2 * Real.exp 1 * J * Δ * s - ((n+1 : ℕ) : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    have he' : d e = n + 1 := by
      simp [shell, outer, core, termBall] at he
      omega
    rw [he']
  simp only [hfull, hsub, compl_compl, sub_zero, hsum, heisenbergProp,
    dysonProp_const _ (ball_sa C hc outer), dysonProp_const _ (ball_sa C hc core), zero_sub] at hh
  intro U V
  refine hh.trans ?_
  change _ ≤ 2 * J * t * (shell.card : ℝ) * Real.exp _
  rw [← mul_assoc]
  have hst := hs.2
  have hs0 := hs.1
  have ht0 := hs0.trans hst
  have hoff : 2 * ‖O‖ ≤ 2 := by linarith
  gcongr

theorem noncommuting_local_prediction : LocalTermPrediction := by
  intro H _ _ _ M P sys Win _ E R hE hR hinv hnorm owner ho T C adj Δ hd hfar
    O hOsa hO d hop hstep n ψ hψ hψn t ht A U V a L δ b J ringError
  let Λ := termBall d (n+1)
  let S := termBall d (n+2)
  let B := ∑ e ∈ Λ, C e
  let W := evolution (∑ e ∈ termBall d n, C e)
  let τ := fun s => W (-s) * O * W s
  have hsT (e) : IsSelfAdjoint (T e) := (sys.T_sa e).add (grouped_sa sys owner e)
  have hsC (e) : IsSelfAdjoint (C e) := (cappedKin_sa sys e R).add (grouped_sa sys owner e)
  have hsum : ∑ e, T e = A := by
    unfold T
    rw [sum_add_distrib, grouped_sum]
  have hA : IsSelfAdjoint A := by
    rw [← hsum]
    exact ball_sa T hsT univ
  have hB := ball_sa C hsC Λ
  let Ug := boundedUnitaryGroup A hA
  let Ur := boundedUnitaryGroup B hB
  have hdiff : A - B = ∑ e ∈ Λ, (T e - C e) + ∑ e ∈ Λᶜ, T e := by
    unfold B
    rw [← hsum, ← sum_add_sum_compl Λ T, sum_sub_distrib]
    abel
  have sub : Λ ⊆ S := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2.trans (Nat.le_succ _)⟩
  refine weak_duhamel_local_comparison A B O T C Ug Ur hA hB hOsa hsT hsC Λ S sub hdiff
    τ hO ?_ ?_ ψ hψn t ht (L * Real.exp (-δ)) (L + b) ringError ?_ ?_ ?_
  · intro e he s
    exact ball_comm hfar hop hstep (n+1) e (by simpa [S, termBall] using he) s
  · intro e he s
    exact ball_comm hfar hop hstep n e (by simpa [Λ, termBall] using (mem_sdiff.mp he).2) s
  · intro e _ s _
    have h := (sys.single_link_moment_and_excess_tail Win E hE hinv hnorm e R hR
      (Ug.U s ψ) (evolved_window sys Win hinv s ψ hψ)).2.1
    rw [Ug.unitary_norm s ψ, hψn, mul_one, ← Complex.ofReal_pow] at h
    have hc : T e - C e = sys.T e - cappedKin sys e R := add_sub_add_right_eq_sub _ _ _
    rw [hc, T_sub_cappedKin sys e R, clm_mul_apply]
    unfold L δ
    rw [mul_assoc _ (Real.exp _) _, ← Real.exp_add, ← sub_eq_add_neg]
    exact h
  · intro e _ s _
    have h := (sys.single_link_moment_and_excess_tail Win E hE hinv hnorm e R hR
      (Ug.U s ψ) (evolved_window sys Win hinv s ψ hψ)).1
    rw [Ug.unitary_norm s ψ, hψn, mul_one] at h
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    refine ((magneticGroup sys owner e).le_opNorm _).trans ?_
    rw [Ug.unitary_norm s ψ, hψn, mul_one]
    exact grouped_norm sys owner ho e
  · intro s hs
    have hJ : 0 ≤ J := by unfold J b; positivity
    have hCn (e) : ‖C e‖ ≤ J :=
      (norm_add_le _ _).trans (add_le_add (cappedKin_norm_le sys e) (grouped_norm sys owner ho e))
    exact ball_locality C O J hJ hsC hCn adj Δ hd (fun e f hf => (hfar e f hf).2)
      hO d (fun e he => (hop e he).2) hstep n s t hs

end Digitization.OperatorLiebRobinson
