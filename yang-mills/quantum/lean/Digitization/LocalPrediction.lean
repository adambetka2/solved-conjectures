module

public import Digitization.HardWall
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace
open Real Set Finset Topology Filter
open Digitization.AgmonWeight
open Digitization.HardWall

namespace Digitization.LocalPrediction

private theorem clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (v : E) :
    (A + B) v = A v + B v := rfl

private theorem clm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A B : E →L[ℂ] F) (v : E) :
    (A - B) v = A v - B v := rfl

private theorem clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (v : E) :
    (A * B) v = A (B v) := rfl

section TaylorTail

theorem taylor_term_le_half_pow {Λ : ℝ} (hΛ : 0 ≤ Λ) {m k : ℕ}
    (hm : 2 * Real.exp 1 * Λ ≤ (m : ℝ)) (hk : m ≤ k) :
    Λ ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    have hk_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hterm : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        Real.exp ((n + 1 : ℕ) : ℝ) :=
      Real.pow_div_factorial_le_exp ((n + 1 : ℕ) : ℝ) (by positivity) (n + 1)
    have hmk : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hratio : Real.exp 1 * Λ ≤ ((n + 1 : ℕ) : ℝ) / 2 := by linarith
    have hexp_pow : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ (n + 1) := by
      rw [← Real.exp_natCast_mul]; simp
    rw [hexp_pow] at hterm
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have h1 : Λ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        (Real.exp 1 * Λ) ^ (n + 1) := by
      rw [mul_pow, mul_comm (Real.exp 1 ^ (n + 1)), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hterm (pow_nonneg hΛ _)
    have h2 : (Real.exp 1 * Λ) ^ (n + 1) ≤ (((n + 1 : ℕ) : ℝ) / 2) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) hratio (n + 1)
    have h3 : Λ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
      have hrew : (((n + 1 : ℕ) : ℝ) / 2) ^ (n + 1) =
          ((n + 1 : ℕ) : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
        rw [div_eq_mul_one_div, mul_pow]
      rw [← hrew]; exact h1.trans h2
    have hpow_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by positivity
    have hrew2 : Λ ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        ((n + 1 : ℕ) : ℝ) ^ (n + 1) * (Λ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by ring
    rw [hrew2] at h3
    exact le_of_mul_le_mul_left h3 hpow_pos

theorem taylor_tail_le_two_pow {Λ : ℝ} (hΛ : 0 ≤ Λ) {m : ℕ}
    (hm : 2 * Real.exp 1 * Λ ≤ (m : ℝ)) :
    ∑' k : ℕ, Λ ^ (k + m) / ((k + m).factorial : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m := by
  have hgeom : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + m)) (2 * (1 / 2 : ℝ) ^ m) := by
    have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := h0.mul_right ((1 / 2 : ℝ) ^ m)
    have heq : (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ m := by norm_num
    rw [heq] at h1
    simpa only [pow_add] using h1
  have hterm : ∀ k : ℕ, Λ ^ (k + m) / ((k + m).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (k + m) := fun k =>
    taylor_term_le_half_pow hΛ hm (Nat.le_add_left m k)
  have hsum : Summable (fun k : ℕ => Λ ^ (k + m) / ((k + m).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hgeom.summable
  exact (hsum.tsum_le_tsum hterm hgeom.summable).trans_eq hgeom.tsum_eq

theorem exp_tail_le_exp_shift {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    ∑' k : ℕ, a ^ (k + d) / ((k + d).factorial : ℝ) ≤ Real.exp (Real.exp 1 * a - (d : ℝ)) := by
  have hterm (k : ℕ) :
      a ^ (k + d) / ((k + d).factorial : ℝ) ≤
        Real.exp (-(d : ℝ)) * ((Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ)) := by
    have h1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
    have h2 : Real.exp (-(d : ℝ)) * Real.exp 1 ^ (k + d) = Real.exp (k : ℝ) := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]
      congr 1; push_cast; ring
    have hmul : Real.exp (-(d : ℝ)) * ((Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ)) =
        Real.exp (k : ℝ) * (a ^ (k + d) / ((k + d).factorial : ℝ)) := by
      rw [mul_pow, ← h2]; ring
    rw [hmul]
    exact le_mul_of_one_le_left (by positivity) h1
  have hexp_full : HasSum (fun n : ℕ => (Real.exp 1 * a) ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp 1 * a)) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.exp 1 * a)
  have hexp_shift : Summable (fun k : ℕ => (Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ)) :=
    (summable_nat_add_iff d).mpr hexp_full.summable
  have hshift_le : ∑' k : ℕ, (Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ) ≤
      Real.exp (Real.exp 1 * a) := by
    have hsplit := hexp_full.summable.sum_add_tsum_nat_add d
    rw [hexp_full.tsum_eq] at hsplit
    have hfin_nn : 0 ≤ ∑ i ∈ Finset.range d, (Real.exp 1 * a) ^ i / (i.factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hsum : Summable (fun k : ℕ => a ^ (k + d) / ((k + d).factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hterm (hexp_shift.mul_left _)
  calc
    ∑' k : ℕ, a ^ (k + d) / ((k + d).factorial : ℝ)
        ≤ ∑' k : ℕ, Real.exp (-(d : ℝ)) * ((Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ)) :=
      hsum.tsum_le_tsum hterm (hexp_shift.mul_left _)
    _ = Real.exp (-(d : ℝ)) * ∑' k : ℕ, (Real.exp 1 * a) ^ (k + d) / ((k + d).factorial : ℝ) :=
      tsum_mul_left
    _ ≤ Real.exp (-(d : ℝ)) * Real.exp (Real.exp 1 * a) :=
      mul_le_mul_of_nonneg_left hshift_le (Real.exp_pos _).le
    _ = Real.exp (Real.exp 1 * a - (d : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring

end TaylorTail

section InteractionPictureLocality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem comm_exp_of_comm {A X : H →L[ℂ] H} (h : Commute A X) (c : ℂ) :
    Commute (NormedSpace.exp (c • A)) X :=
  (h.smul_left c).exp_left

theorem dressed_operator_locality {P : ℕ} (B : Fin P → H →L[ℂ] H)
    (hB_comm : ∀ p q, Commute (B p) (B q))
    (hB_sa : ∀ p, IsSelfAdjoint (B p))
    (inc : Finset (Fin P)) (C : H →L[ℂ] H)
    (hC_far : ∀ p ∉ inc, Commute (B p) C) (s : ℝ) :
    let Btot := ∑ p : Fin P, B p
    let Binc := ∑ p ∈ inc, B p
    NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) ∧
    ‖NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot)‖ ≤ ‖C‖ := by
  intro Btot Binc
  let Bfar := ∑ p ∈ incᶜ, B p
  have hsplit : Btot = Binc + Bfar := (Finset.sum_add_sum_compl inc B).symm
  have hcomm_if : Commute Binc Bfar := by
    refine Commute.sum_left _ _ _ fun p _ => ?_
    exact Commute.sum_right _ _ _ fun q _ => hB_comm p q
  have hcomm_fC : Commute Bfar C :=
    Commute.sum_left _ _ _ fun p hp => hC_far p (Finset.mem_compl.mp hp)
  have hexp_add : ∀ {X Y : H →L[ℂ] H}, Commute X Y →
      NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := fun hxy =>
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
  have hexp_pos : NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) *
        NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) := by
    rw [hsplit, smul_add, hexp_add ((hcomm_if.smul_left _).smul_right _)]
  have hexp_neg : NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) =
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bfar) *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) := by
    rw [hsplit, smul_add, add_comm, hexp_add ((hcomm_if.symm.smul_left _).smul_right _)]
  have hcancel : NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bfar) = 1 := by
    rw [← hexp_add ((Commute.refl Bfar).smul_left _ |>.smul_right _)]
    have hzero : (Complex.I * (s : ℂ)) • Bfar + (-Complex.I * (s : ℂ)) • Bfar = 0 := by
      rw [← add_smul]; simp
    rw [hzero, NormedSpace.exp_zero]
  have heq : NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) * C *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) * C *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) := by
    rw [hexp_pos, hexp_neg]
    have hcomm_eC : NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) * C =
        C * NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) :=
      (comm_exp_of_comm hcomm_fC _).eq
    calc
      NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) *
          NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) * C *
          (NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bfar) *
            NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc))
          = NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) *
              (NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) * C) *
              NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bfar) *
              NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) := by simp [mul_assoc]
      _ = NormedSpace.exp ((Complex.I * (s : ℂ)) • Binc) * C *
            (NormedSpace.exp ((Complex.I * (s : ℂ)) • Bfar) *
              NormedSpace.exp ((-Complex.I * (s : ℂ)) • Bfar)) *
            NormedSpace.exp ((-Complex.I * (s : ℂ)) • Binc) := by rw [hcomm_eC]; simp [mul_assoc]
      _ = _ := by rw [hcancel, mul_one]
  refine ⟨heq, ?_⟩
  have hBsa : IsSelfAdjoint Btot := by
    dsimp [Btot]
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun p _ => (hB_sa p).star_eq
  let U := boundedUnitaryGroup Btot hBsa
  have hpos_eq : NormedSpace.exp ((Complex.I * (s : ℂ)) • Btot) = U.U (-s) := by
    dsimp [U, boundedUnitaryGroup]
    congr 1; simp
  have hneg_eq : NormedSpace.exp ((-Complex.I * (s : ℂ)) • Btot) = U.U s := rfl
  rw [hpos_eq, hneg_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C)
  intro v
  rw [clm_mul_apply, clm_mul_apply, U.unitary_norm]
  calc
    ‖C (U.U s v)‖ ≤ ‖C‖ * ‖U.U s v‖ := ContinuousLinearMap.le_opNorm C _
    _ = ‖C‖ * ‖v‖ := by rw [U.unitary_norm]

theorem heisenberg_support_cancel {A Bext O : H →L[ℂ] H}
    (hAB : Commute A Bext) (hOB : Commute Bext O) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • (A + Bext)) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + Bext)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * O *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by
  have hexp_add : ∀ {X Y : H →L[ℂ] H}, Commute X Y →
      NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := fun hxy =>
    NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top _ _)
  have h1 : NormedSpace.exp ((Complex.I * (t : ℂ)) • (A + Bext)) =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) := by
    rw [smul_add, hexp_add ((hAB.smul_left _).smul_right _)]
  have h2 : NormedSpace.exp ((-Complex.I * (t : ℂ)) • (A + Bext)) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bext) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by
    rw [smul_add, add_comm, hexp_add ((hAB.symm.smul_left _).smul_right _)]
  have hcancel : NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bext) = 1 := by
    rw [← hexp_add ((Commute.refl Bext).smul_left _ |>.smul_right _)]
    have h0 : (Complex.I * (t : ℂ)) • Bext + (-Complex.I * (t : ℂ)) • Bext = 0 := by
      rw [← add_smul]; simp
    rw [h0, NormedSpace.exp_zero]
  have hcomm : NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) * O =
      O * NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) :=
    (comm_exp_of_comm hOB _).eq
  rw [h1, h2]
  calc
    NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) * O *
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bext) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))
        = NormedSpace.exp ((Complex.I * (t : ℂ)) • A) *
            (NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) * O) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bext) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by simp [mul_assoc]
    _ = NormedSpace.exp ((Complex.I * (t : ℂ)) • A) * O *
          (NormedSpace.exp ((Complex.I * (t : ℂ)) • Bext) *
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • Bext)) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) := by rw [hcomm]; simp [mul_assoc]
    _ = _ := by rw [hcancel, mul_one]

end InteractionPictureLocality

section LiebRobinsonGronwall

def graphWalkCount {V : Type*} [DecidableEq V] (adj : V → Finset V) (X : Finset V) :
    ℕ → V → ℕ
  | 0, y => if y ∈ X then 1 else 0
  | n + 1, y => ∑ z ∈ adj y, graphWalkCount adj X n z

theorem graphWalkCount_le_pow {V : Type*} [DecidableEq V] (adj : V → Finset V)
    (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ) (X : Finset V) :
    ∀ (n : ℕ) (y : V), graphWalkCount adj X n y ≤ Δ ^ n
  | 0, y => by
    unfold graphWalkCount; split_ifs <;> norm_num
  | n + 1, y => by
    unfold graphWalkCount
    calc
      ∑ z ∈ adj y, graphWalkCount adj X n z
          ≤ ∑ _z ∈ adj y, Δ ^ n := Finset.sum_le_sum fun z _ => graphWalkCount_le_pow adj Δ hdeg X n z
      _ = (adj y).card * Δ ^ n := by simp
      _ ≤ Δ * Δ ^ n := Nat.mul_le_mul_right _ (hdeg y)
      _ = Δ ^ (n + 1) := (pow_succ' Δ n).symm

theorem graphWalkCount_zero_of_lt_dist {V : Type*} [DecidableEq V] (adj : V → Finset V)
    (X : Finset V) (d : V → ℕ)
    (hX : ∀ y ∈ X, d y = 0)
    (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1) :
    ∀ (n : ℕ) (y : V), n < d y → graphWalkCount adj X n y = 0
  | 0, y, hlt => by
    unfold graphWalkCount
    split_ifs with hy
    · exfalso; have := hX y hy; omega
    · rfl
  | n + 1, y, hlt => by
    unfold graphWalkCount
    apply Finset.sum_eq_zero
    intro z hz
    have hdz : n < d z := by have := hstep y z hz; omega
    exact graphWalkCount_zero_of_lt_dist adj X d hX hstep n z hdz

theorem lieb_robinson_gronwall {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (Δ : ℕ) (hdeg : ∀ y, (adj y).card ≤ Δ)
    (X : Finset V) (d : V → ℕ)
    (hX : ∀ y ∈ X, d y = 0) (hstep : ∀ y, ∀ z ∈ adj y, d y ≤ d z + 1)
    (f : V → ℝ → ℝ) (B J : ℝ) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hf_cont : ∀ y, Continuous (f y))
    (hf_bdd : ∀ y t, 0 ≤ t → f y t ≤ B)
    (hf_int : ∀ y t, 0 ≤ t →
      f y t ≤ (if y ∈ X then B else 0) + J * ∑ z ∈ adj y, ∫ s in (0 : ℝ)..t, f z s) :
    ∀ (y : V) (t : ℝ), 0 ≤ t →
      f y t ≤ B * Real.exp (Real.exp 1 * (J * (Δ : ℝ) * t) - (d y : ℝ)) := by
  have hiter : ∀ (n : ℕ) (y : V) (t : ℝ), 0 ≤ t →
      f y t ≤ B * ∑ k ∈ Finset.range n, (graphWalkCount adj X k y : ℝ) * (J * t) ^ k / (k.factorial : ℝ) +
        B * (J * (Δ : ℝ) * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro y t ht
      simpa using hf_bdd y t ht
    | succ n ih =>
      intro y t ht
      have hint_term (z : V) : ∫ s in (0 : ℝ)..t, f z s ≤
          B * ∑ k ∈ Finset.range n,
              (graphWalkCount adj X k z : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        let g : ℝ → ℝ := fun s =>
          B * ∑ k ∈ Finset.range n, (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ) +
            B * (J * (Δ : ℝ) * s) ^ n / (n.factorial : ℝ)
        have hcont_sum : ∀ s_set : Finset ℕ,
            Continuous (fun s : ℝ => ∑ k ∈ s_set, (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ)) := by
          intro s_set
          induction s_set using Finset.induction_on with
          | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
          | insert k s_set hk ih_s =>
            have heq : (fun s : ℝ => ∑ j ∈ insert k s_set, (graphWalkCount adj X j z : ℝ) * (J * s) ^ j / (j.factorial : ℝ)) =
                fun s => (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ) +
                  ∑ j ∈ s_set, (graphWalkCount adj X j z : ℝ) * (J * s) ^ j / (j.factorial : ℝ) := by
              funext s; exact Finset.sum_insert hk
            rw [heq]
            exact ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).add ih_s
        have hg_cont : Continuous g := by
          unfold g
          exact (continuous_const.mul (hcont_sum (Finset.range n))).add
            ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _)
        have hmono : ∫ s in (0 : ℝ)..t, f z s ≤ ∫ s in (0 : ℝ)..t, g s :=
          intervalIntegral.integral_mono_on ht ((hf_cont z).intervalIntegrable 0 t)
            (hg_cont.intervalIntegrable 0 t) (fun s hs => ih z s hs.1)
        have hpow_int (k : ℕ) : ∫ s in (0 : ℝ)..t, s ^ k = t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
          have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (s ^ k) s := fun s => by
            have h1 := (hasDerivAt_pow (k + 1) s).div_const (((k + 1 : ℕ) : ℝ))
            apply h1.congr_deriv
            have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [Nat.add_sub_cancel]
            field_simp [hne]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s)
            ((continuous_id.pow k).intervalIntegrable 0 t)
          simpa using hftc
        have hsum_int : ∫ s in (0 : ℝ)..t, g s =
            B * ∑ k ∈ Finset.range n,
                (graphWalkCount adj X k z : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          unfold g
          have hi1 : IntervalIntegrable
              (fun s : ℝ => B * ∑ k ∈ Finset.range n, (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ))
              MeasureTheory.volume 0 t :=
            (continuous_const.mul (hcont_sum (Finset.range n))).intervalIntegrable 0 t
          have hi2 : IntervalIntegrable
              (fun s : ℝ => B * (J * (Δ : ℝ) * s) ^ n / (n.factorial : ℝ)) MeasureTheory.volume 0 t :=
            ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _).intervalIntegrable 0 t
          have hint_sum : ∀ s_set : Finset ℕ,
              (∫ s in (0 : ℝ)..t, ∑ k ∈ s_set, (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ)) =
                ∑ k ∈ s_set, ∫ s in (0 : ℝ)..t, (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ) := by
            intro s_set
            induction s_set using Finset.induction_on with
            | empty => simp
            | insert k s_set hk ih_s =>
              have hfun : (fun s : ℝ => ∑ j ∈ insert k s_set, (graphWalkCount adj X j z : ℝ) * (J * s) ^ j / (j.factorial : ℝ)) =
                  fun s => (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ) +
                    ∑ j ∈ s_set, (graphWalkCount adj X j z : ℝ) * (J * s) ^ j / (j.factorial : ℝ) := by
                funext s; exact Finset.sum_insert hk
              have hk_int : IntervalIntegrable
                  (fun s : ℝ => (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ))
                  MeasureTheory.volume 0 t :=
                ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _).intervalIntegrable 0 t
              rw [hfun, Finset.sum_insert hk,
                intervalIntegral.integral_add hk_int ((hcont_sum s_set).intervalIntegrable 0 t), ih_s]
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, hint_sum]
          congr 1
          · congr 1
            apply Finset.sum_congr rfl
            intro k _
            have hrew : (fun s : ℝ => (graphWalkCount adj X k z : ℝ) * (J * s) ^ k / (k.factorial : ℝ)) =
                fun s => ((graphWalkCount adj X k z : ℝ) * J ^ k / (k.factorial : ℝ)) * s ^ k := by
              funext s; rw [mul_pow]; ring
            rw [hrew, intervalIntegral.integral_const_mul, hpow_int k, Nat.factorial_succ]
            push_cast; field_simp
          · have hrew : (fun s : ℝ => B * (J * (Δ : ℝ) * s) ^ n / (n.factorial : ℝ)) =
                fun s => (B * (J * (Δ : ℝ)) ^ n / (n.factorial : ℝ)) * s ^ n := by
              funext s; rw [mul_pow]; ring
            rw [hrew, intervalIntegral.integral_const_mul, hpow_int n, Nat.factorial_succ]
            push_cast; field_simp
        exact hmono.trans_eq hsum_int
      have h1 := hf_int y t ht
      have hsum_le : ∑ z ∈ adj y, ∫ s in (0 : ℝ)..t, f z s ≤
          B * ∑ k ∈ Finset.range n,
              (graphWalkCount adj X (k + 1) y : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
            (Δ : ℝ) * (B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
        calc
          ∑ z ∈ adj y, ∫ s in (0 : ℝ)..t, f z s
              ≤ ∑ z ∈ adj y, (B * ∑ k ∈ Finset.range n,
                  (graphWalkCount adj X k z : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
                B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
            Finset.sum_le_sum fun z _ => hint_term z
          _ = B * ∑ k ∈ Finset.range n,
                (∑ z ∈ adj y, (graphWalkCount adj X k z : ℝ)) * J ^ k *
                  (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              ((adj y).card : ℝ) * (B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
            congr 1; congr 1
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ B * ∑ k ∈ Finset.range n,
                (graphWalkCount adj X (k + 1) y : ℝ) * J ^ k *
                  (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              (Δ : ℝ) * (B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
            have hwalk : ∀ k, (∑ z ∈ adj y, (graphWalkCount adj X k z : ℝ)) =
                (graphWalkCount adj X (k + 1) y : ℝ) := fun k => by
              rw [show graphWalkCount adj X (k + 1) y = ∑ z ∈ adj y, graphWalkCount adj X k z from rfl,
                Nat.cast_sum]
            simp_rw [hwalk]
            have hcard : ((adj y).card : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hdeg y
            have hnn : 0 ≤ B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
              positivity
            nlinarith
      have hcomb := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hJ))
      have hrhs : (if y ∈ X then B else 0) + J * (B * ∑ k ∈ Finset.range n,
            (graphWalkCount adj X (k + 1) y : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          (Δ : ℝ) * (B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)))) =
          B * ∑ k ∈ Finset.range (n + 1),
            (graphWalkCount adj X k y : ℝ) * (J * t) ^ k / (k.factorial : ℝ) +
          B * (J * (Δ : ℝ) * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        have h0 : (if y ∈ X then B else 0) =
            B * ((graphWalkCount adj X 0 y : ℝ) * (J * t) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by
          unfold graphWalkCount; split_ifs <;> simp
        have hshift : J * (B * ∑ k ∈ Finset.range n,
            (graphWalkCount adj X (k + 1) y : ℝ) * J ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ))) =
            B * ∑ k ∈ Finset.range n,
              (graphWalkCount adj X (k + 1) y : ℝ) * (J * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro k _
          rw [mul_pow, pow_succ]; ring
        have hrem : J * ((Δ : ℝ) * (B * (J * (Δ : ℝ)) ^ n * (t ^ (n + 1) / ((n + 1).factorial : ℝ)))) =
            B * (J * (Δ : ℝ) * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [mul_pow, pow_succ']; ring
        rw [mul_add, hshift, hrem, mul_add, h0]
        ring
      linarith
  intro y t ht
  set a := J * (Δ : ℝ) * t
  have ha : 0 ≤ a := by positivity
  have hle_tail : ∀ n : ℕ, d y ≤ n →
      f y t ≤ B * Real.exp (Real.exp 1 * a - (d y : ℝ)) + B * a ^ n / (n.factorial : ℝ) := by
    intro n hn
    have hi := hiter n y t ht
    have hsum_le : ∑ k ∈ Finset.range n, (graphWalkCount adj X k y : ℝ) * (J * t) ^ k / (k.factorial : ℝ) ≤
        ∑' k : ℕ, a ^ (k + d y) / ((k + d y).factorial : ℝ) := by
      have hterm_le (k : ℕ) :
          (graphWalkCount adj X k y : ℝ) * (J * t) ^ k / (k.factorial : ℝ) ≤
            if k < d y then 0 else a ^ k / (k.factorial : ℝ) := by
        split_ifs with hk
        · rw [graphWalkCount_zero_of_lt_dist adj X d hX hstep k y hk]; simp
        · have hw : (graphWalkCount adj X k y : ℝ) ≤ (Δ : ℝ) ^ k := by
            exact_mod_cast graphWalkCount_le_pow adj Δ hdeg X k y
          have hpow : (Δ : ℝ) ^ k * (J * t) ^ k = a ^ k := by
            dsimp [a]; rw [← mul_pow]; congr 1; ring
          have hmul := mul_le_mul_of_nonneg_right hw (pow_nonneg (mul_nonneg hJ ht) k)
          rw [hpow] at hmul
          exact div_le_div_of_nonneg_right hmul (by positivity)
      have h1 : ∑ k ∈ Finset.range n, (graphWalkCount adj X k y : ℝ) * (J * t) ^ k / (k.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (n - d y), a ^ (k + d y) / ((k + d y).factorial : ℝ) := by
        calc
          _ ≤ ∑ k ∈ Finset.range n, (if k < d y then 0 else a ^ k / (k.factorial : ℝ)) :=
            Finset.sum_le_sum fun k _ => hterm_le k
          _ = ∑ k ∈ (Finset.range n).filter (fun k => ¬k < d y), a ^ k / (k.factorial : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro k _
            by_cases hk : k < d y <;> simp [hk]
          _ = ∑ k ∈ Finset.range (n - d y), a ^ (k + d y) / ((k + d y).factorial : ℝ) := by
            symm
            refine Finset.sum_bij (fun k _ => k + d y) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_filter, Finset.mem_range]
              rw [Finset.mem_range] at hk
              exact ⟨by omega, by omega⟩
            · intro k1 _ k2 _ h; omega
            · intro k hk
              rw [Finset.mem_filter, Finset.mem_range] at hk
              exact ⟨k - d y, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
      have hsummable : Summable (fun k : ℕ => a ^ (k + d y) / ((k + d y).factorial : ℝ)) := by
        have hfull : Summable (fun m : ℕ => a ^ m / (m.factorial : ℝ)) := by
          have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable
          simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using hs
        exact (summable_nat_add_iff (d y)).mpr hfull
      exact h1.trans (hsummable.sum_le_tsum (Finset.range (n - d y)) (fun _ _ => by positivity))
    have htail := exp_tail_le_exp_shift ha (d y)
    have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans htail) hB
    dsimp [a] at hi ⊢
    linarith
  by_contra hgt
  push Not at hgt
  set ε := f y t - B * Real.exp (Real.exp 1 * a - (d y : ℝ))
  have hε : 0 < ε := sub_pos.mpr hgt
  have htend : Tendsto (fun n : ℕ => B * a ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => a ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      have hs : Summable (fun n : ℕ => a ^ n / (n.factorial : ℝ)) := by
        simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).summable
      exact hs.tendsto_atTop_zero
    simpa [mul_div_assoc] using h0.const_mul B
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N0, hN0⟩ := htend ε hε
  let n := max N0 (d y)
  have hsmall := hN0 n (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  have hle := hle_tail n (le_max_right _ _)
  linarith

end LiebRobinsonGronwall

section WeakDuhamelAndParameters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weak_duhamel_local_comparison
    {M : ℕ} (H_g H_r O : H →L[ℂ] H)
    (T C_cap : Fin M → H →L[ℂ] H)
    (U_g : UnitaryGroup H H_g) (U_r : UnitaryGroup H H_r)
    (_hHg_sa : IsSelfAdjoint H_g) (hHr_sa : IsSelfAdjoint H_r) (_hO_sa : IsSelfAdjoint O)
    (hT_sa : ∀ e, IsSelfAdjoint (T e)) (_hC_sa : ∀ e, IsSelfAdjoint (C_cap e))
    (Λ_r S_r : Finset (Fin M)) (_hsub : Λ_r ⊆ S_r)
    (hdiff : H_g - H_r = ∑ e ∈ Λ_r, (T e - C_cap e) + ∑ e ∈ Λ_rᶜ, T e)
    (τ_half : ℝ → H →L[ℂ] H)
    (hO_norm : ‖O‖ ≤ 1)
    (hfar_comm : ∀ (e : Fin M), e ∉ S_r → ∀ s : ℝ,
      Commute (T e) (U_r.U (-s) * O * U_r.U s))
    (hbdry_comm : ∀ (e : Fin M), e ∈ S_r \ Λ_r → ∀ s : ℝ,
      Commute (T e) (τ_half s))
    (ψ : H) (hψ : ‖ψ‖ = 1) (t : ℝ) (ht : 0 ≤ t)
    (err_int err_mom err_lr : ℝ)
    (herr_int : ∀ e ∈ Λ_r, ∀ s ∈ Icc 0 t, ‖(T e - C_cap e) (U_g.U s ψ)‖ ≤ err_int)
    (herr_mom : ∀ e ∈ S_r \ Λ_r, ∀ s ∈ Icc 0 t, ‖T e (U_g.U s ψ)‖ ≤ err_mom)
    (herr_lr : ∀ s ∈ Icc 0 t, ‖U_r.U (-s) * O * U_r.U s - τ_half s‖ ≤ err_lr) :
    |(⟪U_g.U t ψ, O (U_g.U t ψ)⟫_ℂ - ⟪ψ, (U_r.U (-t) * O * U_r.U t) ψ⟫_ℂ).re| ≤
      2 * t * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr) := by
  let τ : ℝ → H →L[ℂ] H := fun u => U_r.U (-u) * O * U_r.U u
  let F : ℝ → ℂ := fun s => ⟪U_g.U s ψ, τ (t - s) (U_g.U s ψ)⟫_ℂ
  let G : ℝ → ℂ := fun s =>
    Complex.I * (⟪(H_g - H_r) (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ -
      ⟪U_g.U s ψ, τ (t - s) ((H_g - H_r) (U_g.U s ψ))⟫_ℂ)
  have hτ_deriv : ∀ u : ℝ, HasDerivAt τ (Complex.I • (H_r * τ u - τ u * H_r)) u := by
    intro u
    have hneg : HasDerivAt (fun x : ℝ => U_r.U (-x)) (Complex.I • (H_r * U_r.U (-u))) u := by
      have h1 := (U_r.hasDeriv_op (-u)).scomp u (hasDerivAt_neg u)
      apply h1.congr_deriv
      rw [clm_real_smul_eq_complex (-1) ((-Complex.I) • (H_r * U_r.U (-u))), smul_smul]
      simp
    have hpos : HasDerivAt (fun x : ℝ => U_r.U x) ((-Complex.I) • (H_r * U_r.U u)) u :=
      U_r.hasDeriv_op u
    have hleft : HasDerivAt (fun x : ℝ => U_r.U (-x) * O)
        ((Complex.I • (H_r * U_r.U (-u))) * O) u := hneg.mul_const O
    have hprod := hleft.mul hpos
    apply hprod.congr_deriv
    have hcomm := U_r.comm_A u
    dsimp only [τ]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← hcomm, neg_smul]
    simp only [mul_assoc, ← smul_neg, ← smul_add, sub_eq_add_neg]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (G s) s := by
    intro s
    have hU : HasDerivAt (fun r : ℝ => U_g.U r ψ) ((-Complex.I) • H_g (U_g.U s ψ)) s := by
      have h1 := ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (U_g.hasDeriv_op s)
      simpa [Function.comp_def, clm_smul_apply, clm_mul_apply] using h1
    have hsub : HasDerivAt (fun r : ℝ => t - r) (-1 : ℝ) s := (hasDerivAt_id s).const_sub t
    have hτs : HasDerivAt (fun r : ℝ => τ (t - r))
        ((-Complex.I) • (H_r * τ (t - s) - τ (t - s) * H_r)) s := by
      have h1 := (hτ_deriv (t - s)).scomp s hsub
      apply h1.congr_deriv
      rw [clm_real_smul_eq_complex (-1) (Complex.I • (H_r * τ (t - s) - τ (t - s) * H_r)), smul_smul]
      simp
    have hbilin : IsBoundedBilinearMap ℝ (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
      { add_left := fun _ _ _ => rfl
        smul_left := fun _ _ _ => rfl
        add_right := fun f x1 x2 => map_add f x1 x2
        smul_right := fun r f x => by
          rw [clm_real_smul_eq_complex, map_smul, ← clm_real_smul_eq_complex]
        bound := ⟨1, zero_lt_one, fun f x => by simpa using ContinuousLinearMap.le_opNorm f x⟩ }
    have hright : HasDerivAt (fun r : ℝ => τ (t - r) (U_g.U r ψ))
        (τ (t - s) ((-Complex.I) • H_g (U_g.U s ψ)) +
          ((-Complex.I) • (H_r * τ (t - s) - τ (t - s) * H_r)) (U_g.U s ψ)) s := by
      have hp := (hbilin.hasFDerivAt (τ (t - s), U_g.U s ψ)).comp_hasDerivAt s
        (HasDerivAt.prodMk hτs hU)
      exact hp.congr_deriv (IsBoundedBilinearMap.deriv_apply _ _ _)
    have hinner_bilin : IsBoundedBilinearMap ℝ (fun p : H × H => ⟪p.1, p.2⟫_ℂ) :=
      { add_left := fun x1 x2 y => inner_add_left x1 x2 y
        smul_left := fun r x y => by
          rw [clm_real_smul_eq_complex, inner_smul_left, Complex.conj_ofReal, ← Complex.real_smul]
        add_right := fun x y1 y2 => inner_add_right x y1 y2
        smul_right := fun r x y => by
          rw [clm_real_smul_eq_complex, inner_smul_right, ← Complex.real_smul]
        bound := ⟨1, zero_lt_one, fun x y => by simpa using norm_inner_le_norm x y⟩ }
    have hpair := (hinner_bilin.hasFDerivAt (U_g.U s ψ, τ (t - s) (U_g.U s ψ))).comp_hasDerivAt s
      (HasDerivAt.prodMk hU hright)
    apply hpair.congr_deriv
    rw [IsBoundedBilinearMap.deriv_apply]
    have h1 : ⟪U_g.U s ψ, H_r (τ (t - s) (U_g.U s ψ))⟫_ℂ =
        ⟪H_r (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ := (isSelfAdjoint_inner hHr_sa _ _).symm
    simp only [G, clm_smul_apply, clm_sub_apply, clm_mul_apply, map_smul, map_sub,
      inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_sub_left,
      map_neg, Complex.conj_I, h1]
    ring
  have hG_cont : Continuous G := by
    have hU_cont : Continuous (fun s : ℝ => U_g.U s ψ) :=
      (ContinuousLinearMap.apply ℂ H ψ).continuous.comp
        (continuous_iff_continuousAt.mpr fun r => (U_g.hasDeriv_op r).continuousAt)
    have hτ_cont : Continuous (fun s : ℝ => τ (t - s)) :=
      (continuous_iff_continuousAt.mpr fun r => (hτ_deriv r).continuousAt).comp
        (continuous_const.sub continuous_id)
    exact continuous_const.mul
      (((H_g - H_r).continuous.comp hU_cont).inner (hτ_cont.clm_apply hU_cont) |>.sub
        (hU_cont.inner (hτ_cont.clm_apply ((H_g - H_r).continuous.comp hU_cont))))
  have hτ_norm (u : ℝ) : ‖τ u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    dsimp [τ]
    rw [clm_mul_apply, clm_mul_apply, U_r.unitary_norm]
    calc
      ‖O (U_r.U u v)‖ ≤ ‖O‖ * ‖U_r.U u v‖ := ContinuousLinearMap.le_opNorm O _
      _ ≤ 1 * ‖v‖ := by rw [U_r.unitary_norm]; exact mul_le_mul_of_nonneg_right hO_norm (norm_nonneg _)
  have hG_bound : ∀ s ∈ Icc 0 t,
      ‖G s‖ ≤ 2 * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr) := by
    intro s hs
    have hts : t - s ∈ Icc 0 t := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcomm_inner : ∀ (A B : H →L[ℂ] H) (v : H),
        IsSelfAdjoint A → Commute A B → ⟪A v, B v⟫_ℂ - ⟪v, B (A v)⟫_ℂ = 0 := by
      intro A B v hAsa hAB
      have hABv := congrArg (fun L : H →L[ℂ] H => L v) hAB.eq
      change A (B v) = B (A v) at hABv
      rw [isSelfAdjoint_inner hAsa v (B v), hABv, sub_self]
    have hUs_norm : ‖U_g.U s ψ‖ = 1 := by rw [U_g.unitary_norm, hψ]
    have hpart_compl : ∑ e ∈ Λ_rᶜ, (⟪T e (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ -
        ⟪U_g.U s ψ, τ (t - s) (T e (U_g.U s ψ))⟫_ℂ) =
        ∑ e ∈ S_r \ Λ_r, (⟪T e (U_g.U s ψ), (τ (t - s) - τ_half (t - s)) (U_g.U s ψ)⟫_ℂ -
          ⟪U_g.U s ψ, (τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))⟫_ℂ) := by
      have hsub_compl : S_r \ Λ_r ⊆ Λ_rᶜ := fun e he =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp he).2
      rw [← Finset.sum_subset hsub_compl]
      · apply Finset.sum_congr rfl
        intro e he
        have hzero := hcomm_inner (T e) (τ_half (t - s)) (U_g.U s ψ) (hT_sa e) (hbdry_comm e he (t - s))
        simp only [clm_sub_apply, inner_sub_right]
        linear_combination hzero
      · intro e he hnot
        have hfar : e ∉ S_r := fun h => hnot (Finset.mem_sdiff.mpr ⟨h, Finset.mem_compl.mp he⟩)
        exact hcomm_inner (T e) (τ (t - s)) (U_g.U s ψ) (hT_sa e) (hfar_comm e hfar (t - s))
    have hG_split : G s = Complex.I * (
        ∑ e ∈ Λ_r, (⟪(T e - C_cap e) (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ -
          ⟪U_g.U s ψ, τ (t - s) ((T e - C_cap e) (U_g.U s ψ))⟫_ℂ) +
        ∑ e ∈ S_r \ Λ_r, (⟪T e (U_g.U s ψ), (τ (t - s) - τ_half (t - s)) (U_g.U s ψ)⟫_ℂ -
          ⟪U_g.U s ψ, (τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))⟫_ℂ)) := by
      dsimp [G]
      rw [hdiff, ← hpart_compl]
      simp only [clm_add_apply, clm_sum_apply, map_add, map_sum,
        inner_add_left, inner_add_right, sum_inner, inner_sum]
      conv_rhs => rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      ring
    rw [hG_split, norm_mul, Complex.norm_I, one_mul]
    have h1 : ‖∑ e ∈ Λ_r, (⟪(T e - C_cap e) (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ -
        ⟪U_g.U s ψ, τ (t - s) ((T e - C_cap e) (U_g.U s ψ))⟫_ℂ)‖ ≤
        2 * (Λ_r.card : ℝ) * err_int := by
      calc
        _ ≤ ∑ e ∈ Λ_r, ‖⟪(T e - C_cap e) (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ -
            ⟪U_g.U s ψ, τ (t - s) ((T e - C_cap e) (U_g.U s ψ))⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ _e ∈ Λ_r, 2 * err_int := by
          apply Finset.sum_le_sum
          intro e he
          have ha : ‖⟪(T e - C_cap e) (U_g.U s ψ), τ (t - s) (U_g.U s ψ)⟫_ℂ‖ ≤ err_int := by
            calc
              _ ≤ ‖(T e - C_cap e) (U_g.U s ψ)‖ * ‖τ (t - s) (U_g.U s ψ)‖ := norm_inner_le_norm _ _
              _ ≤ err_int * (‖τ (t - s)‖ * ‖U_g.U s ψ‖) :=
                mul_le_mul (herr_int e he s hs) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                  ((norm_nonneg _).trans (herr_int e he s hs))
              _ ≤ err_int * (1 * 1) := by
                rw [hUs_norm]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hτ_norm _) (by norm_num))
                  ((norm_nonneg _).trans (herr_int e he s hs))
              _ = err_int := by ring
          have hb : ‖⟪U_g.U s ψ, τ (t - s) ((T e - C_cap e) (U_g.U s ψ))⟫_ℂ‖ ≤ err_int := by
            calc
              _ ≤ ‖U_g.U s ψ‖ * ‖τ (t - s) ((T e - C_cap e) (U_g.U s ψ))‖ := norm_inner_le_norm _ _
              _ ≤ 1 * (‖τ (t - s)‖ * ‖(T e - C_cap e) (U_g.U s ψ)‖) := by
                rw [hUs_norm, one_mul, one_mul]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * (1 * err_int) := by
                rw [one_mul, one_mul, one_mul]
                exact (mul_le_mul_of_nonneg_right (hτ_norm _) (norm_nonneg _)).trans
                  (by rw [one_mul]; exact herr_int e he s hs)
              _ = err_int := by ring
          exact (norm_sub_le _ _).trans (by linarith)
        _ = 2 * (Λ_r.card : ℝ) * err_int := by simp; ring
    have h2 : ‖∑ e ∈ S_r \ Λ_r, (⟪T e (U_g.U s ψ), (τ (t - s) - τ_half (t - s)) (U_g.U s ψ)⟫_ℂ -
        ⟪U_g.U s ψ, (τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))⟫_ℂ)‖ ≤
        2 * ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr := by
      calc
        _ ≤ ∑ e ∈ S_r \ Λ_r, ‖⟪T e (U_g.U s ψ), (τ (t - s) - τ_half (t - s)) (U_g.U s ψ)⟫_ℂ -
            ⟪U_g.U s ψ, (τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ _e ∈ S_r \ Λ_r, 2 * err_mom * err_lr := by
          apply Finset.sum_le_sum
          intro e he
          have hm := herr_mom e he s hs
          have hlr := herr_lr (t - s) hts
          have ha : ‖⟪T e (U_g.U s ψ), (τ (t - s) - τ_half (t - s)) (U_g.U s ψ)⟫_ℂ‖ ≤
              err_mom * err_lr := by
            calc
              _ ≤ ‖T e (U_g.U s ψ)‖ * ‖(τ (t - s) - τ_half (t - s)) (U_g.U s ψ)‖ :=
                norm_inner_le_norm _ _
              _ ≤ err_mom * (‖τ (t - s) - τ_half (t - s)‖ * ‖U_g.U s ψ‖) :=
                mul_le_mul hm (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                  ((norm_nonneg _).trans hm)
              _ ≤ err_mom * (err_lr * 1) := by
                rw [hUs_norm]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlr (by norm_num))
                  ((norm_nonneg _).trans hm)
              _ = err_mom * err_lr := by ring
          have hb : ‖⟪U_g.U s ψ, (τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))⟫_ℂ‖ ≤
              err_mom * err_lr := by
            calc
              _ ≤ ‖U_g.U s ψ‖ * ‖(τ (t - s) - τ_half (t - s)) (T e (U_g.U s ψ))‖ :=
                norm_inner_le_norm _ _
              _ ≤ 1 * (‖τ (t - s) - τ_half (t - s)‖ * ‖T e (U_g.U s ψ)‖) := by
                rw [hUs_norm, one_mul, one_mul]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ err_lr * err_mom := by
                rw [one_mul]
                exact mul_le_mul hlr hm (norm_nonneg _) ((norm_nonneg _).trans hlr)
              _ = err_mom * err_lr := mul_comm _ _
          exact (norm_sub_le _ _).trans (by linarith)
        _ = 2 * ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr := by simp; ring
    exact (norm_add_le _ _).trans (by linarith)
  have hftc : ∫ s in (0 : ℝ)..t, G s = F t - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF_deriv s)
      (hG_cont.intervalIntegrable 0 t)
  have hFt : F t = ⟪U_g.U t ψ, O (U_g.U t ψ)⟫_ℂ := by
    simp [F, τ, sub_self, U_r.zero_eq]
  have hF0 : F 0 = ⟪ψ, (U_r.U (-t) * O * U_r.U t) ψ⟫_ℂ := by
    simp [F, τ, sub_zero, U_g.zero_eq]
  rw [← hFt, ← hF0, ← hftc]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := G)
    (C := 2 * ((Λ_r.card : ℝ) * err_int + ((S_r \ Λ_r).card : ℝ) * err_mom * err_lr))
    (fun s hs => hG_bound s (by rw [Set.uIoc_of_le ht] at hs; exact ⟨hs.1.le, hs.2⟩))
  have hre := Complex.abs_re_le_norm (∫ s in (0 : ℝ)..t, G s)
  rw [sub_zero, abs_of_nonneg ht] at hint
  linarith

theorem local_patch_qubit_budget {N : ℕ} (_hN : 2 ≤ N)
    (S_card : ℕ) (L0 T C_buf ε g : ℝ)
    (hL0 : 0 ≤ L0) (hT : 0 ≤ T) (hC : 0 ≤ C_buf) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hL0_bound : L0 ≤ C_buf * (1 + g⁻¹))
    (m : ℝ) (hm0 : 0 ≤ m)
    (hm : m ≤ C_buf * (1 + T * (S_card : ℝ) * (g ^ 2)⁻¹ + Real.log (1 / ε))) :
    let L1 := L0 + C_buf * m
    (S_card : ℝ) * ((N ^ 2 - 1 : ℕ) : ℝ) * Real.log (1 + L1) ≤
      (S_card : ℝ) * ((N ^ 2 - 1 : ℕ) : ℝ) *
        (Real.log (1 + C_buf + C_buf ^ 2 * (1 + T * (S_card : ℝ) + Real.log (1 / ε))) +
          2 * Real.log (2 + g⁻¹)) := by
  intro L1
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr hε1)
  have hg_inv_ge : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).mpr hg1
  have hg2_inv : (g ^ 2)⁻¹ ≤ (2 + g⁻¹) ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h1_le : 1 + L1 ≤ (1 + C_buf + C_buf ^ 2 * (1 + T * (S_card : ℝ) + Real.log (1 / ε))) *
      (2 + g⁻¹) ^ 2 := by
    have hL1_le : L1 ≤ C_buf * (1 + g⁻¹) +
        C_buf ^ 2 * (1 + T * (S_card : ℝ) * (g ^ 2)⁻¹ + Real.log (1 / ε)) := by
      dsimp [L1]
      have := mul_le_mul_of_nonneg_left hm hC
      nlinarith
    have hsq_ge1 : 1 ≤ (2 + g⁻¹) ^ 2 := by nlinarith
    have hlin_le : 1 + g⁻¹ ≤ (2 + g⁻¹) ^ 2 := by nlinarith
    have hmid : 1 + T * (S_card : ℝ) * (g ^ 2)⁻¹ + Real.log (1 / ε) ≤
        (1 + T * (S_card : ℝ) + Real.log (1 / ε)) * (2 + g⁻¹) ^ 2 := by
      have hTnn : 0 ≤ T * (S_card : ℝ) := by positivity
      nlinarith
    nlinarith [sq_nonneg C_buf]
  have hL1_pos : 0 < 1 + L1 := by dsimp [L1]; positivity
  have hlog := Real.log_le_log hL1_pos h1_le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hpref : 0 ≤ (S_card : ℝ) * ((N ^ 2 - 1 : ℕ) : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hlog hpref
  push_cast at this
  exact this

theorem causal_radius_choice_general {c1 C2 T A R r : ℝ}
    (hc1 : 0 < c1) (_hC2 : 0 ≤ C2) (_hT : 0 ≤ T) (hA : 1 ≤ A)
    (hR : R = c1⁻¹ * A)
    (hr : r = 2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) :
    Real.exp (-c1 * R) ≤ Real.exp (-A) ∧
    Real.exp (C2 * R ^ 2 * T - c1 * r / 2) ≤ Real.exp (-A) := by
  constructor
  · apply Real.exp_le_exp.mpr
    rw [hR]
    have : -c1 * (c1⁻¹ * A) = -A := by field_simp [hc1.ne']
    linarith
  · apply Real.exp_le_exp.mpr
    rw [hr]
    have : C2 * R ^ 2 * T - c1 * (2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) / 2 = -A := by
      field_simp [hc1.ne']; ring
    linarith

theorem causal_radius_choice_gaussian {c1 C2 g T A R r : ℝ}
    (hc1 : 0 < c1) (_hC2 : 0 ≤ C2) (hg : 0 < g) (_hT : 0 ≤ T) (hA : 1 ≤ A)
    (hgauss : g ^ 2 * (4 * c1⁻¹ * A) ≤ 1)
    (hR : R = Real.sqrt (4 * c1⁻¹ * A))
    (hr : r = 2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) :
    Real.exp (-c1 * (g ^ 2)⁻¹ * agmonF (g * R)) ≤ Real.exp (-A) ∧
    Real.exp (C2 * R ^ 2 * T - c1 * r / 2) ≤ Real.exp (-A) ∧
    r = 2 * c1⁻¹ * (4 * c1⁻¹ * C2 * T + 1) * A := by
  have hR2 : R ^ 2 = 4 * c1⁻¹ * A := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have hgR_le : g * R ≤ 1 := by
    have hsq : (g * R) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, hR2, one_pow]; exact hgauss
    nlinarith [mul_nonneg hg.le (Real.sqrt_nonneg (4 * c1⁻¹ * A))]
  have hF := agmonF_ge_small (by rw [hR]; positivity : 0 ≤ g * R) hgR_le
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hF2 : (g * R) ^ 2 / 4 ≤ agmonF (g * R) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans hF
  refine ⟨?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
    have h1 : c1 * (g ^ 2)⁻¹ * ((g * R) ^ 2 / 4) = A := by
      rw [mul_pow, hR2]; field_simp [hg2, hc1.ne']
    have h2 : c1 * (g ^ 2)⁻¹ * ((g * R) ^ 2 / 4) ≤ c1 * (g ^ 2)⁻¹ * agmonF (g * R) := by gcongr
    linarith
  · apply Real.exp_le_exp.mpr
    rw [hr]
    have : C2 * R ^ 2 * T - c1 * (2 * c1⁻¹ * (C2 * R ^ 2 * T + A)) / 2 = -A := by
      field_simp [hc1.ne']; ring
    linarith
  · rw [hr, hR2]; ring

end WeakDuhamelAndParameters

end Digitization.LocalPrediction
