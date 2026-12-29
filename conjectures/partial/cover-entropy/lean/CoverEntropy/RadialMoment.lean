module

public import CoverEntropy.CoverWalk

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy.Walk

open Finset ExpanderCutoff ExpanderCutoff.RevKernel

variable {d : ℕ} (G : Walk d) (hd : 3 ≤ d)

include hd in
theorem heat_pos {t : ℝ} (ht : 0 < t) (x y : Fin G.size) :
    0 < G.kernel.heatKernel t x y := by
  let _ := G.dec
  apply G.kernel.heatKernel_pos_of_reachable ht
  obtain ⟨p⟩ := G.connected.preconnected x y
  induction p with
  | nil => exact ⟨0, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [pow_succ',Matrix.mul_apply]
    have h : 0 < G.kernel.P a b := by
      rw [G.transition,ite_eq_left hab]
      exact one_div_pos.mpr (by exact_mod_cast (show 0 < d by omega))
    exact (mul_pos h hn).trans_le (single_le_sum
      (fun z _ => mul_nonneg (G.kernel.nonneg a z) (G.kernel.pow_nonneg n z c)) (mem_univ b))

def mixed (k n : ℕ) (x y : Fin G.size) : ℝ :=
  ∑ z, (G.kernel.P ^ k) x z * G.endpoint n z y

theorem boundary (k : ℕ) (x y : Fin G.size) :
    G.mixed (k+1) 0 x y = G.mixed k 1 x y := by
  simp [mixed,tailLaw,endpoint,mul_ite,pow_succ,Matrix.mul_apply]

include hd in
theorem mixed_step (k n : ℕ) (x y : Fin G.size) :
    G.mixed (k+1) (n+1) x y =
      (((d : ℝ) - 1) / d) * G.mixed k (n+2) x y + (1 / d) * G.mixed k n x y := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hq : (d : ℝ) - 1 ≠ 0 := by linarith
  simp only [mixed,pow_succ,Matrix.mul_apply,sum_mul,mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [G.recurrence hd]
  simp only [mul_assoc, ← mul_sum]
  unfold factor
  rw [← mul_assoc, mul_comm (((d : ℝ) - 1) / d) ((G.kernel.P ^ k) x z),mul_assoc]
  field_simp
  ring

def score (f : Fin G.size → ℝ) (k n : ℕ) (x : Fin G.size) : ℝ :=
  ∑ y, G.mixed k n x y * f y

include hd in
theorem exponential_majorant (f : Fin G.size → ℝ) (x : Fin G.size)
    {a b L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L)
    (h : ∀ n, ∑ y, G.endpoint n x y * f y ≤ b + L * a ^ n) (k n : ℕ) :
    G.score f k n x ≤ b + L * a ^ n * radialMoment d a ^ k := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by linarith
  let u := ((d : ℝ) - 1) / d
  let v := 1 / (d : ℝ)
  have hu : 0 ≤ u := div_nonneg (by linarith) hd0.le
  have hv : 0 ≤ v := by unfold v; positivity
  have hsum : u + v = 1 := by unfold u v; field_simp; ring
  have hm : radialMoment d a = u * a + v / a := rfl
  have he : a ≤ radialMoment d a := by
    have hl : a ≤ 1 / a := (le_div_iff₀ ha).mpr (by nlinarith)
    rw [hm, div_eq_mul_one_div v]
    nlinarith [mul_le_mul_of_nonneg_left hl hv, congrArg (· * a) hsum]
  induction k generalizing n with
  | zero =>
    simpa [score,mixed,Matrix.one_apply,ite_mul] using h n
  | succ k ih =>
    cases n with
    | zero =>
      have hh : G.score f (k+1) 0 x = G.score f k 1 x := by simp only [score,boundary]
      rw [hh,pow_zero,mul_one,pow_succ']
      apply (ih 1).trans
      rw [pow_one, mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (pow_nonneg (ha.le.trans he) _)) hL) _
    | succ n =>
      have hh : G.score f (k+1) (n+1) x = u * G.score f k (n+2) x + v * G.score f k n x := by
        simp only [score,G.mixed_step hd,add_mul,mul_assoc,sum_add_distrib,← mul_sum,u,v]
      rw [hh]
      apply (add_le_add (mul_le_mul_of_nonneg_left (ih (n+2)) hu)
        (mul_le_mul_of_nonneg_left (ih n) hv)).trans_eq
      rw [pow_succ (radialMoment d a) k, pow_succ a (n+1), pow_succ a n]
      generalize radialMoment d a ^ k = m
      rw [hm]
      field_simp
      linear_combination b * hsum

include hd in
theorem heat_score (f : Fin G.size → ℝ) (x : Fin G.size)
    {t a b L : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 ≤ L)
    (h : ∀ n, ∑ y, G.endpoint n x y * f y ≤ b + L * a ^ n) :
    ∑ y, G.kernel.heatKernel t x y * f y ≤
      b + L * Real.exp (t * (radialMoment d a - 1)) := by
  let w (k : ℕ) := Real.exp (-t) * (t ^ k / k.factorial)
  let m := radialMoment d a
  have he : HasSum (fun k => w k * G.score f k 0 x) (∑ y, G.kernel.heatKernel t x y * f y) := by
    have hh : HasSum (fun k => ∑ y, w k * (G.kernel.P ^ k) x y * f y)
        (∑ y, G.kernel.heatKernel t x y * f y) :=
      hasSum_sum (f := fun y k => w k * (G.kernel.P ^ k) x y * f y)
        fun y _ => (G.kernel.heatKernel_poisson_hasSum t x y).mul_right (f y)
    exact hh.congr_fun fun k => by simp [score,mixed,endpoint,mul_ite,mul_sum,mul_assoc]
  have hu : HasSum (fun k => w k * (b + L * m ^ k))
      (b + L * Real.exp (t * (m - 1))) := by
    have h1 := ((hasSum_exp_real t).mul_left (Real.exp (-t))).mul_right b
    have h2 := ((hasSum_exp_real (t * m)).mul_left (Real.exp (-t))).mul_left L
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h1
    rw [← Real.exp_add,show -t + t * m = t * (m-1) by ring] at h2
    exact (h1.add h2).congr_fun fun k => by unfold w; rw [mul_pow]; ring
  refine hasSum_le (fun k => ?_) he hu
  have hw : 0 ≤ w k := by unfold w; positivity
  apply mul_le_mul_of_nonneg_left _ hw
  simpa only [pow_zero,mul_one] using G.exponential_majorant hd f x ha ha1 hL h k 0

end CoverEntropy.Walk
end
