module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Real
open Complex Filter Topology Set

namespace Gromov.EqualMetrics.Theta

def imTau : ℝ := 8 / 25

def tau0 : ℂ := (1 / 2 : ℂ) + (imTau : ℂ) * I

def r0 : ℝ := Real.exp (-Real.pi * imTau)

def q0 : ℂ := I * (r0 : ℂ)

def q0Quart : ℂ := (Real.exp (-Real.pi * imTau / 4) : ℂ)

def tri (n : ℤ) : ℕ := (n * (n + 1) / 2).toNat

lemma r0_pos : 0 < r0 := Real.exp_pos _

lemma r0_eq : r0 = Real.exp (-8 * Real.pi / 25) := by
  simp only [r0, imTau]; ring_nf

lemma r0_lt_37 : r0 < 37 / 100 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : -Real.pi * imTau < -1 := by dsimp [imTau]; linarith
  have h2 : r0 < Real.exp (-1) := Real.exp_lt_exp.mpr h1
  have h3 : (2.71 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h4 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [h4] at h2
  have h5 : (Real.exp 1)⁻¹ < 37 / 100 := by
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  exact h2.trans h5

lemma r0_gt_36 : (36 / 100 : ℝ) < r0 := by
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h1 : -1.006 < -Real.pi * imTau := by dsimp [imTau]; linarith
  have h2 : Real.exp (-1.006) < r0 := Real.exp_lt_exp.mpr h1
  have h3 : Real.exp 1.006 < (100 / 36 : ℝ) := by
    have hsplit : Real.exp 1.006 = Real.exp 1 * Real.exp 0.006 := by rw [← Real.exp_add]; norm_num
    have he1 : Real.exp 1 < 2.7183 := by have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp 0.006 < 1.01 := by
      have hb := Real.exp_bound (x := (0.006 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      have := (abs_le.mp hb).2
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    rw [hsplit]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.006]
  have h4 : (36 / 100 : ℝ) < Real.exp (-1.006) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  exact h4.trans h2

lemma r0_lt_one : r0 < 1 := by linarith [r0_lt_37]

lemma q0_eq_exp : q0 = exp (↑Real.pi * I * tau0) := by
  have h : ↑Real.pi * I * tau0 = ↑(Real.pi / 2) * I + ↑(-Real.pi * imTau) := by
    dsimp [tau0]; push_cast; ring_nf; rw [I_sq]; ring
  rw [h, exp_add, exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [q0, r0, mul_comm, Complex.ofReal_exp]

lemma q0_sq : q0 ^ 2 = -((r0 : ℂ) ^ 2) := by
  simp [q0, mul_pow, I_sq]

lemma norm_q0 : ‖q0‖ = r0 := by
  simp [q0, r0_pos.le]

lemma two_mul_tri (n : ℤ) : (2 * tri n : ℤ) = n * (n + 1) := by
  have hev : Even (n * (n + 1)) := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (2 * k + 1), by subst hk; ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by subst hk; ring⟩
  have hnn : 0 ≤ n * (n + 1) := by
    rcases le_or_gt 0 n with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have hd : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp hev
  dsimp [tri]
  have hdiv : 0 ≤ n * (n + 1) / 2 := Int.ediv_nonneg hnn (by omega)
  rw [Int.toNat_of_nonneg hdiv]
  exact Int.mul_ediv_cancel' hd

lemma tri_neg_sub_one (n : ℤ) : tri (-n - 1) = tri n := by
  have h1 := two_mul_tri (-n - 1)
  have h2 := two_mul_tri n
  have h3 : (-n - 1) * (-n - 1 + 1) = n * (n + 1) := by ring
  omega

lemma tri_succ_eq (n : ℤ) : (tri (n + 1) : ℤ) = (tri n : ℤ) + (n + 1) := by
  have h1 := two_mul_tri (n + 1)
  have h2 := two_mul_tri n
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

lemma tri_sq_bound (n : ℤ) : n.natAbs ^ 2 ≤ 2 * tri n + n.natAbs := by
  have h := two_mul_tri n
  have ha : (n.natAbs : ℤ) = |n| := Int.natCast_natAbs n
  have hz : (n.natAbs : ℤ) ^ 2 ≤ (2 * tri n : ℤ) + (n.natAbs : ℤ) := by
    rw [ha]
    rcases le_or_gt 0 n with hpos | hneg
    · rw [abs_of_nonneg hpos]; nlinarith
    · rw [abs_of_neg hneg]; nlinarith
  exact_mod_cast hz

def t1Term (z : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ tri n * exp ((2 * n + 1 : ℂ) * z * I)

def t2Term (z : ℂ) (n : ℤ) : ℂ :=
  (-(r0 : ℂ) ^ 2) ^ tri n * exp ((2 * n + 1 : ℂ) * z * I)

def t3Term (z : ℂ) (n : ℤ) : ℂ :=
  q0 ^ (n.natAbs ^ 2) * exp ((2 * n : ℂ) * z * I)

def t4Term (z : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * q0 ^ (n.natAbs ^ 2) * exp ((2 * n : ℂ) * z * I)

def t1 (z : ℂ) : ℂ := -I * q0Quart * ∑' n : ℤ, t1Term z n
def t2 (z : ℂ) : ℂ := q0Quart * ∑' n : ℤ, t2Term z n
def t3 (z : ℂ) : ℂ := ∑' n : ℤ, t3Term z n
def t4 (z : ℂ) : ℂ := ∑' n : ℤ, t4Term z n

lemma hasSum_int_of_nat_and_neg {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} {a b : α} (hp : HasSum (fun n : ℕ => f n) a)
    (hn : HasSum (fun n : ℕ => f (-(n : ℤ) - 1)) b) : HasSum f (a + b) := by
  let g1 : ℤ → α := fun k => if 0 ≤ k then f k else 0
  let g2 : ℤ → α := fun k => if 0 ≤ k then 0 else f k
  have h1 : HasSum g1 a := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := Int.ofNat_injective
    refine (hinj.hasSum_iff (f := g1) ?_).mp (hp.congr_fun fun n => by simp [g1])
    intro k hk
    simp only [Set.mem_range, not_exists] at hk
    have hneg : ¬ 0 ≤ k := fun h => hk k.toNat (Int.toNat_of_nonneg h)
    simp [g1, hneg]
  have h2 : HasSum g2 b := by
    have hinj : Function.Injective (fun n : ℕ => -(n : ℤ) - 1) := fun x y h => by dsimp at h; omega
    refine (hinj.hasSum_iff (f := g2) ?_).mp (hn.congr_fun fun n => by
      have hneg : ¬ 0 ≤ (-(n : ℤ) - 1) := by omega
      change (if 0 ≤ -(n : ℤ) - 1 then 0 else f (-(n : ℤ) - 1)) = f (-(n : ℤ) - 1)
      rw [if_neg hneg])
    intro k hk
    simp only [Set.mem_range, not_exists] at hk
    have hpos : 0 ≤ k := by
      by_contra h
      exact hk (-k - 1).toNat (by omega)
    simp [g2, hpos]
  exact (h1.add h2).congr_fun fun k => by dsimp [g1, g2]; split_ifs <;> simp

lemma summable_int_of_nat_and_neg {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℤ → α} (hp : Summable (fun n : ℕ => f n))
    (hn : Summable (fun n : ℕ => f (-(n : ℤ) - 1))) : Summable f :=
  (hasSum_int_of_nat_and_neg hp.hasSum hn.hasSum).summable

lemma tsum_int_eq_tsum_nat_add_tsum_nat_neg_sub_one' {α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] {f : ℤ → α} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n : ℤ) - 1) := by
  have hp : Summable (fun n : ℕ => f n) := hf.comp_injective Int.ofNat_injective
  have hn : Summable (fun n : ℕ => f (-(n : ℤ) - 1)) :=
    hf.comp_injective fun a b h => by omega
  exact (hasSum_int_of_nat_and_neg hp.hasSum hn.hasSum).tsum_eq

lemma summable_rpow_sq_lin {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : ℝ) :
    Summable (fun n : ℤ => ρ ^ (n.natAbs ^ 2) * Real.exp (A * n.natAbs)) := by
  have hhalf : Summable (fun m : ℕ => ρ ^ (m ^ 2) * Real.exp (A * m)) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max (|A| + 1) (-(Real.log ρ)⁻¹ * (|A| + 1)))
    by_cases hρz : ρ = 0
    · subst hρz
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      have hm0 : m ≠ 0 := by simpa using hm
      have hsq : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
      simp [zero_pow hsq]
    · have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
      have hlog : Real.log ρ < 0 := Real.log_neg hρp hρ1
      refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => Real.exp (-(m : ℝ))) ?_ ?_
      · have he := summable_geometric_of_lt_one (Real.exp_pos (-1)).le (by
          rw [Real.exp_lt_one_iff]; norm_num)
        refine he.congr fun m => ?_
        rw [← Real.exp_natCast_mul]; ring_nf
      · filter_upwards [Filter.eventually_ge_atTop M] with m hm
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hρ0 _) (Real.exp_pos _).le)]
        have hpow : ρ ^ (m ^ 2) = Real.exp ((m ^ 2 : ℝ) * Real.log ρ) := by
          rw [show (m ^ 2 : ℝ) = ((m ^ 2 : ℕ) : ℝ) by push_cast; rfl, Real.exp_natCast_mul, Real.exp_log hρp]
        rw [hpow, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hM_ge : -(Real.log ρ)⁻¹ * (|A| + 1) < (m : ℝ) :=
          (lt_of_le_of_lt (le_max_right _ _) hM).trans_le (Nat.cast_le.mpr hm)
        have hmul : |A| + 1 < (m : ℝ) * (-Real.log ρ) := by
          have hpos : 0 < -Real.log ρ := neg_pos.mpr hlog
          have := (mul_lt_mul_iff_of_pos_right hpos).mpr hM_ge
          have hinv : -(Real.log ρ)⁻¹ * (|A| + 1) * (-Real.log ρ) = |A| + 1 := by
            field_simp [hlog.ne]
          linarith
        have hAm : A * (m : ℝ) ≤ |A| * (m : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg m)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine summable_int_of_nat_and_neg ?_ ?_
  · simpa using hhalf
  · have hneg : Summable (fun n : ℕ => ρ ^ ((n + 1) ^ 2) * Real.exp (A * (n + 1))) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hhalf
    refine hneg.congr fun n => ?_
    have hna : (-(n : ℤ) - 1).natAbs = n + 1 := by omega
    simp [hna]

lemma norm_t1Term_le {z : ℂ} {B : ℝ} (hB : |z.im| ≤ B) (n : ℤ) :
    ‖t1Term z n‖ ≤ r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B) := by
  have h1 : ‖(-1 : ℂ) ^ n‖ = 1 := by simp
  have h2 : ‖(-(r0 : ℂ) ^ 2) ^ tri n‖ = r0 ^ (2 * tri n) := by
    rw [norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg r0_pos.le, ← pow_mul]
  have h3 : ‖exp ((2 * n + 1 : ℂ) * z * I)‖ = Real.exp (-(2 * (n : ℝ) + 1) * z.im) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    ring
  rw [t1Term, norm_mul, norm_mul, h1, one_mul, h2, h3]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg r0_pos.le _)
  have habs : |-(2 * (n : ℝ) + 1) * z.im| ≤ (2 * (n.natAbs : ℝ) + 1) * B := by
    rw [abs_mul, abs_neg]
    refine mul_le_mul ?_ hB (abs_nonneg _) (by positivity)
    have htri := abs_add_le (2 * (n : ℝ)) 1
    have h2n : |2 * (n : ℝ)| = 2 * (n.natAbs : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp [Int.cast_abs]
    linarith [abs_one (α := ℝ)]
  linarith [(abs_le.mp habs).2]

lemma norm_t2Term_le {z : ℂ} {B : ℝ} (hB : |z.im| ≤ B) (n : ℤ) :
    ‖t2Term z n‖ ≤ r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B) := by
  have h := norm_t1Term_le hB n
  simpa [t1Term, t2Term, norm_mul] using h

lemma norm_t3Term_le {z : ℂ} {B : ℝ} (hB : |z.im| ≤ B) (n : ℤ) :
    ‖t3Term z n‖ ≤ r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B) * n.natAbs) := by
  have h2 : ‖q0 ^ (n.natAbs ^ 2)‖ = r0 ^ (n.natAbs ^ 2) := by rw [norm_pow, norm_q0]
  have h3 : ‖exp ((2 * n : ℂ) * z * I)‖ = Real.exp (-(2 * (n : ℝ)) * z.im) := by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [t3Term, norm_mul, h2, h3]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg r0_pos.le _)
  have habs : |-(2 * (n : ℝ)) * z.im| ≤ (2 * (n.natAbs : ℝ)) * B := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul (by simp [Int.cast_abs]) hB (abs_nonneg _) (by positivity)
  linarith [(abs_le.mp habs).2]

lemma norm_t4Term_le {z : ℂ} {B : ℝ} (hB : |z.im| ≤ B) (n : ℤ) :
    ‖t4Term z n‖ ≤ r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B) * n.natAbs) := by
  have h := norm_t3Term_le hB n
  simpa [t3Term, t4Term, norm_mul] using h

lemma log_r0_inv_le_two : Real.log r0⁻¹ ≤ 2 := by
  have heq : r0⁻¹ = Real.exp (Real.pi * imTau) := by
    rw [r0, ← Real.exp_neg]; congr 1; ring
  rw [heq, Real.log_exp]
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  dsimp [imTau]; linarith

lemma r0_tri_le_sq_lin (B : ℝ) (n : ℤ) :
    r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B) ≤
      Real.exp B * (r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B + 2) * n.natAbs)) := by
  have hpow : r0 ^ (2 * tri n) ≤ r0 ^ (n.natAbs ^ 2) * r0⁻¹ ^ n.natAbs := by
    have h1 : r0 ^ (2 * tri n + n.natAbs) ≤ r0 ^ (n.natAbs ^ 2) :=
      pow_le_pow_of_le_one r0_pos.le r0_lt_one.le (tri_sq_bound n)
    rw [pow_add] at h1
    calc r0 ^ (2 * tri n) = (r0 ^ (2 * tri n) * r0 ^ n.natAbs) * r0⁻¹ ^ n.natAbs := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ r0_pos.ne', one_pow, mul_one]
      _ ≤ r0 ^ (n.natAbs ^ 2) * r0⁻¹ ^ n.natAbs :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr r0_pos.le) _)
  have hrinv : r0⁻¹ ^ n.natAbs ≤ Real.exp (2 * n.natAbs) := by
    rw [show r0⁻¹ ^ n.natAbs = Real.exp ((n.natAbs : ℝ) * Real.log r0⁻¹) by
      rw [Real.exp_natCast_mul, Real.exp_log (inv_pos.mpr r0_pos)]]
    exact Real.exp_le_exp.mpr (by nlinarith [log_r0_inv_le_two, Nat.cast_nonneg (α := ℝ) n.natAbs])
  calc r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B)
      ≤ (r0 ^ (n.natAbs ^ 2) * Real.exp (2 * n.natAbs)) * Real.exp ((2 * B) * n.natAbs + B) :=
        mul_le_mul_of_nonneg_right (hpow.trans (mul_le_mul_of_nonneg_left hrinv (pow_nonneg r0_pos.le _)))
          (Real.exp_pos _).le
    _ = Real.exp B * (r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B + 2) * n.natAbs)) := by
        rw [show (2 * B + 2) * (n.natAbs : ℝ) = 2 * (n.natAbs : ℝ) + 2 * B * (n.natAbs : ℝ) by ring,
            show 2 * B * (n.natAbs : ℝ) + B = B + 2 * B * (n.natAbs : ℝ) by ring,
            Real.exp_add, Real.exp_add]; ring

lemma summable_t_majorant (B : ℝ) (_hB : 0 ≤ B) :
    Summable (fun n : ℤ => r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B)) :=
  ((summable_rpow_sq_lin r0_pos.le r0_lt_one (2 * B + 2)).mul_left (Real.exp B)).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg r0_pos.le _) (Real.exp_pos _).le) (r0_tri_le_sq_lin B)

lemma summable_rpow_poly {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (A : ℝ) (k : ℕ) :
    Summable (fun n : ℤ => (n.natAbs : ℝ) ^ k * (ρ ^ (n.natAbs ^ 2) * Real.exp (A * n.natAbs))) := by
  by_cases hk0 : k = 0
  · subst hk0; simpa using summable_rpow_sq_lin hρ0 hρ1 A
  have h1 := summable_rpow_sq_lin hρ0 hρ1 (A + k)
  have hk_bd (m : ℕ) : (m : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp (k * m) := by
    have ht : (m : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp m :=
      Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) k
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hle : (m : ℝ) ^ k ≤ (k.factorial : ℝ) * Real.exp m := by
      have := (div_le_iff₀ hfac).mp ht; linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hek : Real.exp m ≤ Real.exp (k * m) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact hle.trans (mul_le_mul_of_nonneg_left hek hfac.le)
  refine (h1.mul_left (k.factorial : ℝ)).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (pow_nonneg hρ0 _) (Real.exp_pos _).le))
    fun n => ?_
  calc (n.natAbs : ℝ) ^ k * (ρ ^ (n.natAbs ^ 2) * Real.exp (A * n.natAbs))
      ≤ ((k.factorial : ℝ) * Real.exp (k * n.natAbs)) * (ρ ^ (n.natAbs ^ 2) * Real.exp (A * n.natAbs)) :=
        mul_le_mul_of_nonneg_right (hk_bd n.natAbs) (mul_nonneg (pow_nonneg hρ0 _) (Real.exp_pos _).le)
    _ = (k.factorial : ℝ) * (ρ ^ (n.natAbs ^ 2) * Real.exp ((A + k) * n.natAbs)) := by
        rw [show (A + k) * (n.natAbs : ℝ) = A * (n.natAbs : ℝ) + k * (n.natAbs : ℝ) by ring, Real.exp_add]; ring

lemma isPreconnected_strip (B : ℝ) : IsPreconnected {w : ℂ | |w.im| < B} := by
  have hc : Convex ℝ {w : ℂ | |w.im| < B} := by
    intro a ha b hb s t hs ht hst
    have him : (s • a + t • b).im = s * a.im + t * b.im := by simp [Complex.add_im]
    change |(s • a + t • b).im| < B
    rw [him]
    calc |s * a.im + t * b.im| ≤ |s * a.im| + |t * b.im| := abs_add_le _ _
      _ = s * |a.im| + t * |b.im| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ < s * B + t * B := by
          have ha' : |a.im| < B := ha
          have hb' : |b.im| < B := hb
          rcases eq_or_lt_of_le hs with rfl | hsp
          · simp at hst; subst hst; simpa using hb'
          · nlinarith
      _ = B := by rw [← add_mul, hst, one_mul]
  exact hc.isPreconnected

lemma differentiable_of_strip_series {g : ℤ → ℂ → ℂ} {g' : ℤ → ℂ → ℂ}
    (hderiv : ∀ n w, HasDerivAt (g n) (g' n w) w)
    (hbd : ∀ B : ℝ, 0 ≤ B → ∃ u : ℤ → ℝ, Summable u ∧
      (∀ n w, |w.im| < B → ‖g' n w‖ ≤ u n) ∧ Summable (fun n => g n 0)) :
    Differentiable ℂ (fun w => ∑' n : ℤ, g n w) := by
  intro z
  let B : ℝ := |z.im| + 1
  have hB : 0 ≤ B := by positivity
  obtain ⟨u, hu, hgu, hg0⟩ := hbd B hB
  have h0 : (0 : ℂ) ∈ {w : ℂ | |w.im| < B} := by change |(0 : ℂ).im| < B; simp [B]; positivity
  have hz : z ∈ {w : ℂ | |w.im| < B} := by change |z.im| < B; simp [B]
  have hhd := hasDerivAt_tsum_of_isPreconnected (u := u) (g := g) (g' := g')
    (t := {w : ℂ | |w.im| < B}) (y₀ := 0) (y := z)
    hu (isOpen_lt continuous_im.abs continuous_const) (isPreconnected_strip B)
    (fun n w _ => hderiv n w) (fun n w hw => hgu n w hw) h0 hg0 hz
  exact hhd.differentiableAt

lemma summable_t_deriv_majorant (B : ℝ) (hB : 0 ≤ B) :
    Summable (fun n : ℤ => (2 * n.natAbs + 1 : ℝ) *
      (r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B))) := by
  have h1 := summable_t_majorant B hB
  have h2 : Summable (fun n : ℤ => (n.natAbs : ℝ) *
      (r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B))) :=
    ((summable_rpow_poly r0_pos.le r0_lt_one (2 * B + 2) 1).mul_left (Real.exp B)).of_nonneg_of_le
      (fun _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg r0_pos.le _) (Real.exp_pos _).le))
      fun n => by
        have hle := r0_tri_le_sq_lin B n
        calc (n.natAbs : ℝ) * (r0 ^ (2 * tri n) * Real.exp ((2 * B) * n.natAbs + B))
            ≤ (n.natAbs : ℝ) * (Real.exp B * (r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B + 2) * n.natAbs))) :=
              mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
          _ = Real.exp B * ((n.natAbs : ℝ) ^ 1 * (r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B + 2) * n.natAbs))) := by
              ring
  exact ((h2.mul_left 2).add h1).congr fun n => by ring

lemma hasDerivAt_t1Term (n : ℤ) (w : ℂ) :
    HasDerivAt (fun u => t1Term u n) (((2 * n + 1 : ℂ) * I) * t1Term w n) w := by
  have h1 : HasDerivAt (fun u : ℂ => (2 * n + 1 : ℂ) * u * I) ((2 * n + 1 : ℂ) * I) w := by
    simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (2 * n + 1 : ℂ)).mul_const I
  have h2 := (Complex.hasDerivAt_exp _ |>.comp w h1).const_mul ((-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ tri n)
  exact h2.congr_deriv (by simp [t1Term]; ring)

lemma hasDerivAt_t2Term (n : ℤ) (w : ℂ) :
    HasDerivAt (fun u => t2Term u n) (((2 * n + 1 : ℂ) * I) * t2Term w n) w := by
  have h1 : HasDerivAt (fun u : ℂ => (2 * n + 1 : ℂ) * u * I) ((2 * n + 1 : ℂ) * I) w := by
    simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (2 * n + 1 : ℂ)).mul_const I
  have h2 := (Complex.hasDerivAt_exp _ |>.comp w h1).const_mul ((-(r0 : ℂ) ^ 2) ^ tri n)
  exact h2.congr_deriv (by simp [t2Term]; ring)

lemma hasDerivAt_t3Term (n : ℤ) (w : ℂ) :
    HasDerivAt (fun u => t3Term u n) (((2 * n : ℂ) * I) * t3Term w n) w := by
  have h1 : HasDerivAt (fun u : ℂ => (2 * n : ℂ) * u * I) ((2 * n : ℂ) * I) w := by
    simpa [mul_assoc] using ((hasDerivAt_id w).const_mul (2 * n : ℂ)).mul_const I
  have h2 := (Complex.hasDerivAt_exp _ |>.comp w h1).const_mul (q0 ^ (n.natAbs ^ 2))
  exact h2.congr_deriv (by simp [t3Term]; ring)

lemma norm_two_n_add_one (n : ℤ) : ‖(2 * n + 1 : ℂ)‖ ≤ 2 * (n.natAbs : ℝ) + 1 := by
  have := norm_add_le (2 * (n : ℂ)) (1 : ℂ)
  have h2n : ‖(2 * (n : ℂ))‖ = 2 * (n.natAbs : ℝ) := by simp [Int.cast_abs]
  simpa [h2n] using this

lemma differentiable_t1 : Differentiable ℂ t1 := by
  have h := differentiable_of_strip_series (g := fun n w => t1Term w n)
    (g' := fun n w => ((2 * n + 1 : ℂ) * I) * t1Term w n) hasDerivAt_t1Term
    fun B hB => ⟨_, summable_t_deriv_majorant B hB,
      fun n w hw => by
        rw [norm_mul, norm_mul, norm_I, mul_one]
        exact mul_le_mul (norm_two_n_add_one n) (norm_t1Term_le hw.le n) (norm_nonneg _) (by positivity),
      (summable_t_majorant 0 le_rfl).of_norm_bounded fun n => norm_t1Term_le (by simp) n⟩
  exact h.const_mul (-I * q0Quart)

lemma differentiable_t2 : Differentiable ℂ t2 := by
  have h := differentiable_of_strip_series (g := fun n w => t2Term w n)
    (g' := fun n w => ((2 * n + 1 : ℂ) * I) * t2Term w n) hasDerivAt_t2Term
    fun B hB => ⟨_, summable_t_deriv_majorant B hB,
      fun n w hw => by
        rw [norm_mul, norm_mul, norm_I, mul_one]
        exact mul_le_mul (norm_two_n_add_one n) (norm_t2Term_le hw.le n) (norm_nonneg _) (by positivity),
      (summable_t_majorant 0 le_rfl).of_norm_bounded fun n => norm_t2Term_le (by simp) n⟩
  exact h.const_mul q0Quart

lemma t1_add_pi (z : ℂ) : t1 (z + Real.pi) = -t1 z := by
  unfold t1
  have ht (n : ℤ) : t1Term (z + Real.pi) n = -t1Term z n := by
    have he : exp ((2 * n + 1 : ℂ) * (z + Real.pi) * I) = -exp ((2 * n + 1 : ℂ) * z * I) := by
      rw [show (2 * n + 1 : ℂ) * (z + Real.pi) * I =
          (2 * n + 1 : ℂ) * z * I + (n : ℂ) * (2 * Real.pi * I) + Real.pi * I by ring,
        exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I]; ring
    simp [t1Term, he]
  simp_rw [ht, tsum_neg]; ring

lemma t2_add_pi (z : ℂ) : t2 (z + Real.pi) = -t2 z := by
  unfold t2
  have ht (n : ℤ) : t2Term (z + Real.pi) n = -t2Term z n := by
    have he : exp ((2 * n + 1 : ℂ) * (z + Real.pi) * I) = -exp ((2 * n + 1 : ℂ) * z * I) := by
      rw [show (2 * n + 1 : ℂ) * (z + Real.pi) * I =
          (2 * n + 1 : ℂ) * z * I + (n : ℂ) * (2 * Real.pi * I) + Real.pi * I by ring,
        exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I]; ring
    simp [t2Term, he]
  simp_rw [ht, tsum_neg]; ring

def negSubOneEquiv : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by ring
  right_inv n := by ring

lemma neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg, eq_comm]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

lemma neg_one_zpow_neg_sub_one (n : ℤ) : (-1 : ℂ) ^ (-n - 1) = -(-1 : ℂ) ^ n := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), neg_one_zpow_neg]
  norm_num

lemma t1_add_pi_div_two (z : ℂ) : t1 (z + Real.pi / 2) = t2 z := by
  unfold t1 t2
  have ht (n : ℤ) : -I * t1Term (z + Real.pi / 2) n = t2Term z n := by
    have he : exp ((2 * n + 1 : ℂ) * (z + Real.pi / 2) * I) =
        I * (-1 : ℂ) ^ n * exp ((2 * n + 1 : ℂ) * z * I) := by
      rw [show (2 * n + 1 : ℂ) * (z + Real.pi / 2) * I =
          (2 * n + 1 : ℂ) * z * I + (n : ℂ) * (Real.pi * I) + (Real.pi / 2 : ℂ) * I by ring,
        exp_add, exp_add, exp_intCast_mul, exp_pi_mul_I, exp_pi_div_two_mul_I]
      ring
    simp only [t1Term, t2Term, he]
    have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; simp
    have hi : -I * I = 1 := by simp
    linear_combination (-(r0 : ℂ) ^ 2) ^ tri n * exp ((2 * n + 1 : ℂ) * z * I) *
      (hi * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) + hm1)
  calc -I * q0Quart * ∑' n : ℤ, t1Term (z + Real.pi / 2) n
      = q0Quart * ∑' n : ℤ, (-I * t1Term (z + Real.pi / 2) n) := by rw [tsum_mul_left]; ring
    _ = q0Quart * ∑' n : ℤ, t2Term z n := by simp_rw [ht]

lemma t2_add_pi_div_two (z : ℂ) : t2 (z + Real.pi / 2) = -t1 z := by
  have h1 := t1_add_pi_div_two (z + Real.pi / 2)
  rw [show z + Real.pi / 2 + Real.pi / 2 = z + Real.pi by ring, t1_add_pi] at h1
  exact h1.symm

lemma t1_neg (z : ℂ) : t1 (-z) = -t1 z := by
  unfold t1
  have h := negSubOneEquiv.tsum_eq (fun n : ℤ => t1Term (-z) n)
  have ht (n : ℤ) : t1Term (-z) (-n - 1) = -t1Term z n := by
    have htri := tri_neg_sub_one n
    have he : (2 * ((-n - 1 : ℤ) : ℂ) + 1) * (-z) * I = (2 * n + 1 : ℂ) * z * I := by push_cast; ring
    simp only [t1Term, htri, neg_one_zpow_neg_sub_one, he]; ring
  rw [show (∑' n : ℤ, t1Term (-z) n) = ∑' n : ℤ, t1Term (-z) (-n - 1) from h.symm]
  simp_rw [ht, tsum_neg]; ring

lemma t2_neg (z : ℂ) : t2 (-z) = t2 z := by
  unfold t2
  have h := negSubOneEquiv.tsum_eq (fun n : ℤ => t2Term (-z) n)
  have ht (n : ℤ) : t2Term (-z) (-n - 1) = t2Term z n := by
    have htri := tri_neg_sub_one n
    have he : (2 * ((-n - 1 : ℤ) : ℂ) + 1) * (-z) * I = (2 * n + 1 : ℂ) * z * I := by push_cast; ring
    simp only [t2Term, htri, he]
  rw [show (∑' n : ℤ, t2Term (-z) n) = ∑' n : ℤ, t2Term (-z) (-n - 1) from h.symm]
  simp_rw [ht]

lemma t1_add_pi_tau (z : ℂ) : t1 (z + Real.pi * tau0) = -q0⁻¹ * exp (-2 * z * I) * t1 z := by
  unfold t1
  have ht (n : ℤ) : t1Term (z + Real.pi * tau0) n =
      -q0⁻¹ * exp (-2 * z * I) * t1Term z (n + 1) := by
    have hexp : exp ((2 * n + 1 : ℂ) * (z + Real.pi * tau0) * I) =
        q0 ^ (2 * n + 1) * exp ((2 * n + 1 : ℂ) * z * I) := by
      have h1 : (2 * n + 1 : ℂ) * (Real.pi * tau0) * I = ((2 * n + 1 : ℤ) : ℂ) * (↑Real.pi * I * tau0) := by
        push_cast; ring
      rw [mul_add, add_mul, exp_add, h1, exp_intCast_mul, ← q0_eq_exp, mul_comm]
    have htri_rel : (-(r0 : ℂ) ^ 2) ^ tri (n + 1) = q0 ^ (2 * (n + 1)) * (-(r0 : ℂ) ^ 2) ^ tri n := by
      have hq2 : q0 ^ (2 * (n + 1)) = (-(r0 : ℂ) ^ 2) ^ (n + 1) := by
        rw [show (2 * (n + 1) : ℤ) = (2 : ℤ) * (n + 1) by ring, zpow_mul, show q0 ^ (2 : ℤ) = q0 ^ 2 by simp, q0_sq]
      rw [hq2, ← zpow_natCast (-(r0 : ℂ) ^ 2) (tri (n + 1)), ← zpow_natCast (-(r0 : ℂ) ^ 2) (tri n),
        ← zpow_add₀ (by simp [r0_pos.ne'] : (-(r0 : ℂ) ^ 2) ≠ 0), tri_succ_eq n]
      congr 1; ring
    have hpow_neg : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [zpow_add₀ (by norm_num)]; simp
    have he2 : exp (-2 * z * I) * exp ((2 * (n + 1 : ℤ) + 1 : ℂ) * z * I) =
        exp ((2 * n + 1 : ℂ) * z * I) := by rw [← exp_add]; congr 1; push_cast; ring
    have hq_cancel : q0⁻¹ * q0 ^ (2 * (n + 1)) = q0 ^ (2 * n + 1) := by
      rw [← zpow_neg_one, ← zpow_add₀ (by simp [q0, r0_pos.ne'] : q0 ≠ 0)]; congr 1; ring
    simp only [t1Term, hexp, htri_rel, hpow_neg]
    calc (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ tri n * (q0 ^ (2 * n + 1) * exp ((2 * n + 1 : ℂ) * z * I))
        = (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ tri n * (q0⁻¹ * q0 ^ (2 * (n + 1)) * (exp (-2 * z * I) * exp ((2 * (n + 1 : ℤ) + 1 : ℂ) * z * I))) := by
          rw [hq_cancel, he2]
      _ = -q0⁻¹ * exp (-2 * z * I) * (-(-1 : ℂ) ^ n * (q0 ^ (2 * (n + 1)) * (-(r0 : ℂ) ^ 2) ^ tri n) * exp ((2 * (n + 1 : ℤ) + 1 : ℂ) * z * I)) := by
          ring
  simp_rw [ht, tsum_mul_left]
  have hsh : (∑' n : ℤ, t1Term z (n + 1)) = ∑' n : ℤ, t1Term z n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => t1Term z n)
  rw [hsh]; ring

lemma t2_add_pi_tau (z : ℂ) : t2 (z + Real.pi * tau0) = q0⁻¹ * exp (-2 * z * I) * t2 z := by
  have h := t1_add_pi_tau (z + Real.pi / 2)
  rw [show z + Real.pi / 2 + Real.pi * tau0 = z + Real.pi * tau0 + Real.pi / 2 by ring,
    t1_add_pi_div_two, t1_add_pi_div_two] at h
  have he : exp (-2 * (z + Real.pi / 2) * I) = -exp (-2 * z * I) := by
    rw [show -2 * (z + Real.pi / 2) * I = -2 * z * I - Real.pi * I by ring,
      exp_sub, exp_pi_mul_I]; ring
  rw [he] at h; linear_combination h

lemma t1_zero : t1 0 = 0 := by
  have h := t1_neg 0; rw [neg_zero] at h; linear_combination h / 2

lemma t2_pi_div_two : t2 (Real.pi / 2) = 0 := by
  have := t2_add_pi_div_two 0; simpa [t1_zero] using this

lemma doubly_periodic_const {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h1 : ∀ z, F (z + Real.pi) = F z) (h2 : ∀ z, F (z + Real.pi * tau0) = F z) :
    ∀ z w, F z = F w := by
  let K : Set ℂ := {z : ℂ | ∃ s t : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
    z = (s : ℂ) * Real.pi + (t : ℂ) * (Real.pi * tau0)}
  have hK : IsCompact K := by
    have himg : K = (fun p : ℝ × ℝ => (p.1 : ℂ) * Real.pi + (p.2 : ℂ) * (Real.pi * tau0)) '' (Icc 0 1 ×ˢ Icc 0 1) := by
      ext z; constructor
      · rintro ⟨s, t, hs, ht, rfl⟩; exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩; exact ⟨s, t, hs, ht, rfl⟩
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn hF.continuous.continuousOn
  have hper1 (m : ℤ) (z : ℂ) : F (z + (m : ℂ) * Real.pi) = F z := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + (((k : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, h1]
      exact ih
    | pred k ih =>
      have := (h1 (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * Real.pi)).symm
      rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = z + ((-(k : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at this
      exact this.trans ih
  have hper2 (m : ℤ) (z : ℂ) : F (z + (m : ℂ) * (Real.pi * tau0)) = F z := by
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show z + (((k : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (z + (((k : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, h2]
      exact ih
    | pred k ih =>
      have := (h2 (z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))).symm
      rw [show z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = z + ((-(k : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at this
      exact this.trans ih
  have hbdd : Bornology.IsBounded (Set.range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    let t_real : ℝ := z.im / (Real.pi * imTau)
    let m₂ : ℤ := ⌊t_real⌋
    let t : ℝ := t_real - m₂
    let s_real : ℝ := (z.re - t_real * (Real.pi / 2)) / Real.pi
    let m₁ : ℤ := ⌊s_real⌋
    let s : ℝ := s_real - m₁
    let z₀ : ℂ := (s : ℂ) * Real.pi + (t : ℂ) * (Real.pi * tau0)
    have hpt_im : (Real.pi * tau0).im = Real.pi * imTau := by simp [tau0, Complex.mul_im]
    have hpt_re : (Real.pi * tau0).re = Real.pi / 2 := by simp [tau0, Complex.mul_re]; ring
    have hz_eq : z = z₀ + (m₁ : ℂ) * Real.pi + (m₂ : ℂ) * (Real.pi * tau0) := by
      have hp_pos : (Real.pi * imTau) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (by norm_num [imTau])
      apply Complex.ext
      · change z.re = ((s : ℂ) * ↑Real.pi + (t : ℂ) * (↑Real.pi * tau0) + ↑m₁ * ↑Real.pi + ↑m₂ * (↑Real.pi * tau0)).re
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, sub_zero, hpt_re]
        have hs_eq : s + (m₁ : ℝ) = s_real := by dsimp [s]; ring
        have ht_eq : t + (m₂ : ℝ) = t_real := by dsimp [t]; ring
        calc z.re = s_real * Real.pi + t_real * (Real.pi / 2) := by dsimp [s_real]; field_simp [Real.pi_pos.ne']; ring
          _ = (s + m₁) * Real.pi + (t + m₂) * (Real.pi / 2) := by rw [hs_eq, ht_eq]
          _ = s * Real.pi + t * (Real.pi / 2) + m₁ * Real.pi + m₂ * (Real.pi / 2) := by ring
      · change z.im = ((s : ℂ) * ↑Real.pi + (t : ℂ) * (↑Real.pi * tau0) + ↑m₁ * ↑Real.pi + ↑m₂ * (↑Real.pi * tau0)).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, hpt_im, mul_zero]
        have ht_eq : t + (m₂ : ℝ) = t_real := by dsimp [t]; ring
        calc z.im = t_real * (Real.pi * imTau) := by dsimp [t_real]; rw [div_mul_cancel₀ _ hp_pos]
          _ = (t + m₂) * (Real.pi * imTau) := by rw [ht_eq]
          _ = 0 + t * (Real.pi * imTau) + m₂ * (Real.pi * imTau) := by ring
    have hz₀_K : z₀ ∈ K := ⟨s, t,
      ⟨sub_nonneg.mpr (Int.floor_le s_real), (sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one s_real]))⟩,
      ⟨sub_nonneg.mpr (Int.floor_le t_real), (sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t_real]))⟩,
      rfl⟩
    rw [hz_eq, hper2 m₂, hper1 m₁]
    exact hC z₀ (hM hz₀_K)
  exact fun z w => hF.apply_eq_apply_of_bounded hbdd z w

lemma t1_real_series (x : ℝ) :
    t1 x = ((2 * Real.exp (-Real.pi * imTau / 4) *
      ∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) := by
  have hsum : Summable (fun n : ℤ => t1Term x n) :=
    (summable_t_majorant 0 le_rfl).of_norm_bounded fun n => norm_t1Term_le (by simp) n
  have hsplit := tsum_int_eq_tsum_nat_add_tsum_nat_neg_sub_one' hsum
  have hpair (n : ℕ) : t1Term x n + t1Term x (-(n : ℤ) - 1) =
      I * (2 * ((-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)) : ℝ) := by
    have htri := tri_neg_sub_one n
    have hpow : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -(-1 : ℂ) ^ (n : ℤ) := neg_one_zpow_neg_sub_one n
    have hsin : exp ((2 * (n : ℂ) + 1) * x * I) - exp (-((2 * (n : ℂ) + 1) * x * I)) =
        2 * I * (Real.sin ((2 * n + 1 : ℝ) * x) : ℂ) := by
      have ha : (2 * (n : ℂ) + 1) * x * I = (((2 * n + 1 : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [ha, ← neg_mul, ← Complex.ofReal_neg, exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp only [t1Term, htri, hpow, zpow_natCast]
    have h2 : (-(r0 : ℂ) ^ 2) ^ tri n = (-1 : ℂ) ^ tri n * (r0 : ℂ) ^ (2 * tri n) := by
      rw [show -(r0 : ℂ) ^ 2 = (-1 : ℂ) * (r0 : ℂ) ^ 2 by ring, mul_pow, ← pow_mul]
    rw [h2, show (2 * ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1) * x * I = -((2 * (n : ℂ) + 1) * x * I) by push_cast; ring]
    calc (-1 : ℂ) ^ n * ((-1 : ℂ) ^ tri n * (r0 : ℂ) ^ (2 * tri n)) * exp ((2 * (n : ℂ) + 1) * x * I) +
          -(-1 : ℂ) ^ n * ((-1 : ℂ) ^ tri n * (r0 : ℂ) ^ (2 * tri n)) * exp (-((2 * (n : ℂ) + 1) * x * I))
        = (-1 : ℂ) ^ n * (-1 : ℂ) ^ tri n * (r0 : ℂ) ^ (2 * tri n) *
            (exp ((2 * (n : ℂ) + 1) * x * I) - exp (-((2 * (n : ℂ) + 1) * x * I))) := by ring
      _ = I * (2 * ((-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)) : ℝ) := by
          rw [hsin, pow_add]; push_cast; ring
  unfold t1
  have hs1 : Summable (fun n : ℕ => t1Term x n) := hsum.comp_injective Int.ofNat_injective
  have hs2 : Summable (fun n : ℕ => t1Term x (-(n : ℤ) - 1)) :=
    hsum.comp_injective fun a b h => by omega
  rw [hsplit, ← hs1.tsum_add hs2]
  simp_rw [hpair, tsum_mul_left, ← Complex.ofReal_tsum, q0Quart]
  rw [tsum_mul_left, Complex.ofReal_mul]
  have hi : -I * I = 1 := by simp
  calc -I * (Real.exp (-Real.pi * imTau / 4) : ℂ) *
        (I * ((2 : ℂ) * ↑(∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x))))
      = (-I * I) * (2 : ℂ) * (Real.exp (-Real.pi * imTau / 4) : ℂ) *
        ↑(∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)) := by ring
    _ = ↑(2 * Real.exp (-Real.pi * imTau / 4) *
        ∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)) := by
        rw [hi, one_mul]; push_cast; ring

lemma t2_real_series (x : ℝ) :
    t2 x = ((2 * Real.exp (-Real.pi * imTau / 4) *
      ∑' n : ℕ, (-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * x) : ℝ) : ℂ) := by
  have hsum : Summable (fun n : ℤ => t2Term x n) :=
    (summable_t_majorant 0 le_rfl).of_norm_bounded fun n => norm_t2Term_le (by simp) n
  have hsplit := tsum_int_eq_tsum_nat_add_tsum_nat_neg_sub_one' hsum
  have hpair (n : ℕ) : t2Term x n + t2Term x (-(n : ℤ) - 1) =
      (2 * ((-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * x)) : ℝ) := by
    have htri := tri_neg_sub_one n
    have hcos : exp ((2 * (n : ℂ) + 1) * x * I) + exp (-((2 * (n : ℂ) + 1) * x * I)) =
        2 * (Real.cos ((2 * n + 1 : ℝ) * x) : ℂ) := by
      have ha : (2 * (n : ℂ) + 1) * x * I = (((2 * n + 1 : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [ha, ← neg_mul, ← Complex.ofReal_neg, exp_ofReal_mul_I, exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have h2 : (-(r0 : ℂ) ^ 2) ^ tri n = (-1 : ℂ) ^ tri n * (r0 : ℂ) ^ (2 * tri n) := by
      rw [show -(r0 : ℂ) ^ 2 = (-1 : ℂ) * (r0 : ℂ) ^ 2 by ring, mul_pow, ← pow_mul]
    simp only [t2Term, htri, h2, Int.cast_natCast,
      show (2 * ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1) * x * I = -((2 * (n : ℂ) + 1) * x * I) by push_cast; ring]
    rw [← mul_add, hcos]; push_cast; ring
  have hs1 : Summable (fun n : ℕ => t2Term x n) := hsum.comp_injective Int.ofNat_injective
  have hs2 : Summable (fun n : ℕ => t2Term x (-(n : ℤ) - 1)) :=
    hsum.comp_injective fun a b h => by omega
  unfold t2
  rw [hsplit, ← hs1.tsum_add hs2]
  simp_rw [hpair, ← Complex.ofReal_tsum, tsum_mul_left, q0Quart]
  push_cast; ring

lemma conj_t1 (z : ℂ) : starRingEnd ℂ (t1 z) = t1 (starRingEnd ℂ z) := by
  have h1 : Differentiable ℂ (fun w => starRingEnd ℂ (t1 (starRingEnd ℂ w))) := by
    intro w
    have h := (differentiable_t1 (starRingEnd ℂ w)).hasDerivAt
    have hd : HasDerivAt (fun u => starRingEnd ℂ (t1 (starRingEnd ℂ u)))
        (starRingEnd ℂ (deriv t1 (starRingEnd ℂ w))) w := by
      rw [hasDerivAt_iff_tendsto_slope] at h ⊢
      have heq : slope (fun y => starRingEnd ℂ (t1 (starRingEnd ℂ y))) w =
          fun u => starRingEnd ℂ (slope t1 (starRingEnd ℂ w) (starRingEnd ℂ u)) := by
        funext u; simp [slope, smul_eq_mul, map_mul, map_inv₀, map_sub]
      rw [heq]
      have ht : Tendsto (starRingEnd ℂ) (𝓝[≠] w) (𝓝[≠] (starRingEnd ℂ w)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu h' =>
            hu (by simpa using congrArg (starRingEnd ℂ) h'))
      exact continuous_conj.continuousAt.tendsto.comp (h.comp ht)
    exact hd.differentiableAt
  have hdiff : ∀ x : ℝ, starRingEnd ℂ (t1 (starRingEnd ℂ x)) = t1 x := fun x => by
    rw [conj_ofReal, t1_real_series x, conj_ofReal]
  have hEq : (fun w => starRingEnd ℂ (t1 (starRingEnd ℂ w))) = t1 := by
    have hana1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (t1 (starRingEnd ℂ w))) univ :=
      analyticOnNhd_univ_iff_differentiable.mpr h1
    have hana2 : AnalyticOnNhd ℂ t1 univ :=
      analyticOnNhd_univ_iff_differentiable.mpr differentiable_t1
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), starRingEnd ℂ (t1 (starRingEnd ℂ w)) = t1 w := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
      have hne : ((r / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hr).ne'
      refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hball (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith), hne⟩, hdiff (r / 2)⟩
    exact funext fun w =>
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hana1 hana2 isPreconnected_univ
        (mem_univ 0) hfreq (mem_univ w)
  have := congrFun hEq (starRingEnd ℂ z)
  simpa using this

lemma conj_t2 (z : ℂ) : starRingEnd ℂ (t2 z) = t2 (starRingEnd ℂ z) := by
  have h := conj_t1 (z + Real.pi / 2)
  have hr : starRingEnd ℂ (z + (Real.pi : ℂ) / 2) = starRingEnd ℂ z + (Real.pi : ℂ) / 2 := by
    rw [map_add, map_div₀, conj_ofReal, map_ofNat]
  rw [t1_add_pi_div_two, hr, t1_add_pi_div_two] at h
  exact h

lemma differentiable_t3 : Differentiable ℂ t3 := by
  refine differentiable_of_strip_series (g := fun n w => t3Term w n)
    (g' := fun n w => ((2 * n : ℂ) * I) * t3Term w n) hasDerivAt_t3Term
    fun B hB => ⟨fun n => (2 * n.natAbs : ℝ) * (r0 ^ (n.natAbs ^ 2) * Real.exp ((2 * B) * n.natAbs)),
      ((summable_rpow_poly r0_pos.le r0_lt_one (2 * B) 1).mul_left 2).congr fun n => by ring,
      fun n w hw => by
        rw [norm_mul, norm_mul, norm_I, mul_one,
          show ‖(2 * (n : ℂ))‖ = 2 * (n.natAbs : ℝ) by simp [Int.cast_abs]]
        exact mul_le_mul_of_nonneg_left (norm_t3Term_le hw.le n) (by positivity),
      (summable_rpow_sq_lin r0_pos.le r0_lt_one 0).of_norm_bounded fun n => by
        simpa using norm_t3Term_le (z := 0) (B := 0) (by simp) n⟩

lemma t3_add_pi (z : ℂ) : t3 (z + Real.pi) = t3 z := by
  unfold t3
  have ht (n : ℤ) : t3Term (z + Real.pi) n = t3Term z n := by
    have he : exp ((2 * n : ℂ) * (z + Real.pi) * I) = exp ((2 * n : ℂ) * z * I) := by
      rw [show (2 * n : ℂ) * (z + Real.pi) * I = (2 * n : ℂ) * z * I + (n : ℂ) * (2 * Real.pi * I) by ring,
        exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    simp [t3Term, he]
  simp_rw [ht]

lemma t3_add_pi_div_two (z : ℂ) : t3 (z + Real.pi / 2) = t4 z := by
  unfold t3 t4
  have ht (n : ℤ) : t3Term (z + Real.pi / 2) n = t4Term z n := by
    have he : exp ((2 * n : ℂ) * (z + Real.pi / 2) * I) = (-1 : ℂ) ^ n * exp ((2 * n : ℂ) * z * I) := by
      rw [show (2 * n : ℂ) * (z + Real.pi / 2) * I = (2 * n : ℂ) * z * I + (n : ℂ) * (Real.pi * I) by ring,
        exp_add, exp_intCast_mul, exp_pi_mul_I, mul_comm]
    simp [t3Term, t4Term, he]; ring
  simp_rw [ht]

lemma t4_add_pi_div_two (z : ℂ) : t4 (z + Real.pi / 2) = t3 z := by
  rw [← t3_add_pi_div_two, show z + Real.pi / 2 + Real.pi / 2 = z + Real.pi by ring, t3_add_pi]

lemma t4_add_pi (z : ℂ) : t4 (z + Real.pi) = t4 z := by
  rw [← t3_add_pi_div_two, show z + Real.pi + Real.pi / 2 = (z + Real.pi / 2) + Real.pi by ring,
    t3_add_pi, t3_add_pi_div_two]

lemma differentiable_t4 : Differentiable ℂ t4 := by
  have heq : t4 = fun z => t3 (z + Real.pi / 2) := funext fun z => (t3_add_pi_div_two z).symm
  rw [heq]; exact differentiable_t3.comp (differentiable_id.add_const _)

lemma t3_add_pi_tau (z : ℂ) : t3 (z + Real.pi * tau0) = q0⁻¹ * exp (-2 * z * I) * t3 z := by
  unfold t3
  have ht (n : ℤ) : t3Term (z + Real.pi * tau0) n = q0⁻¹ * exp (-2 * z * I) * t3Term z (n + 1) := by
    have hexp : exp ((2 * n : ℂ) * (z + Real.pi * tau0) * I) = q0 ^ (2 * n) * exp ((2 * n : ℂ) * z * I) := by
      rw [show (2 * n : ℂ) * (z + Real.pi * tau0) * I =
          (2 * n : ℂ) * z * I + ((2 * n : ℤ) : ℂ) * (↑Real.pi * I * tau0) by push_cast; ring,
        exp_add, exp_intCast_mul, ← q0_eq_exp, mul_comm]
    have hq_rel : q0 ^ ((n + 1).natAbs ^ 2 : ℕ) = q0 ^ (2 * n + 1) * q0 ^ (n.natAbs ^ 2 : ℕ) := by
      rw [← zpow_natCast q0, ← zpow_natCast q0, ← zpow_add₀ (by simp [q0, r0_pos.ne'] : q0 ≠ 0)]
      congr 1; simp only [Int.natCast_pow, Int.natCast_natAbs, sq_abs]; ring
    have he2 : exp (-2 * z * I) * exp ((2 * (n + 1 : ℤ) : ℂ) * z * I) = exp ((2 * n : ℂ) * z * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have hqc : q0⁻¹ * q0 ^ (2 * n + 1) = q0 ^ (2 * n) := by
      rw [← zpow_neg_one, ← zpow_add₀ (by simp [q0, r0_pos.ne'] : q0 ≠ 0)]; congr 1; ring
    simp only [t3Term, hexp, hq_rel]
    rw [← he2, ← hqc]; ring
  simp_rw [ht, tsum_mul_left]
  have hsh : (∑' n : ℤ, t3Term z (n + 1)) = ∑' n : ℤ, t3Term z n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => t3Term z n)
  rw [hsh]

lemma t4_add_pi_tau (z : ℂ) : t4 (z + Real.pi * tau0) = -q0⁻¹ * exp (-2 * z * I) * t4 z := by
  have h := t3_add_pi_tau (z + Real.pi / 2)
  rw [show z + Real.pi / 2 + Real.pi * tau0 = z + Real.pi * tau0 + Real.pi / 2 by ring,
    t3_add_pi_div_two, t3_add_pi_div_two] at h
  have he : exp (-2 * (z + Real.pi / 2) * I) = -exp (-2 * z * I) := by
    rw [show -2 * (z + Real.pi / 2) * I = -2 * z * I - Real.pi * I by ring, exp_sub, exp_pi_mul_I]; ring
  rw [he] at h; simpa [neg_mul] using h

lemma t1_add_half_pi_tau (z : ℂ) :
    t1 (z + Real.pi * tau0 / 2) =
      exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-z * I) * t4 z := by
  unfold t1 t4
  have hq_ne : q0 ≠ 0 := by simp [q0, r0_pos.ne']
  have ht (n : ℤ) : t1Term (z + Real.pi * tau0 / 2) n =
      -exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * q0⁻¹ * exp (-z * I) * t4Term z (n + 1) := by
    have he_half : exp ((2 * n + 1 : ℂ) * (Real.pi * tau0 / 2) * I) =
        exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * q0 ^ n := by
      have h1 : (2 * n + 1 : ℂ) * (Real.pi * tau0 / 2) * I =
          (n : ℂ) * (↑Real.pi * I * tau0) + (↑Real.pi * I / 4 + ↑(-Real.pi * imTau / 2)) := by
        dsimp [tau0]; push_cast; ring_nf; rw [I_sq]; ring
      rw [h1, exp_add, exp_add, exp_intCast_mul, ← q0_eq_exp, ← ofReal_exp]; ring
    have hexp : exp ((2 * n + 1 : ℂ) * (z + Real.pi * tau0 / 2) * I) =
        exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * q0 ^ n *
          exp ((2 * n + 1 : ℂ) * z * I) := by
      rw [mul_add, add_mul, exp_add, he_half]; ring
    have htri_q : (-(r0 : ℂ) ^ 2) ^ tri n * q0 ^ n = q0⁻¹ * q0 ^ ((n + 1).natAbs ^ 2 : ℕ) := by
      have h1 : (-(r0 : ℂ) ^ 2) ^ tri n = q0 ^ (2 * tri n : ℤ) := by
        rw [show (2 * tri n : ℤ) = (2 : ℤ) * (tri n : ℤ) by ring, zpow_mul,
          show q0 ^ (2 : ℤ) = q0 ^ 2 by simp, q0_sq, zpow_natCast]
      rw [h1, ← zpow_add₀ hq_ne, ← zpow_natCast q0, ← zpow_neg_one, ← zpow_add₀ hq_ne]
      congr 1
      have ht2 := two_mul_tri n
      simp only [Int.natCast_pow, Int.natCast_natAbs, sq_abs]
      linarith
    have hpow_neg : (-1 : ℂ) ^ n = -(-1 : ℂ) ^ (n + 1) := by
      have h1 : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [zpow_add₀ (by norm_num)]; simp
      rw [h1, neg_neg]
    have he2 : exp (-z * I) * exp ((2 * (n + 1 : ℤ) : ℂ) * z * I) = exp ((2 * n + 1 : ℂ) * z * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    simp only [t1Term, t4Term, hexp]
    rw [show (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ tri n *
          (exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * q0 ^ n * exp ((2 * n + 1 : ℂ) * z * I)) =
        exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) *
          ((-1 : ℂ) ^ n * ((-(r0 : ℂ) ^ 2) ^ tri n * q0 ^ n) * exp ((2 * n + 1 : ℂ) * z * I)) by ring,
      htri_q, hpow_neg, ← he2]
    ring
  simp_rw [ht, tsum_mul_left]
  have hsh : (∑' n : ℤ, t4Term z (n + 1)) = ∑' n : ℤ, t4Term z n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => t4Term z n)
  rw [hsh]
  simp only [q0Quart, q0]
  have hr_eq : (Real.exp (-Real.pi * imTau / 4) : ℂ) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * (r0 : ℂ)⁻¹ =
      (Real.exp (Real.pi * imTau / 4) : ℂ) := by
    rw [r0, ← ofReal_inv, ← Real.exp_neg, ← ofReal_mul, ← ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hi_eq : -I * (I)⁻¹ * (-1 : ℂ) = 1 := by simp
  calc -I * (Real.exp (-Real.pi * imTau / 4) : ℂ) *
        (-exp (↑Real.pi * I / 4) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * (I * (r0 : ℂ))⁻¹ * exp (-z * I) * ∑' n : ℤ, t4Term z n)
      = (-I * I⁻¹ * (-1)) * exp (↑Real.pi * I / 4) *
        ((Real.exp (-Real.pi * imTau / 4) : ℂ) * (Real.exp (-Real.pi * imTau / 2) : ℂ) * (r0 : ℂ)⁻¹) *
        exp (-z * I) * ∑' n : ℤ, t4Term z n := by rw [mul_inv]; ring
    _ = exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-z * I) * ∑' n : ℤ, t4Term z n := by
        rw [hi_eq, one_mul, hr_eq]

lemma conj_t3 (z : ℂ) : starRingEnd ℂ (t3 z) = t4 (starRingEnd ℂ z) := by
  unfold t3 t4
  rw [Complex.conj_tsum]
  have h := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => t4Term (starRingEnd ℂ z) n)
  rw [← h]
  congr 1; funext n
  have hq : starRingEnd ℂ (q0 ^ (n.natAbs ^ 2)) = (-1 : ℂ) ^ (-n) * q0 ^ (n.natAbs ^ 2) := by
    rw [map_pow]
    have hc : starRingEnd ℂ q0 = -q0 := by simp [q0]
    rw [hc, show -q0 = (-1 : ℂ) * q0 by ring, mul_pow]
    congr 1
    rw [← zpow_natCast (-1 : ℂ), neg_one_zpow_neg]
    have hev : 2 ∣ ((n.natAbs ^ 2 : ℕ) : ℤ) - n := by
      have h1 : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by simp [sq_abs]
      rw [h1]
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact ⟨2 * k ^ 2 - k, by ring⟩
      · rw [hk]; exact ⟨2 * k ^ 2 + k, by ring⟩
    obtain ⟨m, hm⟩ := hev
    have : ((n.natAbs ^ 2 : ℕ) : ℤ) = n + 2 * m := by linarith
    rw [this, zpow_add₀ (by norm_num), zpow_mul]; simp
  simp only [t3Term, t4Term, map_mul, hq, ← Complex.exp_conj, map_ofNat, map_intCast, conj_I,
    Equiv.neg_apply, Int.natAbs_neg]
  congr 1; congr 1; push_cast; ring

lemma conj_t4 (z : ℂ) : starRingEnd ℂ (t4 z) = t3 (starRingEnd ℂ z) := by
  have h := conj_t3 (starRingEnd ℂ z)
  have := congrArg (starRingEnd ℂ) h
  simpa using this.symm

lemma t1_zero_iff (z : ℂ) :
    t1 z = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
  constructor
  · intro hz
    let t_r : ℝ := z.im / (Real.pi * imTau)
    let n0 : ℤ := round t_r
    let z1 : ℂ := z - (n0 : ℂ) * (Real.pi * tau0)
    have hpt_im : (Real.pi * tau0).im = Real.pi * imTau := by simp [tau0, Complex.mul_im]
    have hp_pos : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
    have hy : |z1.im| ≤ Real.pi * imTau / 2 := by
      have him : z1.im = z.im - (n0 : ℝ) * (Real.pi * imTau) := by
        simp [z1, hpt_im, Complex.sub_im, Complex.mul_im]
      rw [him]
      have h1 : |t_r - (n0 : ℝ)| ≤ 1 / 2 := abs_sub_round t_r
      have h2 : z.im - (n0 : ℝ) * (Real.pi * imTau) = (t_r - (n0 : ℝ)) * (Real.pi * imTau) := by
        dsimp [t_r]; rw [sub_mul, div_mul_cancel₀ _ hp_pos.ne']
      rw [h2, abs_mul, abs_of_pos hp_pos]; nlinarith
    have hz1_0 : t1 z1 = 0 := by
      have hper (k : ℤ) (w : ℂ) : t1 w = 0 ↔ t1 (w + (k : ℂ) * (Real.pi * tau0)) = 0 := by
        induction k using Int.induction_on with
        | zero => simp
        | succ r ih =>
          rw [show w + (((r : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) =
              (w + (r : ℂ) * (Real.pi * tau0)) + Real.pi * tau0 by push_cast; ring,
            t1_add_pi_tau, mul_eq_zero, mul_eq_zero]
          have hne1 : -q0⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by simp [q0, r0_pos.ne']))
          have hne2 : exp (-2 * (w + (r : ℂ) * (Real.pi * tau0)) * I) ≠ 0 := exp_ne_zero _
          simp [hne1, ih]
        | pred r ih =>
          have h := t1_add_pi_tau (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
          rw [show w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 =
              w + ((-(r : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
          have hne1 : -q0⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by simp [q0, r0_pos.ne']))
          have hne2 : exp (-2 * (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 := exp_ne_zero _
          have hiff : t1 (w + ((-(r : ℤ) : ℤ) : ℂ) * (Real.pi * tau0)) = 0 ↔
              t1 (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            rw [h, mul_eq_zero, mul_eq_zero]; simp [hne1]
          exact ih.trans hiff
      have h := (hper n0 z1).mpr
      have heq : z1 + (n0 : ℂ) * (Real.pi * tau0) = z := by simp [z1]
      exact h (by rwa [heq])
    have hsin_geom (n : ℕ) (w : ℂ) :
        sin ((2 * n + 1 : ℂ) * w) = sin w * ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * w * I) := by
      induction n with
      | zero => simp
      | succ k ih =>
        have hsum_eq : ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ), exp (2 * (j : ℂ) * w * I) =
            (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), exp (2 * (j : ℂ) * w * I)) +
            exp (2 * ((k + 1 : ℕ) : ℂ) * w * I) + exp (-2 * ((k + 1 : ℕ) : ℂ) * w * I) := by
          have h1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
              insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
          simp only [Int.cast_neg, Int.cast_natCast]
          have he2 : exp (2 * -((k + 1 : ℕ) : ℂ) * w * I) = exp (-2 * ((k + 1 : ℕ) : ℂ) * w * I) := by
            congr 1; ring
          rw [he2]; ring
        rw [hsum_eq, mul_add, mul_add, ← ih]
        have htrig : sin ((2 * (k : ℂ) + 1) * w) +
            sin w * (exp (2 * ((k + 1 : ℕ) : ℂ) * w * I) + exp (-2 * ((k + 1 : ℕ) : ℂ) * w * I)) =
            sin ((2 * ((k + 1 : ℕ) : ℂ) + 1) * w) := by
          have he : exp (2 * ((k + 1 : ℕ) : ℂ) * w * I) + exp (-2 * ((k + 1 : ℕ) : ℂ) * w * I) =
              2 * cos (2 * ((k + 1 : ℕ) : ℂ) * w) := by
            rw [Complex.cos]; congr 1 <;> ring_nf
          rw [he]
          have hprod : 2 * sin w * cos (2 * ((k + 1 : ℕ) : ℂ) * w) =
              sin ((2 * (k : ℂ) + 3) * w) - sin ((2 * (k : ℂ) + 1) * w) := by
            have ha := Complex.sin_add ((2 * (k : ℂ) + 2) * w) w
            have hb := Complex.sin_sub ((2 * (k : ℂ) + 2) * w) w
            push_cast; rw [show (2 * (k : ℂ) + 3) * w = (2 * (k : ℂ) + 2) * w + w by ring,
              show (2 * (k : ℂ) + 1) * w = (2 * (k : ℂ) + 2) * w - w by ring, ha, hb]; ring
          push_cast at hprod ⊢
          rw [show (2 * ((k : ℂ) + 1) + 1) * w = (2 * (k : ℂ) + 3) * w by ring]
          linear_combination hprod
        rw [show sin ((2 * ((k + 1 : ℕ) : ℂ) + 1) * w) = sin ((2 * (k : ℂ) + 1) * w) +
            sin w * (exp (2 * ((k + 1 : ℕ) : ℂ) * w * I) + exp (-2 * ((k + 1 : ℕ) : ℂ) * w * I)) from htrig.symm]
        ring
    have hpair_z1 (n : ℕ) :
        t1Term z1 n + t1Term z1 (-(n : ℤ) - 1) =
          2 * I * (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * sin ((2 * n + 1 : ℂ) * z1) := by
      have htri := tri_neg_sub_one n
      have htn : tri n = n * (n + 1) / 2 := by
        have ht2 := two_mul_tri n
        have : (2 * tri n : ℤ) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; exact ht2
        have hnat : 2 * tri n = n * (n + 1) := by exact_mod_cast this
        omega
      have hpow : (-1 : ℂ) ^ (-(n : ℤ) - 1) = -(-1 : ℂ) ^ n := by
        simpa [zpow_natCast] using neg_one_zpow_neg_sub_one n
      have hsin_eq : exp ((2 * (n : ℂ) + 1) * z1 * I) - exp (-((2 * (n : ℂ) + 1) * z1 * I)) =
          2 * I * sin ((2 * n + 1 : ℂ) * z1) := by
        rw [Complex.sin]; field_simp [I_ne_zero]; rw [I_sq]; ring_nf
      simp only [t1Term, htri, htn, hpow, zpow_natCast,
        show (2 * ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1) * z1 * I = -((2 * (n : ℂ) + 1) * z1 * I) by push_cast; ring]
      calc (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * exp ((2 * (n : ℂ) + 1) * z1 * I) +
            -(-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * exp (-((2 * (n : ℂ) + 1) * z1 * I))
          = (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) *
              (exp ((2 * (n : ℂ) + 1) * z1 * I) - exp (-((2 * (n : ℂ) + 1) * z1 * I))) := by ring
        _ = 2 * I * (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * sin ((2 * n + 1 : ℂ) * z1) := by
            rw [hsin_eq]; ring
    have hsplit_nat : ∑' n : ℤ, t1Term z1 n =
        ∑' n : ℕ, (2 * I * (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * sin ((2 * n + 1 : ℂ) * z1)) := by
      have hsum : Summable (fun n : ℤ => t1Term z1 n) :=
        (summable_t_majorant (Real.pi * imTau / 2) (by positivity)).of_norm_bounded fun n => norm_t1Term_le hy n
      have hs1 : Summable (fun n : ℕ => t1Term z1 n) := hsum.comp_injective Int.ofNat_injective
      have hs2 : Summable (fun n : ℕ => t1Term z1 (-(n : ℤ) - 1)) :=
        hsum.comp_injective fun a b h => by omega
      rw [tsum_int_eq_tsum_nat_add_tsum_nat_neg_sub_one' hsum, ← hs1.tsum_add hs2]
      congr 1; funext n; exact hpair_z1 n
    have hcoeff_bd (n : ℕ) :
        ‖(-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) *
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)‖ ≤
        (if n = 1 then 2 * r0 ^ 2 + r0 else (2 * n + 1 : ℝ) * r0 ^ (n ^ 2)) := by
        have h1 : ‖(-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2)‖ = r0 ^ (n * (n + 1)) := by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_neg, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg r0_pos.le, ← pow_mul]
          congr 1
          have ht2 := two_mul_tri n
          have hnat : 2 * tri n = n * (n + 1) := by
            exact_mod_cast (by push_cast; exact ht2 : (2 * tri n : ℤ) = ((n * (n + 1) : ℕ) : ℤ))
          omega
        rw [norm_mul, h1]
        by_cases hn1 : n = 1
        · subst hn1; simp only [↓reduceIte, one_mul, Nat.reduceAdd, pow_two]
          have hsum_1 : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
          rw [hsum_1]
          have htri2 : ‖exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I)‖ ≤ r0⁻¹ + 1 := by
            by_cases hys : 0 ≤ z1.im
            · have h1' : ‖exp (2 * (-1 : ℂ) * z1 * I)‖ ≤ r0⁻¹ := by
                rw [Complex.norm_exp, show (2 * (-1 : ℂ) * z1 * I).re = 2 * z1.im by simp [Complex.mul_re, Complex.mul_im]]
                calc _ ≤ Real.exp (Real.pi * imTau) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2])
                  _ = r0⁻¹ := by rw [r0, ← Real.exp_neg]; congr 1; ring
              have h2' : ‖exp (2 * (1 : ℂ) * z1 * I)‖ ≤ 1 := by
                rw [Complex.norm_exp, show (2 * (1 : ℂ) * z1 * I).re = -2 * z1.im by simp [Complex.mul_re, Complex.mul_im]]
                exact Real.exp_le_one_iff.mpr (by linarith)
              calc ‖exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I)‖
                  ≤ ‖exp (2 * (-1 : ℂ) * z1 * I)‖ + ‖exp (2 * (1 : ℂ) * z1 * I)‖ := norm_add_le _ _
                _ ≤ r0⁻¹ + 1 := add_le_add h1' h2'
            · have h1' : ‖exp (2 * (-1 : ℂ) * z1 * I)‖ ≤ 1 := by
                rw [Complex.norm_exp, show (2 * (-1 : ℂ) * z1 * I).re = 2 * z1.im by simp [Complex.mul_re, Complex.mul_im]]
                exact Real.exp_le_one_iff.mpr (by linarith)
              have h2' : ‖exp (2 * (1 : ℂ) * z1 * I)‖ ≤ r0⁻¹ := by
                rw [Complex.norm_exp, show (2 * (1 : ℂ) * z1 * I).re = -2 * z1.im by simp [Complex.mul_re, Complex.mul_im]]
                calc _ ≤ Real.exp (Real.pi * imTau) := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).1])
                  _ = r0⁻¹ := by rw [r0, ← Real.exp_neg]; congr 1; ring
              calc ‖exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I)‖
                  ≤ ‖exp (2 * (-1 : ℂ) * z1 * I)‖ + ‖exp (2 * (1 : ℂ) * z1 * I)‖ := norm_add_le _ _
                _ ≤ 1 + r0⁻¹ := add_le_add h1' h2'
                _ = r0⁻¹ + 1 := add_comm _ _
          have hsum_sharp : ‖∑ k ∈ ({-1, 0, 1} : Finset ℤ), exp (2 * (k : ℂ) * z1 * I)‖ ≤ 2 + r0⁻¹ := by
            have heq : ∑ k ∈ ({-1, 0, 1} : Finset ℤ), exp (2 * (k : ℂ) * z1 * I) =
                exp 0 + (exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I)) := by
              simp [Finset.sum_insert]; ring
            calc ‖∑ k ∈ ({-1, 0, 1} : Finset ℤ), exp (2 * (k : ℂ) * z1 * I)‖
                = ‖exp 0 + (exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I))‖ := by rw [heq]
              _ ≤ ‖exp 0‖ + ‖exp (2 * (-1 : ℂ) * z1 * I) + exp (2 * (1 : ℂ) * z1 * I)‖ := norm_add_le _ _
              _ ≤ 1 + (r0⁻¹ + 1) := by rw [exp_zero, norm_one]; linarith [htri2]
              _ = 2 + r0⁻¹ := by ring
          calc r0 * r0 * ‖∑ k ∈ ({-1, 0, 1} : Finset ℤ), exp (2 * (k : ℂ) * z1 * I)‖
              ≤ r0 * r0 * (2 + r0⁻¹) := mul_le_mul_of_nonneg_left hsum_sharp (mul_nonneg r0_pos.le r0_pos.le)
            _ = 2 * (r0 * r0) + r0 := by field_simp [r0_pos.ne']
        · simp only [hn1, ↓reduceIte]
          have h2 : ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)‖ ≤
              (2 * n + 1 : ℝ) * r0⁻¹ ^ n := by
            calc ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)‖
                ≤ ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖exp (2 * (k : ℂ) * z1 * I)‖ := norm_sum_le _ _
              _ ≤ ∑ _k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), r0⁻¹ ^ n := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hkr : |(k : ℝ)| ≤ (n : ℝ) := by
                    have := Finset.mem_Icc.mp hk
                    exact abs_le.mpr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
                  rw [Complex.norm_exp, show (2 * (k : ℂ) * z1 * I).re = -2 * (k : ℝ) * z1.im by
                    simp [Complex.mul_re, Complex.mul_im]]
                  have hre : -2 * (k : ℝ) * z1.im ≤ (n : ℝ) * (Real.pi * imTau) := by
                    have hab : |-2 * (k : ℝ) * z1.im| ≤ 2 * (n : ℝ) * (Real.pi * imTau / 2) := by
                      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                      nlinarith [abs_nonneg (k : ℝ), abs_nonneg z1.im]
                    linarith [(abs_le.mp hab).2]
                  calc Real.exp (-2 * (k : ℝ) * z1.im) ≤ Real.exp ((n : ℝ) * (Real.pi * imTau)) := Real.exp_le_exp.mpr hre
                    _ = r0⁻¹ ^ n := by rw [Real.exp_natCast_mul, r0, ← Real.exp_neg]; congr 2; ring
              _ = (2 * n + 1 : ℝ) * r0⁻¹ ^ n := by
                  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
                  have hc : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
                  rw [hc]; push_cast; ring
          calc r0 ^ (n * (n + 1)) * ‖∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)‖
              ≤ r0 ^ (n * (n + 1)) * ((2 * n + 1 : ℝ) * r0⁻¹ ^ n) := mul_le_mul_of_nonneg_left h2 (pow_nonneg r0_pos.le _)
            _ = (2 * n + 1 : ℝ) * (r0 ^ (n ^ 2) * (r0 ^ n * r0⁻¹ ^ n)) := by
                rw [show n * (n + 1) = n ^ 2 + n by ring, pow_add]; ring
            _ = (2 * n + 1 : ℝ) * r0 ^ (n ^ 2) := by
                rw [← mul_pow, mul_inv_cancel₀ r0_pos.ne', one_pow, mul_one]
    let majFn (n : ℕ) : ℝ := if n = 1 then 2 * r0 ^ 2 + r0 else (2 * n + 1 : ℝ) * r0 ^ (n ^ 2)
    have hlin_bd (k : ℕ) : (2 * ((k + 2 : ℕ) : ℝ) + 1) * (0.37 : ℝ) ^ (5 * k) ≤ 5 * (0.2 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ m ih =>
        have hp : (0.37 : ℝ) ^ (5 * (m + 1)) = (0.37 : ℝ) ^ (5 * m) * (0.37 : ℝ) ^ 5 := by
          rw [show 5 * (m + 1) = 5 * m + 5 by ring, pow_add]
        have hstep : (2 * (m + 3 : ℝ) + 1) * (0.37 : ℝ) ^ 5 ≤ (2 * (m + 2 : ℝ) + 1) * 0.2 := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        calc (2 * (((m + 1 + 2 : ℕ) : ℝ)) + 1) * (0.37 : ℝ) ^ (5 * (m + 1))
            = ((2 * (m + 3 : ℝ) + 1) * (0.37 : ℝ) ^ 5) * (0.37 : ℝ) ^ (5 * m) := by push_cast; rw [hp]; ring
          _ ≤ ((2 * (m + 2 : ℝ) + 1) * 0.2) * (0.37 : ℝ) ^ (5 * m) := mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = 0.2 * ((2 * ((m + 2 : ℕ) : ℝ) + 1) * (0.37 : ℝ) ^ (5 * m)) := by push_cast; ring
          _ ≤ 0.2 * (5 * (0.2 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 5 * (0.2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    have hgeom_bd (k : ℕ) : majFn (k + 2) ≤ 5 * (0.37 : ℝ) ^ 4 * (0.2 : ℝ) ^ k := by
      have hne1 : k + 2 ≠ 1 := by omega
      simp only [majFn, hne1, ↓reduceIte]
      have hle : r0 ^ ((k + 2) ^ 2) ≤ (0.37 : ℝ) ^ ((k + 2) ^ 2) :=
        pow_le_pow_left₀ r0_pos.le (by linarith [r0_lt_37]) _
      have hpow : (0.37 : ℝ) ^ ((k + 2) ^ 2) ≤ (0.37 : ℝ) ^ 4 * (0.37 : ℝ) ^ (5 * k) := by
        rw [← pow_add]; refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_; nlinarith [sq_nonneg k]
      calc (2 * ((k + 2 : ℕ) : ℝ) + 1) * r0 ^ ((k + 2) ^ 2)
          ≤ (2 * ((k + 2 : ℕ) : ℝ) + 1) * ((0.37 : ℝ) ^ 4 * (0.37 : ℝ) ^ (5 * k)) :=
            mul_le_mul_of_nonneg_left (hle.trans hpow) (by positivity)
        _ = (0.37 : ℝ) ^ 4 * ((2 * ((k + 2 : ℕ) : ℝ) + 1) * (0.37 : ℝ) ^ (5 * k)) := by ring
        _ ≤ (0.37 : ℝ) ^ 4 * (5 * (0.2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hlin_bd k) (by norm_num)
        _ = 5 * (0.37 : ℝ) ^ 4 * (0.2 : ℝ) ^ k := by ring
    have hmaj_sum2 : Summable (fun k : ℕ => majFn (k + 2)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.2 : ℝ) < 1)).mul_left (5 * (0.37 : ℝ) ^ 4)).of_nonneg_of_le
        (fun k => mul_nonneg (by positivity) (pow_nonneg r0_pos.le _)) hgeom_bd
    have hmaj_sum : Summable (fun n : ℕ => majFn (n + 1)) :=
      (summable_nat_add_iff 1).mp (by simpa [add_assoc] using hmaj_sum2)
    have htail_lt : ∑' n : ℕ, majFn (n + 1) < 1 := by
      rw [hmaj_sum.tsum_eq_zero_add]
      have h0_bd : majFn 1 < 0.65 := by
        change 2 * r0 ^ 2 + r0 < 0.65
        nlinarith [r0_pos, r0_lt_37]
      have htail2 : ∑' k : ℕ, majFn (k + 2) ≤ 5 * (0.37 : ℝ) ^ 4 * (1 - 0.2)⁻¹ :=
        calc _ ≤ ∑' k : ℕ, 5 * (0.37 : ℝ) ^ 4 * (0.2 : ℝ) ^ k :=
              hmaj_sum2.tsum_le_tsum hgeom_bd
                ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.2 : ℝ) < 1)).mul_left _)
          _ = 5 * (0.37 : ℝ) ^ 4 * (1 - 0.2)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num at htail2
      change majFn 1 + ∑' k : ℕ, majFn (k + 2) < 1
      linarith
    have hsin_z1 : sin z1 = 0 := by
      have hpref : -I * q0Quart * (2 * I) ≠ 0 := by
        simp [q0Quart, mul_eq_zero, Complex.exp_ne_zero]
      have hfac : ∑' n : ℕ, (2 * I * (-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) * sin ((2 * n + 1 : ℂ) * z1)) =
          (2 * I) * sin z1 * ∑' n : ℕ, ((-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) *
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)) := by
        rw [← tsum_mul_left]; congr 1; funext n; rw [hsin_geom]; ring
      rw [t1, hsplit_nat, hfac] at hz1_0
      have hmul0 : (-I * q0Quart * (2 * I)) * sin z1 *
          ∑' n : ℕ, ((-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) *
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I)) = 0 := by
        linear_combination hz1_0
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left hpref
      · exfalso
        have hs1 : Summable (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * (-(r0 : ℂ) ^ 2) ^ ((n + 1) * (n + 2) / 2) *
            ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), exp (2 * (k : ℂ) * z1 * I)) :=
          hmaj_sum.of_norm_bounded fun n => hcoeff_bd (n + 1)
        have hs : Summable (fun n : ℕ => ((-1 : ℂ) ^ n * (-(r0 : ℂ) ^ 2) ^ (n * (n + 1) / 2) *
            ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), exp (2 * (k : ℂ) * z1 * I))) :=
          (summable_nat_add_iff 1).mp hs1
        rw [hs.tsum_eq_zero_add] at h2
        have h0_eq : (-1 : ℂ) ^ 0 * (-(r0 : ℂ) ^ 2) ^ (0 * (0 + 1) / 2) *
            ∑ k ∈ Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ), exp (2 * (k : ℂ) * z1 * I) = 1 := by simp
        rw [h0_eq] at h2
        have hnorm1 : ‖∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) * (-(r0 : ℂ) ^ 2) ^ ((n + 1) * (n + 2) / 2) *
            ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), exp (2 * (k : ℂ) * z1 * I))‖ = 1 := by
          have : _ = (-1 : ℂ) := eq_neg_of_add_eq_zero_right h2
          rw [this]; simp
        have hnorm_le : ‖∑' n : ℕ, ((-1 : ℂ) ^ (n + 1) * (-(r0 : ℂ) ^ 2) ^ ((n + 1) * (n + 2) / 2) *
            ∑ k ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ), exp (2 * (k : ℂ) * z1 * I))‖ ≤
            ∑' n : ℕ, majFn (n + 1) :=
          (norm_tsum_le_tsum_norm hs1.norm).trans
            (hs1.norm.tsum_le_tsum (fun n => hcoeff_bd (n + 1)) hmaj_sum)
        linarith
    obtain ⟨m0, hm0⟩ := Complex.sin_eq_zero_iff.mp hsin_z1
    exact ⟨m0, n0, by dsimp [z1] at hm0; linear_combination hm0⟩
  · rintro ⟨m, n, rfl⟩
    have hper1 (k : ℤ) (w : ℂ) : t1 (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * t1 w := by
      induction k using Int.induction_on with
      | zero => simp
      | succ r ih =>
        rw [show w + (((r : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (w + (((r : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring,
          t1_add_pi, ih, zpow_add₀ (by norm_num)]; simp
      | pred r ih =>
        have hstep := t1_add_pi (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
        rw [show w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = w + ((-(r : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring, ih] at hstep
        have hm : (-1 : ℂ) ^ (-(r : ℤ) - 1) = -(-1 : ℂ) ^ (-(r : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; simp
        rw [hm]
        exact (neg_eq_iff_eq_neg.mp hstep.symm).trans (by ring)
    have hper2 (k : ℤ) (w : ℂ) : t1 w = 0 → t1 (w + (k : ℂ) * (Real.pi * tau0)) = 0 := by
      induction k using Int.induction_on with
      | zero => simp
      | succ r ih =>
        intro hw
        rw [show w + (((r : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) =
            (w + (((r : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring,
          t1_add_pi_tau, ih hw, mul_zero]
      | pred r ih =>
        intro hw
        have hstep := t1_add_pi_tau (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
        rw [show w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 =
            w + ((-(r : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring,
          ih hw] at hstep
        have hne : -q0⁻¹ * exp (-2 * (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
        exact (mul_eq_zero.mp hstep.symm).resolve_left hne
    rw [add_comm ((m : ℂ) * Real.pi), show (n : ℂ) * (Real.pi * tau0) + (m : ℂ) * Real.pi =
      (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) by ring]
    apply hper2 n
    rw [show (m : ℂ) * Real.pi = 0 + (m : ℂ) * Real.pi by ring, hper1 m, t1_zero, mul_zero]

end Gromov.EqualMetrics.Theta
end
