module

public import SquareGap.Range.LinkContraction

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Sheet
def chain (b : ℝ) : ℕ → SU2 → SU2 → ℝ
  | 0 => kernel b
  | n + 1 => fun x y => ∫ u, chain b n x u * kernel b y u ∂su2Haar

lemma swap {f : SU2 → SU2 → ℝ} (hf : Continuous (Function.uncurry f)) :
    (∫ x, ∫ y, f x y ∂su2Haar ∂su2Haar) = ∫ y, ∫ x, f x y ∂su2Haar ∂su2Haar :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma chain_lip {b : ℝ} (hb : 0 < b) (n : ℕ) (x : SU2) :
    Lip (chain b n x) (Real.exp b * b / single b * su2Mean b ^ n) := by
  induction n with
  | zero => simpa only [chain, pow_zero, mul_one] using kernel_lip hb.le x
  | succ n ih =>
    have h := lip_continuous ih
    have e (y : SU2) : chain b (n + 1) x y =
        average b (chain b n x) y - ∫ u, chain b n x u ∂su2Haar := by
      rw [chain]
      simp_rw [kernel, mul_sub, mul_one]
      rw [integral_sub]
      · rfl
      · exact integrable_haar (h.mul (density_fixed b y))
      · exact integrable_haar h
    intro u v
    rw [e, e, sub_sub_sub_cancel_right, pow_succ, ← mul_assoc]
    exact average_lip hb ih u v

lemma chain_cont {b : ℝ} (hb : 0 < b) (n : ℕ) (x : SU2) : Continuous (chain b n x) :=
  lip_continuous (chain_lip hb n x)

lemma chain_mean {b : ℝ} (hb : 0 < b) (n : ℕ) (x : SU2) :
    (∫ u, chain b n x u ∂su2Haar) = 0 := by
  cases n with
  | zero => exact kernel_integral b x
  | succ n =>
    simp_rw [chain]
    rw [swap]
    · have h (u : SU2) : (∫ y, kernel b y u ∂su2Haar) = 0 := by
        simpa only [kernel_symm b u] using kernel_integral b u
      simp_rw [integral_const_mul, h, mul_zero, integral_zero]
    · exact ((chain_cont hb n x).comp continuous_snd).mul (kernel_cont b)

lemma chain_bound {b : ℝ} (hb : 0 < b) (n : ℕ) (x y : SU2) :
    |chain b n x y| ≤ Real.exp b * b / single b * su2Mean b ^ n * 2 := by
  have hm := mean_pos hb
  have hp := single_pos b
  have e : chain b n x y = ∫ u, chain b n x y - chain b n x u ∂su2Haar := by
    rw [integral_sub (integrable_const _) (integrable_haar (chain_cont hb n x)), chain_mean hb]
    simp
  rw [e]
  refine abs_integral_le_integral_abs.trans ?_
  have h (u : SU2) := (chain_lip hb n x y u).trans
    (mul_le_mul_of_nonneg_left (chord_le_two y u) (by positivity))
  simpa using integral_mono (μ := su2Haar)
    (f := fun u => |chain b n x y - chain b n x u|)
    (integrable_haar (continuous_const.sub (chain_cont hb n x)).abs)
    (integrable_const _) h

lemma chain_add {b : ℝ} (hb : 0 < b) (n k : ℕ) (x y : SU2) :
    chain b (n + k + 1) x y = ∫ u, chain b n x u * chain b k y u ∂su2Haar := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) + 1 = n + 1 + k + 1 by omega, ih]
    simp_rw [chain, ← integral_mul_const, ← integral_const_mul]
    rw [swap]
    · exact integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae
        (Eventually.of_forall fun v => by dsimp; rw [kernel_symm b v u]; ring))
    · exact (((chain_cont hb n x).comp continuous_snd).mul (kernel_cont b)).mul
        ((chain_cont hb k y).comp continuous_fst)

lemma chain_comm {b : ℝ} (hb : 0 < b) (n : ℕ) (x y : SU2) :
    chain b n x y = chain b n y x := by
  cases n with
  | zero => exact kernel_symm _ _ _
  | succ n =>
    have h := chain_add hb 0 n y x
    rw [Nat.zero_add] at h
    rw [h, chain]
    exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)

lemma convex_decreasing {J : ℕ → ℝ} {M : ℝ} (cap' : ∀ n, J n ≤ M)
    (conv : ∀ n, 2 * J (n + 1) ≤ J (n + 2) + J n) (n : ℕ) : J n ≤ J 0 := by
  have step (i : ℕ) : J (i + 1) ≤ J i := by
    by_contra! h
    let d := J (i + 1) - J i
    have dpos : 0 < d := sub_pos.mpr h
    have inc (k : ℕ) : d ≤ J (i + k + 1) - J (i + k) := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [← Nat.add_assoc]; linarith [conv (i + k)]
    have lin (k : ℕ) : J i + k * d ≤ J (i + k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
        linarith only [inc k, ih]
    obtain ⟨k, hk⟩ := exists_nat_gt ((M - J i) / d)
    linarith only [lin k, cap' (i + k), (div_lt_iff₀ dpos).mp hk]
  exact (antitone_nat_of_succ_le step) (Nat.zero_le n)

lemma quadratic_bound {a : ℕ → ℝ} {r M : ℝ} (hr : 0 < r)
    (bd : ∀ n, a n ≤ M * r ^ n)
    (sq : ∀ n, 0 ≤ a (n + 2) - 2 * r * a (n + 1) + r ^ 2 * a n)
    (n : ℕ) : a n ≤ a 0 * r ^ n := by
  have e := convex_decreasing (J := fun i => a i / r ^ i)
    (fun i => (div_le_iff₀ (by positivity)).mpr (bd i))
    (fun i => by
      rw [pow_add r i 2, pow_succ r i]
      field_simp
      linarith only [sq i]) n
  rw [pow_zero, div_one] at e
  exact (div_le_iff₀ (by positivity)).mp e

lemma square_integral {f g : SU2 → ℝ} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    0 ≤ (∫ u, f u ^ 2 ∂su2Haar) - 2 * r * (∫ u, f u * g u ∂su2Haar) +
      r ^ 2 * (∫ u, g u ^ 2 ∂su2Haar) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub, ← integral_add]
  · refine integral_nonneg fun u => ?_
    change 0 ≤ f u ^ 2 - 2 * r * (f u * g u) + r ^ 2 * g u ^ 2
    nlinarith only [sq_nonneg (f u - r * g u)]
  · exact integrable_haar ((hf.pow 2).sub (continuous_const.mul (hf.mul hg)))
  · exact integrable_haar (continuous_const.mul (hg.pow 2))
  · exact integrable_haar (hf.pow 2)
  · exact integrable_haar (continuous_const.mul (hf.mul hg))

lemma chain_square {b : ℝ} (hb : 0 < b) (x : SU2) (n : ℕ) :
    (∫ u, chain b n x u ^ 2 ∂su2Haar) = chain b (n + n + 1) x x := by
  rw [chain_add hb]
  simp_rw [pow_two]

lemma series_bound {b : ℝ} (hb : 0 < b) (x : SU2) (n : ℕ) :
    (∫ u, chain b n x u ^ 2 ∂su2Haar) ≤
      (single (2 * b) / single b ^ 2 - 1) * (su2Mean b ^ n) ^ 2 := by
  have hm := mean_pos hb
  have h := quadratic_bound (a := fun i => ∫ u, chain b i x u ^ 2 ∂su2Haar)
    (M := Real.exp b * b / single b * su2Mean b * 2)
    (sq_pos_of_pos hm) (fun i => by
      rw [chain_square hb]
      refine (le_abs_self _).trans ((chain_bound hb _ x x).trans (le_of_eq ?_))
      rw [pow_succ, pow_add, ← pow_mul, mul_comm 2 i, pow_mul]
      ring) (fun i => by
        have h := square_integral (chain_cont hb (i + 2) x) (chain_cont hb i x) (su2Mean b ^ 2)
        rw [← chain_add hb, show i + 2 + i + 1 = i + 1 + (i + 1) + 1 by omega, ← chain_square hb] at h
        exact h) n
  rw [chain, second_moment, ← pow_mul, mul_comm 2 n, pow_mul] at h
  exact h

theorem chain_power {b : ℝ} (hb : 0 < b) (x y : SU2) (n : ℕ) :
    |chain b (n + 1) x y| ≤ power b (n + 2) := by
  have hm := mean_pos hb
  have hp := pow_pos hm n
  have a := series_bound hb x n
  have h (r : ℝ) : 0 ≤ (∫ u, chain b n x u ^ 2 ∂su2Haar) -
      2 * r * chain b (n + 1) x y + r ^ 2 * (single (2 * b) / single b ^ 2 - 1) := by
    have e := square_integral (chain_cont hb n x) (kernel_fixed b y) r
    rw [second_moment] at e
    exact e
  unfold power
  rw [Nat.add_sub_cancel]
  change |chain b (n + 1) x y| ≤ (single (2 * b) / single b ^ 2 - 1) * su2Mean b ^ n
  refine abs_le.mpr ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h (-(su2Mean b ^ n)), a]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h (su2Mean b ^ n), a]

end Results.YMSquareBound.Range.Sheet
