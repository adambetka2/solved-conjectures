module

public import SquareGap.Range.SmoothedSeries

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

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
open Sheet (dot density)

variable {r s t b m x : ℝ}

lemma series_remainder {a : ℕ → ℝ} {K : SU2 → SU2 → ℝ} (h : Expansion a K)
    (N : ℕ) {B q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hB : ((N:ℝ)+1)^2 * a N ≤ B)
    (ha : ∀ n : ℕ, N ≤ n → ((n:ℝ)+2)^2 * a (n+1) ≤ q * (((n:ℝ)+1)^2 * a n)) (x y : SU2) :
    |K x y - ∑ i ∈ Finset.range N, angularTerm a (dot x y) i| ≤ B / (1 - q) := by
  have g : HasSum (fun n : ℕ => B * q ^ n) (B / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hq hq1).mul_left B
  have m (n : ℕ) : (((n+N:ℕ):ℝ)+1)^2 * a (n+N) ≤ B * q^n := by
    induction n with
    | zero => simpa using hB
    | succ n ih =>
      rw [show n.succ + N = n+N+1 by omega,Nat.cast_add,Nat.cast_one,add_assoc,
        show (1:ℝ)+1=2 by norm_num,pow_succ' q,mul_left_comm B q]
      exact (ha _ (by omega)).trans (mul_le_mul_of_nonneg_left ih hq)
  rw [← Real.norm_eq_abs]
  apply HasSum.norm_le_of_bounded ((hasSum_nat_add_iff' N).mpr (h.sum x y)) g
  intro i
  rw [Real.norm_eq_abs]
  exact (term_bound h.nn (Sheet.dot_bound _ _) _).trans (m i)

lemma geo_ratio {a : ℕ → ℝ} (h : ∀ i, 0 ≤ a i) (n : ℕ) (hn : 3 ≤ n)
    (ha : a (n+1) ≤ a n * (1/25)) :
    ((n:ℝ)+2)^2 * a (n+1) ≤ 1/16 * (((n:ℝ)+1)^2 * a n) := by
  have g : (n:ℝ)+2 ≤ 5/4 * ((n:ℝ)+1) := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have t := h (n+1)
  calc
    _ ≤ (5/4 * ((n:ℝ)+1))^2 * (a n * (1/25)) := by gcongr
    _ = _ := by ring

lemma triple_remainder (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (x y : SU2) :
    |tripleDensity r s t x y - ∑ i ∈ Finset.range 4, angularTerm (weight3 r s t) (dot x y) i| ≤
      averageSize r s t ^ 4 / 2 := by
  have h := triple_expansion hr hs ht
  apply le_trans (series_remainder h 4 (B := 9/20 * averageSize r s t ^ 4)
      (q := 1/16) (by norm_num) (by norm_num) ?_ ?_ x y)
  · norm_num
    linarith only [pow_nonneg (pin_range hr hs ht).1 4]
  · push_cast
    linarith only [weight3_fourth hr hs ht]
  intro n hn
  apply geo_ratio h.nn n (by omega)
  apply (triple_le hr hs ht n (fun g => pin_fourth g (by omega))).trans
  apply mul_le_mul_of_nonneg_left _ (h.nn n)
  linarith only [(pin_range hr hs ht).2]

lemma smooth_remainder {a : ℕ → ℝ} {K : SU2 → SU2 → ℝ} (h : Expansion a K)
    (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (ha : a 3 ≤ m^3)
    (hr : ∀ n, 3 ≤ n → a (n+1) ≤ a n * m)
    (hb : 0 ≤ b) (hu : b ≤ 13/20) (x y : SU2) :
    |smear b K x y - ∑ i ∈ Finset.range 3,
      angularTerm (fun n => su2WilsonRatio b n * a n) (dot x y) i| ≤ m^2 / 60 := by
  have l := h.smoothed hb
  have k := hm.1
  have c := mean_nn hb
  have u := mean_quarter hb
  have d : su2Mean b ≤ 13/80 := by linarith
  apply le_trans (series_remainder l 3 (B := m^2/64)
      (q := 1/16) (by norm_num) (by norm_num) ?_ ?_ x y)
  · exact le_of_eq (by ring)
  · have g := (char_scale hb le_rfl 3).2.2
    have p := h.nn 3
    have q := ratio_nn hb 3
    push_cast
    calc
      _ ≤ ((3:ℝ)+1)^2 * ((13/80)^3 * m^3) := by gcongr; exact g.trans (by gcongr)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hm.2 (sq_nonneg m),sq_nonneg m]
  intro n hn
  apply geo_ratio l.nn n hn
  have br : step n b ≤ 13/80 :=
    (step_decreasing hb (Nat.zero_le n)).trans ((step_first hb).le.trans d)
  have f : step n b * m ≤ 1/25 := by
    calc
      _ ≤ (13:ℝ)/80 * (27/125) := mul_le_mul br hm.2 k (by norm_num)
      _ ≤ _ := by norm_num
  rw [step_mul n hb]
  refine (mul_le_mul_of_nonneg_left (hr _ hn)
    (mul_nonneg (ratio_nn hb n) (step_nn n hb))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left f (l.nn n)

end Results.YMSquareBound.Range.Ball
