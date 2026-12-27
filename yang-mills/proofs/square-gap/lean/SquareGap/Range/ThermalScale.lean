module

public import SquareGap.Range.ThermalCost
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range
namespace Thermal

lemma budget_pos : 0 < budget := by norm_num [budget]

def price (d : ℝ) : ℝ := 1096 / 1000 * d ^ 3 * budget

lemma price_pos {d : ℝ} (hd : 0 < d) : 0 < price d := by
  unfold price
  have := budget_pos
  positivity

lemma price_log {d : ℝ} (hd : 0 < d) :
    d * log (price d) = d * log (1096 / 1000 * budget) + 3 * (d * log d) := by
  have c := budget_pos
  rw [show price d = 1096 / 1000 * budget * d ^ 3 by unfold price; ring,
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  ring

lemma price_endpoint {d : ℝ} (hd : 0 < d) (m n : ℕ) (hn : 0 < n) (eq : (m : ℝ) = n * d)
    (h : price d ^ m ≤ (995 / 1000 * budget) ^ n) :
    d * log (price d) ≤ log (995 / 1000 * budget) := by
  have p := price_pos hd
  have e := log_le_log (show 0 < price d ^ m by positivity) h
  rw [log_pow, log_pow, eq, mul_assoc] at e
  exact le_of_mul_le_mul_left e (by positivity)

lemma price_bound {d : ℝ} (hl : 6 / 5 ≤ d) (hu : d ≤ 4 / 3) :
    exp (d * log (price d)) ≤ 995 / 1000 * budget := by
  have l := price_endpoint (d := 6 / 5) (by norm_num) 6 5 (by norm_num) (by norm_num)
    (by norm_num [price, budget])
  have u := price_endpoint (d := 4 / 3) (by norm_num) 4 3 (by norm_num) (by norm_num)
    (by norm_num [price, budget])
  have bp := budget_pos
  rw [← Real.le_log_iff_exp_le (by positivity)]
  let p := (4 / 3 - d) * (15 / 2)
  let q := (d - 6 / 5) * (15 / 2)
  have p0 : 0 ≤ p := by unfold p; linarith
  have q0 : 0 ≤ q := by unfold q; linarith
  have pq : p + q = 1 := by unfold p q; ring
  have mix := Real.convexOn_mul_log.2 (show 6 / 5 ∈ Set.Ici (0 : ℝ) by norm_num)
    (show 4 / 3 ∈ Set.Ici (0 : ℝ) by norm_num) p0 q0 pq
  simp only [smul_eq_mul] at mix
  rw [show p * (6 / 5) + q * (4 / 3) = d by unfold p q; ring] at mix
  rw [price_log (by linarith)]
  rw [price_log (by norm_num)] at l u
  have a := mul_le_mul_of_nonneg_left l p0
  have b := mul_le_mul_of_nonneg_left u q0
  simp only [p, q] at mix a b
  linarith only [mix, a, b]

variable {Z : Table} (H : Tori Z) {n t u : ℕ} {d : ℝ}

lemma time_growth (hn : 3 ≤ n) (ht : 3 ≤ t) (hu : t ≤ u)
    (hd : 1 ≤ d) (he : (u : ℝ) = d * t) {x : ℝ} (hx : exp (H.thermal n n n t) - 1 ≤ exp x) :
    H.thermal n n n u ≤ exp (d * x) := by
  have e0 : 0 ≤ d - 1 := sub_nonneg.mpr hd
  have mult : ∀ i, H.r n n n i ^ u ≤ H.r n n n i ^ t * exp ((d - 1) * x) := by
    intro i
    rcases (H.ratios n n n hn hn hn i).1.eq_or_lt with hz | hp
    · rw [← hz, zero_pow (show u ≠ 0 by omega), zero_pow (show t ≠ 0 by omega), zero_mul]
    have h1 := (H.term hn ht i).trans hx
    rw [← Real.log_le_iff_le_exp (by positivity), log_pow] at h1
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_exp, he]
    linarith only [mul_le_mul_of_nonneg_left h1 e0]
  have hs : exp (H.thermal n n n u) - 1 ≤ (exp (H.thermal n n n t) - 1) * exp ((d - 1) * x) :=
    hasSum_le mult (H.trace n n n u hn hn hn (ht.trans hu))
      ((H.trace n n n t hn hn hn ht).mul_right _)
  have hh := hs.trans (mul_le_mul_of_nonneg_right hx (exp_pos _).le)
  rw [← exp_add, show x + (d - 1) * x = d * x by ring] at hh
  linarith only [hh, add_one_le_exp (H.thermal n n n u)]

def decay (t₀ t : ℕ) : ℝ := ((1 : ℝ) - t / (t₀ : ℝ)) * (3 / 200)

def BoundAt (t₀ t : ℕ) : Prop :=
  H.thermal (2 * t) (2 * t) (2 * t) t ≤ budget * exp (decay t₀ t)

lemma decay_le {t₀ : ℕ} (ht₀ : 3 ≤ t₀) (h : t₀ ≤ t) : decay t₀ t ≤ 0 := by
  have p : 0 < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  have := (one_le_div p).mpr (show (t₀ : ℝ) ≤ t by exact_mod_cast h)
  unfold decay
  linarith

lemma grow_bound {t₀ : ℕ} (ht₀ : 3 ≤ t₀) (ht : t₀ ≤ t) (hu : t ≤ u)
    (dl : 6 / 5 ≤ d) (du : d ≤ 4 / 3) (he : (u : ℝ) = d * t) (hs : BoundAt H t₀ t) :
    BoundAt H t₀ u := by
  have h3 := ht₀.trans ht
  have hn : 2 * t ≤ 2 * u := by omega
  have he2 : ((2 * u : ℕ) : ℝ) = d * ↑(2 * t) := by push_cast; rw [he]; ring
  have hd : 1 ≤ d := by linarith
  have hp := price_pos (show 0 < d by linarith)
  have b := budget_pos
  have h1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (decay_le ht₀ ht)) b.le
  unfold BoundAt at hs ⊢
  rw [mul_one] at h1
  have e := space_growth H h3 hn hd du he2 (hs.trans h1)
  have f : exp (H.thermal (2 * u) (2 * u) (2 * u) t) - 1 ≤ exp (log (price d) + decay t₀ t) := by
    rw [exp_add, exp_log hp]
    refine e.trans ?_
    unfold price
    rw [mul_assoc _ budget]
    exact mul_le_mul_of_nonneg_left hs (show 0 ≤ 1096 / 1000 * d ^ 3 by
      have : 0 ≤ d := by linarith
      positivity)
  refine (time_growth H (by omega) h3 hu hd he f).trans ?_
  have fact : d * decay t₀ t = decay t₀ u + (d - 1) * (3 / 200) := by
    unfold decay
    rw [he]
    ring
  rw [mul_add, exp_add, fact, exp_add]
  have eg : 995 / 1000 ≤ exp (-((d - 1) * (3 / 200))) := by
    linarith only [du, add_one_le_exp (-((d - 1) * (3 / 200)))]
  have ev := (price_bound dl du).trans (mul_le_mul_of_nonneg_right eg b.le)
  calc
    _ ≤ exp (-((d - 1) * (3 / 200))) * budget *
        (exp (decay t₀ u) * exp ((d - 1) * (3 / 200))) :=
      mul_le_mul_of_nonneg_right ev (by positivity)
    _ = _ := by
      rw [exp_neg]
      field_simp

end Thermal
end Results.YMSquareBound.Range
