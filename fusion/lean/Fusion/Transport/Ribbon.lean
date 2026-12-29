module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

def angle (a x : ℝ) : ℝ := arsinh (x / a)

def pair (a d x : ℝ) : ℝ := (angle a (d + x) + angle a (d - x)) / 2

def signal (p : ℕ) (a b d : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, pair a d (b * t ^ p)

def imbalance (p : ℕ) (a R b d : ℝ) : ℝ := signal p a b d / angle a R

def spread (f : ℝ → ℝ) (w d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (f (d + w * t) + f (d - w * t)) / 2

def thick (p : ℕ) (a R b w d : ℝ) : ℝ := spread (imbalance p a R b) w d

def transverse (a R b d : ℝ) : ℝ :=
  |d| / (b + |d|) * angle a (b + |d|) / angle a R

def grazing (a R b d : ℝ) : ℝ :=
  angle a |d| * min 1 (√((a + |d|) / b)) / angle a R

def RibbonTarget : Prop :=
  ∀ (a R b d : ℝ), 0 < a → 0 < R → 0 < b →
    transverse a R b d / 2 ≤ |imbalance 1 a R b d| ∧
    |imbalance 1 a R b d| ≤ 2 * transverse a R b d ∧
    grazing a R b d / 4 ≤ |imbalance 2 a R b d| ∧
    |imbalance 2 a R b d| ≤ 3 * grazing a R b d ∧
    |imbalance 1 a R b d| ≤ |imbalance 2 a R b d| ∧
    (∀ p : ℕ, |d| + b ≤ R → |imbalance p a R b d| ≤ 1) ∧
    (∀ (p : ℕ) (e : ℝ), |d| ≤ |e| → |imbalance p a R b d| ≤ |imbalance p a R b e|)

def ThicknessTarget : Prop :=
  ∀ (a R b w d : ℝ), 0 < a → 0 < R → 0 < b → 0 < w →
    let ρ := max w |d|
    (∀ p : ℕ, w * thick p a R b w d = d * thick p a R b d w ∧
      |d| / ρ * imbalance p a R b ρ / 2 ≤ |thick p a R b w d| ∧
      |thick p a R b w d| ≤ |d| / ρ * imbalance p a R b (2 * ρ) ∧
      (|d| + w + b ≤ R → |thick p a R b w d| ≤ 1)) ∧
    |thick 1 a R b w d| ≤ |thick 2 a R b w d| ∧
    |d| / ρ * transverse a R b ρ / 4 ≤ |thick 1 a R b w d| ∧
    |thick 1 a R b w d| ≤ 4 * (|d| / ρ * transverse a R b ρ) ∧
    |d| / ρ * grazing a R b ρ / 8 ≤ |thick 2 a R b w d| ∧
    |thick 2 a R b w d| ≤ 9 * (|d| / ρ * grazing a R b ρ)

variable {p : ℕ} {a b d e R x y : ℝ}

theorem angle_pos (ha : 0 < a) (hx : 0 < x) : 0 < angle a x :=
  arsinh_pos_iff.mpr (div_pos hx ha)

theorem angle_mono (ha : 0 < a) : Monotone (angle a) :=
  fun _ _ h => arsinh_le_arsinh.mpr (div_le_div_of_nonneg_right h ha.le)

theorem angle_neg (a x : ℝ) : angle a (-x) = -angle a x := by
  simp only [angle, neg_div, arsinh_neg]

theorem pair_zero (a x : ℝ) : pair a 0 x = 0 := by
  simp [pair, angle_neg]

theorem pair_neg (a d x : ℝ) : pair a (-d) x = -pair a d x := by
  rw [pair, pair, show -d + x = -(d - x) by ring, show -d - x = -(d + x) by ring,
    angle_neg, angle_neg]
  ring

theorem pair_mono (ha : 0 < a) (h : d ≤ e) : pair a d x ≤ pair a e x :=
  div_le_div_of_nonneg_right (add_le_add (angle_mono ha (add_le_add_left h _))
    (angle_mono ha (sub_le_sub_right h _))) (by norm_num)

theorem pair_nonneg (ha : 0 < a) (hd : 0 ≤ d) : 0 ≤ pair a d x :=
  (pair_zero a x).symm.le.trans (pair_mono ha hd)

theorem ribbon_continuous (p : ℕ) (a b d : ℝ) :
    Continuous fun t : ℝ => pair a d (b * t ^ p) := by
  exact (((continuous_const.add (continuous_const.mul (continuous_id.pow p))).div_const a).arsinh.add
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow p))).div_const a).arsinh).div_const 2

theorem signal_mono (p : ℕ) (b : ℝ) (ha : 0 < a) : Monotone (signal p a b) := by
  intro d e h
  exact intervalIntegral.integral_mono_on zero_le_one
    ((ribbon_continuous p a b d).intervalIntegrable _ _)
    ((ribbon_continuous p a b e).intervalIntegrable _ _) fun _ _ => pair_mono ha h

theorem imbalance_zero (p : ℕ) (a R b : ℝ) : imbalance p a R b 0 = 0 := by
  simp [imbalance, signal, pair_zero]

theorem imbalance_neg (p : ℕ) (a R b d : ℝ) :
    imbalance p a R b (-d) = -imbalance p a R b d := by
  simp only [imbalance, signal, pair_neg, intervalIntegral.integral_neg, neg_div]

theorem imbalance_mono (p : ℕ) (b : ℝ) (ha : 0 < a) (hR : 0 < R) :
    Monotone (imbalance p a R b) :=
  fun _ _ h => div_le_div_of_nonneg_right (signal_mono p b ha h) (angle_pos ha hR).le

theorem imbalance_nonneg (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) :
    0 ≤ imbalance p a R b d :=
  (imbalance_zero p a R b).symm.le.trans (imbalance_mono p b ha hR hd)

theorem abs_imbalance_eq (p : ℕ) (b d : ℝ) (ha : 0 < a) (hR : 0 < R) :
    |imbalance p a R b d| = imbalance p a R b |d| := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (imbalance_nonneg ha hR hd)]
  · rw [abs_of_nonpos hd, ← abs_neg, ← imbalance_neg, abs_of_nonneg
      (imbalance_nonneg ha hR (neg_nonneg.mpr hd))]

theorem abs_imbalance_mono (ha : 0 < a) (hR : 0 < R) (h : |d| ≤ |e|) :
    |imbalance p a R b d| ≤ |imbalance p a R b e| := by
  rw [abs_imbalance_eq p b d ha hR, abs_imbalance_eq p b e ha hR]
  exact imbalance_mono p b ha hR h

theorem imbalance_continuous (p : ℕ) (a R b : ℝ) : Continuous (imbalance p a R b) := by
  have h : Continuous (Function.uncurry (fun d t : ℝ => pair a d (b * t ^ p))) :=
    (((continuous_fst.add (continuous_const.mul (continuous_snd.pow p))).div_const a).arsinh.add
      ((continuous_fst.sub (continuous_const.mul (continuous_snd.pow p))).div_const a).arsinh).div_const 2
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) h 0 1).div_const (angle a R)

end Fusion.Transport
