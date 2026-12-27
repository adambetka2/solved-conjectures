module

public import SquareGap.Range.CellCosts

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

namespace Results.YMSquareBound.Range

namespace Grid

def slope (b R : ℚ) : ℚ := b * R * up (R ^ 2 + b ^ 2)

def pairSlope (b R S : ℚ) : ℚ := slope b R * (S * up (S ^ 2))

def charge₁ (b R : ℚ) : ℚ :=
  ((2 * sharp (R ^ 2 + b ^ 2) + sharp (max (R - b) 0 ^ 2)) / 3) * (b * R) ^ 2

def maximum (b R : ℚ) : ℚ := ((2 * sharp (R ^ 2) + sharp (max (R - b) 0 ^ 2)) / 3) * R ^ 2

def charge₂ (b T R S : ℚ) : ℚ :=
  charge₁ b R * (1 - 15/4 * down ((S + T)^2)) + 7/10 * (slope b R ^ 2 * maximum T S)

def Rate (m e t p q : ℚ) : Prop :=
  m ≤ t ∧ m ≤ p ∧ e ≤ q

instance (m e t p q : ℚ) : Decidable (Rate m e t p q) := by unfold Rate; infer_instance

def Factor (x t : ℚ) (s : ℕ) : Prop :=
  0 < s ∧ (1 / frac s ^ 2 - 1) ^ 2 ≤ 9 + max (x - t) 0 ^ 2

instance (x t : ℚ) (s : ℕ) : Decidable (Factor x t s) := by unfold Factor; infer_instance

lemma cast_slope (b R : ℚ) : (slope b R : ℝ) = firstDrop b R := by
  unfold slope firstDrop
  rw [Rat.cast_mul, cast_up]; push_cast; rfl

lemma cast_maximum (b R : ℚ) : (maximum b R : ℝ) = upperCost b R := by
  unfold maximum upperCost sideCurve averageCurve
  push_cast
  rw [cast_sharp, cast_sharp]; push_cast; rfl

lemma cast_charge₁ (b R : ℚ) : (charge₁ b R : ℝ) = firstError b R := by
  unfold charge₁ firstError peakCurve averageCurve
  push_cast
  rw [cast_sharp, cast_sharp]; push_cast; rfl

lemma cast_charge₂ (b T R S : ℚ) : (charge₂ b T R S : ℝ) = nextError b T R S := by
  unfold charge₂ nextError
  push_cast
  simp only [cast_maximum, cast_charge₁, cast_down, cast_slope]
  push_cast
  rfl

lemma Rate.cast {m e t p q : ℚ} (h : Rate m e t p q) : PriceLimit m e t p q := by
  unfold Rate at h
  unfold PriceLimit
  exact_mod_cast h

lemma cast_unit (n : ℕ) : (frac n : ℝ) = unitRate n := Table.cast_frac n

lemma Factor.spec {x : ℚ} {t s : ℕ} (h : Factor x (frac t) s) :
    root (max ((x : ℝ) - unitRate t) 0) ≤ unitRate s := by
  rw [← cast_unit, ← cast_unit]
  exact root_le (by exact_mod_cast Table.frac_pos h.1) (by exact_mod_cast h.2)

variable {n : ℕ} (τ : Table n)

def Class (i : Fin n) : Prop :=
  τ.w i ≤ N ∧ 1 - frac τ.g * (2 - frac (τ.w i)) ≤ frac τ.l₀ + frac τ.l₁ * τ.lo i ^ 2 ∧
  τ.hi i ≤ 13/4 ∧ Factor (τ.lo i) (frac τ.β) (τ.s₂ i) ∧ Factor (τ.lo i) (frac τ.T) (τ.s₃ i) ∧
  Factor (τ.lo i) (frac τ.U) (τ.s₄ i) ∧
  Rate (slope (frac τ.β) (τ.hi i)) (3/4 * charge₁ (frac τ.β) (τ.hi i)) (frac τ.T) (frac (τ.p i)) (frac (τ.q i))

instance (i : Fin n) : Decidable (Class τ i) := by unfold Class; infer_instance

def Cross (i j : Fin n) : Prop :=
  Rate (pairSlope (frac τ.β) (τ.hi i) (τ.hi j))
    (charge₂ (frac τ.β) (frac τ.T) (τ.hi i) (τ.hi j)) (frac τ.U) (frac (τ.pp i j)) (frac (τ.qq i j))

instance (i j : Fin n) : Decidable (Cross τ i j) := by unfold Cross; infer_instance

def Valid : Prop := frac τ.β ≤ 13/20 ∧ frac τ.T ≤ 2/5 ∧ τ.U ≤ N ∧ (∀ i, Class τ i) ∧ (∀ i j, Cross τ i j)

instance : Decidable (Valid τ) := by unfold Valid; infer_instance

variable {τ}

theorem Valid.ratings (v : Valid τ) : Ratings τ := by
  obtain ⟨hb, ht, _, cells, cross⟩ := v
  refine ⟨by rw [← cast_unit]; simpa using (Rat.cast_le (K := ℝ)).mpr hb, by rw [← cast_unit]; simpa using (Rat.cast_le (K := ℝ)).mpr ht, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, hi, f, g, h, r⟩ := cells i
    refine ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr hi, f.spec, g.spec, h.spec, ?_⟩
    have a := r.cast
    rw [Rat.cast_mul,cast_slope,cast_charge₁,cast_unit,cast_unit,cast_unit,cast_unit] at a
    push_cast at a
    exact a
  · intro i j
    have a := (cross i j).cast
    unfold pairSlope at a
    rw [Rat.cast_mul, Rat.cast_mul, cast_slope, cast_up, Rat.cast_pow, cast_charge₂] at a
    simp only [cast_unit] at a
    exact a

end Grid

end Results.YMSquareBound.Range
