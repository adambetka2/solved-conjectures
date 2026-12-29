module

public import Fusion.Geometry.Section
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

inductive Axis where
  | normal
  | tangent

def Axis.response : Axis → ℝ → ℝ → ℝ → ℝ
  | .normal => fun m => normalField m 0 0
  | .tangent => fun m => tangentField m 0

structure Bank (n : ℕ) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  noise : Fin n → ℝ
  bias : ℝ
  noise_nonneg : ∀ i, 0 ≤ noise i
  bias_nonneg : 0 ≤ bias

structure Window where
  left : ℝ
  right : ℝ

namespace Window

def possible (w : Window) : Prop := w.left ≤ w.right

def vertices (w : Window) : Set ℝ :=
  {w.left, max w.left (min w.right 0), w.right}

end Window

namespace Bank

variable {n : ℕ} (B : Bank n) (j : Axis)

def trace (m : ℝ) (i : Fin n) : ℝ := j.response m (B.x i) (B.y i)

def reports (m A : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ β : ℝ, |β| ≤ B.bias ∧ ∀ i, |v i - (A + B.trace j m i + β)| ≤ B.noise i

def gap (m k : ℝ) (i : Fin n) : ℝ := B.trace j m i - B.trace j k i

def lefts (D m k : ℝ) : Set ℝ :=
  insert (-2 * (D + B.bias)) (range fun i => -2 * B.noise i - B.gap j m k i)

def rights (D m k : ℝ) : Set ℝ :=
  insert (2 * (D + B.bias)) (range fun i => 2 * B.noise i - B.gap j m k i)

def overlap (D m k : ℝ) : Prop := sSup (B.lefts j D m k) ≤ sInf (B.rights j D m k)

def interval (D m k : ℝ) : Window :=
  ⟨max (-2 * D) (sSup (B.lefts j D m k) - 2 * B.bias),
   min (2 * D) (sInf (B.rights j D m k) + 2 * B.bias)⟩

end Bank

namespace Section

variable {i j : ℕ} (S : Section) (X : Bank i) (Y : Bank j)

def compatible (v : (Fin i → ℝ) × (Fin j → ℝ)) (m A Z : ℝ) : Prop :=
  S.state m A Z ∧ X.reports .normal m A v.1 ∧ Y.reports .tangent m Z v.2

def controls (W : ℝ → ℝ) (π : ((Fin i → ℝ) × (Fin j → ℝ)) → ℝ) : Prop :=
  S.admissible π ∧ ∀ v m A Z, S.compatible X Y v m A Z → |S.demand m A Z - π v| ≤ W |m|

def steering (W : ℝ → ℝ) (v : (Fin i → ℝ) × (Fin j → ℝ)) : ℝ :=
  S.command (sSup (insert (-S.I) {z | ∃ m A Z, S.compatible X Y v m A Z ∧
    z = S.demand m A Z - W |m|}))

def paired (m k z : ℝ) : Prop :=
  ∃ v A Z A' Z', S.compatible X Y v m A Z ∧ S.compatible X Y v k A' Z' ∧
    z ≤ S.demand m A Z - S.demand k A' Z'

def feasible (m k : ℝ) : Prop :=
  X.overlap .normal S.F m k ∧ Y.overlap .tangent S.T m k ∧
  (X.interval .normal S.F m k).possible ∧ (Y.interval .tangent S.T m k).possible

def contrast (m k δ : ℝ) : ℝ :=
  (X.interval .normal S.F m k).right + S.L * (m - k) + S.T * |m - k| +
  ((m + k) * δ - |m - k| * |δ|) / 2

def arrayTest (W : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 S.M, S.extreme t - S.I ≤ W t) ∧
  ∀ m k : ℝ, |m| ≤ S.M → |k| ≤ S.M → S.feasible X Y m k →
    ∀ δ ∈ (Y.interval .tangent S.T m k).vertices, S.contrast X m k δ ≤ W |m| + W |k|

end Section

def ConflictTarget : Prop :=
  ∀ (i j : ℕ) (S : Section) (X : Bank i) (Y : Bank j) (m k z : ℝ),
    |m| ≤ S.M → |k| ≤ S.M →
    (S.paired X Y m k z ↔ S.feasible X Y m k ∧
      ∃ δ ∈ (Y.interval .tangent S.T m k).vertices, z ≤ S.contrast X m k δ)

def ArrayTarget : Prop :=
  ∀ (i j : ℕ) (S : Section) (X : Bank i) (Y : Bank j) (W : ℝ → ℝ),
    ((∃ π, S.controls X Y W π) ↔ S.arrayTest X Y W) ∧
    (S.arrayTest X Y W → S.controls X Y W (S.steering X Y W))

end Fusion.Geometry
