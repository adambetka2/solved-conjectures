module

public import Fusion.Geometry.Chart
public import Fusion.Geometry.Power
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

structure Plate where
  D : ℝ
  B : ℝ
  Q : ℝ
  δ : ℝ
  η : ℝ
  distance : 0 < D
  window : 0 < B
  growing : 0 ≤ δ
  shrinking : 0 ≤ η
  margin : η < Q

namespace Plate

variable (C : Plate)

def shift (m N Z : ℝ) : ℝ := (1 - m ^ 2) * N + 2 * m * Z

def x (m N Z s U Y : ℝ) : ℝ := (s * U - m * Y - shift m N Z) / (1 + m ^ 2)

def y (m N Z s U Y : ℝ) : ℝ := m * x m N Z s U Y - m * N + Z + Y

def plane (m N Z s : ℝ) : ℝ := (1 + m ^ 2) * C.D + s * shift m N Z

def edge (m N Z s t : ℝ) : ℝ := C.B - t * (m * (s * C.D) - m * N + Z)

def ray (R : ℝ) (U Y : ℝ → ℝ) : Prop :=
  U 1 = R ∧ |Y 1| ≤ C.Q ∧ ∀ v : ℝ, 1 ≤ v →
    DifferentiableAt ℝ U v ∧ DifferentiableAt ℝ Y v ∧
    |v * deriv U v - U v| ≤ C.δ ∧ |v * deriv Y v + Y v| ≤ C.η

def hits (m N Z s : ℝ) (U Y : ℝ → ℝ) : Prop :=
  ∃ v : ℝ, 1 < v ∧ (∀ r ∈ Ico 1 v, |x m N Z s (U r) (Y r)| < C.D) ∧
    x m N Z s (U v) (Y v) = s * C.D ∧ |y m N Z s (U v) (Y v)| ≤ C.B

def captures (R m N Z : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → ∀ U Y : ℝ → ℝ, C.ray R U Y → C.hits m N Z s U Y

def fast (R v : ℝ) : ℝ := (R + C.δ) * v - C.δ

def outer (t v : ℝ) : ℝ := t * (C.η + (C.Q - C.η) / v)

def corners (R m N Z : ℝ) : Prop :=
  ∀ s t : ℝ, |s| = 1 → |t| = 1 → C.hits m N Z s (C.fast R) (C.outer t)

def product (R K a z : ℝ) : Prop :=
  C.η < z ∧ (C.Q - C.η) * (R + C.δ) ≤ (z - C.η) * (K + a * z + C.δ)

def aperture (R m N Z : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → R + |m| * C.Q < C.plane m N Z s ∧
    ∀ t : ℝ, |t| = 1 → C.product R (C.plane m N Z s) (s * m * t)
      (min C.Q (C.edge m N Z s t))

def room (R m N Z : ℝ) : Prop :=
  ∀ s : ℝ, |s| = 1 → R + |m| * C.Q < C.plane m N Z s ∧
    ∀ t : ℝ, |t| = 1 → ∃ z, z ≤ C.Q ∧ z ≤ C.edge m N Z s t ∧
      C.product R (C.plane m N Z s) (s * m * t) z

def passes (R L : ℝ) (W : ℝ → ℝ) (m N Z : ℝ) : Prop :=
  C.aperture R m N Z ∧ |N + (L + Z) * m| ≤ W |m|

def test (P : Pulse) (S : Section) (τ : ℝ → ℝ) (σ h : ℝ) : Prop :=
  ∀ m : ℝ, |m| ≤ S.M → ∀ Z : ℝ, |Z| = S.T →
    (∀ e : ℝ, |e| = σ → C.passes P.R S.L (P.allowance τ) m (-h * shear m - e) Z) ∧
    (∀ A : ℝ, |A| = S.F → ∃ u, |u| ≤ S.I ∧ C.passes P.R S.L (P.allowance τ) m (A - u) Z)

def protects (P : Pulse) (S : Section) (τ : ℝ → ℝ) (σ h x₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  S.admissible f ∧ ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
    let u := f (Section.reading x₀ h m A e)
    C.captures P.R m (A - u) Z ∧ P.loss S m A Z u ≤ τ |m|

end Plate

def ContactTarget : Prop :=
  (∀ m N Z s U Y, coordinate m N Z 0 (Plate.x m N Z s U Y) (Plate.y m N Z s U Y) = s * U ∧
    stable m N Z 0 (Plate.x m N Z s U Y) (Plate.y m N Z s U Y) = Y) ∧
  ∀ (C : Plate) (R : ℝ), C.δ < R →
    (∀ t : ℝ, |t| = 1 → C.ray R (C.fast R) (C.outer t)) ∧
    (∀ m N Z : ℝ, (C.captures R m N Z ↔ C.corners R m N Z) ∧
      (C.corners R m N Z ↔ C.aperture R m N Z) ∧ (C.aperture R m N Z ↔ C.room R m N Z)) ∧
    ∀ m : ℝ, Convex ℝ {p : ℝ × ℝ | C.captures R m p.1 p.2}

def CollectorTarget : Prop :=
  ∀ (C : Plate) (P : Pulse) (S : Section) (τ : ℝ → ℝ) (σ H h : ℝ),
    C.δ < P.R → P.fits S → (∀ t ∈ Icc 0 S.M, 0 ≤ τ t) →
    0 ≤ σ → h ∈ Icc 0 H → S.wide σ H →
      ((∃ x₀ f, C.protects P S τ σ h x₀ f) ↔ C.test P S τ σ h) ∧
      (C.test P S τ σ h ↔ C.protects P S τ σ h 0 S.command)

end Fusion.Geometry
