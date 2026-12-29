module

public import Fusion.Geometry.Bending

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

def unbend (k X Y : ℝ) : ℝ := (arcsin (k * (X + Y)) / k - (X + Y)) / 2

namespace Magnet

variable (B : Magnet)

def translation : ℝ :=
  (1 - B.m ^ 2) * B.A + 2 * B.m * B.Z - (1 + B.m) * B.u

def backX (X Y : ℝ) : ℝ :=
  (X - B.m * Y - B.translation + (1 - B.m) * unbend B.k X Y) / (1 + B.m ^ 2)

def backY (X Y : ℝ) : ℝ :=
  B.m * B.backX X Y - B.m * B.A + B.Z - B.u + Y + unbend B.k X Y

def center (D s : ℝ) : ℝ := B.m * (s * D) - B.m * B.A + B.Z - B.u

def register (D R s y : ℝ) : ℝ := s * B.X (s * D) y * B.Y (s * D) y / R

end Magnet

def Section.dipoleCap (S : Section) : ℝ := S.F + 2 * S.M * S.T + (1 + S.M) * S.I

namespace Hardware

variable (D : Hardware) (S : Section) (K V : ℝ)

def legRange : ℝ := (D.P.R + D.C.δ) * V + D.C.Q

def legError : ℝ := K ^ 2 * D.legRange V ^ 3

def stripHeight : ℝ := D.C.Q + D.legError K V

def planeDistance : ℝ := (1 + S.M ^ 2) * D.C.D

def legFits : Prop :=
  0 < K ∧ 1 < V ∧ K * D.legRange V ≤ 1 / 2 ∧
  D.P.R + S.M * D.C.Q + S.dipoleCap + (1 - S.M) * D.legError K V < D.planeDistance S ∧
  D.planeDistance S + S.dipoleCap + S.M * D.C.Q + (1 - S.M) * D.legError K V ≤
    (D.P.R - D.C.δ) * V + D.C.δ ∧
  S.M * D.C.D + S.M * S.F + S.T + S.I + D.stripHeight K V ≤ D.C.B

def labelError : ℝ :=
  (V - 1) * (D.C.δ * D.C.Q + (D.P.R + D.C.δ) * D.C.η) / D.P.R

def phaseLength : ℝ := D.planeDistance S + S.dipoleCap + (1 + S.M) * D.stripHeight K V

def planeError : ℝ :=
  S.dipoleCap + 2 * S.M * D.stripHeight K V + (1 + S.M) * K ^ 2 * D.phaseLength S K V ^ 3 / 3

def lowerSlope : ℝ := (D.planeDistance S - D.planeError S K V) / D.P.R

def upperSlope : ℝ := (D.planeDistance S + D.planeError S K V) / D.P.R

def slab (B : Magnet) (s : ℝ) : Set ℝ :=
  Icc (B.center D.C.D s - D.stripHeight K V) (B.center D.C.D s + D.stripHeight K V)

def impact (B : Magnet) (s : ℝ) (U Y : ℝ → ℝ) (v : ℝ) : Prop :=
  v ∈ Ioc 1 V ∧ (∀ r ∈ Ico 1 v, |B.backX (s * U r) (Y r)| < D.C.D) ∧
    B.backX (s * U v) (Y v) = s * D.C.D

def reaches (B : Magnet) (s z y : ℝ) : Prop :=
  ∃ (U Y : ℝ → ℝ) (v : ℝ), D.C.ray D.P.R U Y ∧ Y 1 = z ∧ D.impact V B s U Y v ∧
    y = B.backY (s * U v) (Y v)

def receives (B : Magnet) (s : ℝ) : Prop :=
  (∀ U Y, D.C.ray D.P.R U Y →
    (∀ v ∈ Icc 1 V, let X := s * U v
                    let x := B.backX X (Y v)
                    let y := B.backY X (Y v)
                    B.X x y = X ∧ B.Y x y = Y v ∧ 0 < B.h x y) ∧
    ∃ v, D.impact V B s U Y v) ∧
  (∀ z y, D.reaches V B s z y →
    y ∈ D.slab K V B s ∧ |y| ≤ D.C.B ∧ |B.register D.C.D D.P.R s y - z| ≤ D.labelError V) ∧
  ∀ z, |z| ≤ D.C.Q →
    let U := fun v => D.P.R * v
    let Y := fun v => z / v
    D.C.ray D.P.R U Y ∧ ∃ v, D.impact V B s U Y v ∧
      B.register D.C.D D.P.R s (B.backY (s * U v) (Y v)) = z

def registered (B : Magnet) (s : ℝ) : Prop :=
  let ψ := B.register D.C.D D.P.R s
  0 < D.lowerSlope S K V ∧
  (∀ y ∈ D.slab K V B s, HasDerivAt ψ (s * (1 + S.M ^ 2) * B.U (s * D.C.D) y / D.P.R) y ∧
    deriv ψ y ∈ Icc (D.lowerSlope S K V) (D.upperSlope S K V)) ∧
  ∀ y ∈ D.slab K V B s, ∀ z ∈ D.slab K V B s, y ≤ z →
    D.lowerSlope S K V * (z - y) ≤ ψ z - ψ y ∧ ψ z - ψ y ≤ D.upperSlope S K V * (z - y)

end Hardware

def ArrivalTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    ∀ k ∈ Ioc 0 K, ∀ A Z u s : ℝ, S.state S.M A Z → |u| ≤ S.I → |s| = 1 →
      let B := Magnet.mk k S.M A Z u
      D.receives K V B s ∧
      (D.planeError S K V < D.planeDistance S → D.registered S K V B s)

end Fusion.Geometry
