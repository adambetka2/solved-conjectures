module

public import Fusion.Geometry.Magnet
public import Fusion.Geometry.Layout

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

abbrev Scan := ℝ → ℝ → ℝ → ℝ

def mismatch (k m A Z v : ℝ) : ℝ :=
  A + gain m * (wave k (phase m A Z) * cos (2 * k * v) - phase m A Z) / 2

def inverseWave (k v : ℝ) : ℝ :=
  arcsin (max (-(1/2)) (min (1/2) (2 * k * v))) / (2 * k)

def trim (i v : ℝ) : ℝ := max (-i) (min i v)

def multiplier (m : ℝ) : ℝ := (1 + m ^ 2) / (1 - m)

def offsetGain (m : ℝ) : ℝ := (1 + m) / (2 * (1 - m))

namespace Section

variable (S : Section) (J : Access) (k : ℝ)

def span : ℝ := spanPhase S.M J.J J.H

def phaseCap : ℝ := (1 + S.M) * S.F + (1 - S.M) * S.T

def calibrated : Prop :=
  0 < k ∧ 0 < S.M ∧ 2 * k * (S.span J + S.phaseCap) ≤ 1 / 2

def records (p : Scan) (A Z : ℝ) : Prop :=
  ∃ e, |e| ≤ J.C ∧ ∀ x y u : ℝ, |x| ≤ J.J → |y| ≤ J.H → |u| ≤ S.I →
    |p x y u - (Magnet.mk k S.M A Z u).U x y - e| ≤ J.N

def collision (A Z : ℝ) : Prop :=
  let j := mismatch k S.M A Z
  |j 0| ≤ J.total ∧ |j (S.span J)| ≤ J.total ∧ |j (S.span J) - j 0| ≤ 2 * J.N

def scanTest (E : ℝ) : Prop :=
  S.extreme S.M ≤ S.I + E ∧
  ∀ A Z : ℝ, S.state S.M A Z → S.collision J k A Z → |A + S.M * Z| ≤ E

def scanned (E : ℝ) : Prop :=
  ∃ f : Scan → ℝ, S.admissible f ∧ ∀ p A Z, S.state S.M A Z → S.records J k p A Z →
    |S.demand S.M A Z - f p| ≤ E

def threeSignal (p : Scan) : ℝ :=
  (p J.J J.H 0 + p (-J.J) (-J.H) 0 - 2 * p 0 0 0) /
    (gain S.M * (cos (2 * k * S.span J) - 1))

def threeError : ℝ :=
  multiplier S.M * J.total + (offsetGain S.M + 1) * (4 * J.N) /
    (gain S.M * (1 - cos (2 * k * S.span J)))

def threeEstimate (p : Scan) : ℝ :=
  S.M * S.L + multiplier S.M * p 0 0 0 - offsetGain S.M * S.threeSignal J k p +
    inverseWave k (S.threeSignal J k p) / 2

def rotated (A Z : ℝ) : ℝ :=
  let B := Magnet.mk k S.M A Z 0
  (B.U 0 0 + S.M * B.V 0 0) / √(1 + S.M ^ 2)

def turnedError : ℝ :=
  √(1 + S.M ^ 2) * J.total + (S.phaseCap - wave k S.phaseCap) / 2

def stroke (E : ℝ) : ℝ := S.extreme S.M - E

def threeCommand (p : Scan) : ℝ := trim (S.stroke (S.threeError J k)) (S.threeEstimate J k p)

def turnedCommand (v : ℝ) : ℝ :=
  trim (S.stroke (S.turnedError J k)) (S.M * S.L + √(1 + S.M ^ 2) * v)

def cubicNoise : ℝ :=
  let t := (1 - S.M) * S.T
  gain S.M * k ^ 2 * (t ^ 3 / 3 + t * S.span J ^ 2)

end Section

def ScanTarget : Prop :=
  ∀ (S : Section) (J : Access) (k : ℝ), S.calibrated J k →
    (∀ A Z : ℝ, S.state S.M A Z →
      (S.collision J k A Z ↔ ∃ p, S.records J k p A Z ∧ S.records J k p (-A) (-Z))) ∧
    (S.phaseCap ≤ S.span J → ∀ E : ℝ, 0 ≤ E → (S.scanned J k E ↔ S.scanTest J k E)) ∧
    (S.cubicNoise J k ≤ J.N → S.collision J k 0 S.T) ∧
    (S.collision J k 0 S.T → gain S.M * ((1 - S.M) * S.T) * k ^ 2 * S.span J ^ 2 / 16 ≤ J.N)

def RotationTarget : Prop :=
  ∀ (S : Section) (J : Access) (k : ℝ), S.calibrated J k →
    (∀ E u : ℝ, |S.demand S.M S.F S.T - u| ≤ E → S.stroke E ≤ |u|) ∧
    (∀ E : ℝ, E = S.turnedError J k →
      0 ≤ E ∧ E ≤ √(1 + S.M ^ 2) * J.total + k ^ 2 * S.phaseCap ^ 3 / 3 ∧
      (S.stroke E ∈ Icc 0 S.I →
        (∀ v, |S.turnedCommand J k v| ≤ S.stroke E) ∧
        ∀ A Z e : ℝ, S.state S.M A Z → |e| ≤ J.total →
          |S.demand S.M A Z - S.turnedCommand J k (S.rotated k A Z + e)| ≤ E)) ∧
    (0 < S.span J → ∀ E : ℝ, E = S.threeError J k →
      0 ≤ E ∧ E ≤ multiplier S.M * J.total + (offsetGain S.M + 1) * (8 * J.N) /
        (gain S.M * (k * S.span J) ^ 2) ∧
      (S.stroke E ∈ Icc 0 S.I →
        (∀ p, |S.threeCommand J k p| ≤ S.stroke E) ∧
        ∀ p A Z, S.state S.M A Z → S.records J k p A Z →
          |S.demand S.M A Z - S.threeCommand J k p| ≤ E))

end Fusion.Geometry
