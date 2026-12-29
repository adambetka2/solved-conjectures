module

public import Fusion.Geometry.Detector

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

structure Spot where
  z : ℝ
  y : ℝ
  seen : ℝ

abbrev Flash := Spot × Spot

namespace Detector

variable (J : Detector) (D : Hardware) (V : ℝ) (B : Magnet)

abbrev Encoder := ℝ → J.Channel

def position (y : ℝ) : ℝ := D.P.R * B.register D.C.D D.P.R 1 y

def contact (z y : ℝ) : Prop :=
  |z| ≤ D.C.Q ∧ D.reaches V B 1 z y ∧ B.register D.C.D D.P.R 1 y = z

def possible (s : Spot) : Prop :=
  contact D V B s.z s.y ∧ (∃ z, contact D V B z s.seen) ∧
    |position D B s.seen - D.P.R*s.z| ≤ J.δ

def light (f : Flash) : ℝ := (1-J.ε)*(D.P.R*f.1.z) + J.ε*(D.P.R*f.2.z)

def idealCounts (p : J.Encoder) (f : Flash) : J.Counts :=
  fun i => (if p f.1.seen = i then 1-J.ε else 0) + (if p f.2.seen = i then J.ε else 0)

def certified (p : J.Encoder) (f : Flash) (q : J.Counts) : Prop :=
  J.possible D V B f.1 ∧ J.possible D V B f.2 ∧
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧ J.distance q (J.idealCounts p f) ≤ J.ε

def optimal (D : Hardware) (B : Magnet) : J.Encoder := fun y => J.index (position D B y)

def estimate (q r : J.Counts) : ℝ := (J.score q - J.score r)/2

def truth (f g : Flash) : ℝ := (J.light D f - J.light D g)/2

end Detector

def CalibrationTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V : ℝ), D.legFits S K V →
    D.planeError S K V < D.planeDistance S → ∀ k ∈ Ioc 0 K, ∀ A Z u,
      S.state S.M A Z → |u| ≤ S.I → ∀ J : Detector, J.A = D.P.R * D.C.Q →
        let B := Magnet.mk k S.M A Z u
        (∀ (p : J.Encoder) (t : J.Counts → J.Encoder) (d : J.Counts → J.Counts → ℝ),
          ∃ f g q r, J.certified D V B p f q ∧ J.certified D V B (t q) g r ∧
            J.allowance ≤ |d q r - J.truth D f g|) ∧
        ∀ f g q r, J.certified D V B (J.optimal D B) f q →
          J.certified D V B (J.optimal D B) g r →
            |J.estimate q r - J.truth D f g| ≤ J.allowance

end Fusion.Geometry
