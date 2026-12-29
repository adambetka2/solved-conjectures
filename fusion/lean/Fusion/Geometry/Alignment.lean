module

public import Fusion.Geometry.Bending
public import Fusion.Transport.EdgeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

structure Mount where
  c : Cell
  k : ℝ
  slope : 0 < c.m
  tilt : c.m ≤ 1
  bend : 0 < k
  small : k*(c.R+c.Q) ≤ 1/2

namespace Mount

variable (A : Mount)

def W : ℝ := A.c.w+A.c.b

def n : ℝ := 1+A.c.m

def L : ℝ := A.n*A.W

def P : ℝ := |A.c.d+A.c.c|

def arc (x : ℝ) : ℝ := (sin (A.k*(A.P+(1-A.c.m)*x))/A.k)^2/4

def mark (j x : ℝ) : ℝ := A.arc x-(j+A.n*x)^2/4

def raw := Icc (-A.W) A.W

def settings (J r : ℝ) := Icc (J-r) (J+r)

def clip (a b x : ℝ) := min b (max a x)

def top (j : ℝ) := sSup (A.mark j '' A.raw)

def leftGap (j : ℝ) := A.top j-A.mark j (-A.W)

def rightGap (j : ℝ) := A.top j-A.mark j A.W

def readWidth (r J : ℝ) := max (A.leftGap (J-r)) (A.rightGap (J+r))

def brightest (r J x : ℝ) := A.mark (clip (J-r) (J+r) (-(A.n*x))) x

def upper (r J : ℝ) := sSup (A.brightest r J '' A.raw)

def lower (r J : ℝ) :=
  min (A.arc (-A.W)-(|J-A.L|+r)^2/4) (A.arc A.W-(|J+A.L|+r)^2/4)

def fixedWidth (r J : ℝ) := A.upper r J-A.lower r J

def readCover (r J h : ℝ) :=
  ∀ j ∈ settings J r, ∃ t : ℝ, ∀ x ∈ A.raw, |A.mark j x-t| ≤ h

def fixedCover (r J h : ℝ) :=
  ∃ t : ℝ, ∀ j ∈ settings J r, ∀ x ∈ A.raw, |A.mark j x-t| ≤ h

def secant : ℝ := (A.arc A.W-A.arc (-A.W))/A.L

def balance (r J : ℝ) := A.leftGap (J-r) = A.rightGap (J+r)

def switch (r : ℝ) :=
  if A.L+r ≤ A.secant then A.secant-r else A.L*A.secant/(A.L+r)

def first (r : ℝ) := if r < A.L then A.switch r else min A.L (A.switch r)

def last (r : ℝ) := if r ≤ A.L then A.switch r else min A.L (A.switch r)

def matched :=
  ∀ (D : Hardware) (S : Section) (a z u u' s : ℝ) (c' : Cell),
    D.bendMatch S a z u A.c → D.bendMatch S a z u' c' →
    |s| = 1 → 0 ≤ s*(A.c.d+A.c.c) →
      c'.w+c'.b = A.W ∧ c'.m = A.c.m ∧
      ∀ x : ℝ, sampleLabel c' A.k (c'.d+s*x) = A.mark (s*(A.c.d-A.c.c-2*(u'-u))) x

def prices (r J : ℝ) :=
  max (A.c.m*A.W^2+r*A.L/2) (A.L*(|J-A.secant|+r)) ≤ A.readWidth r J ∧
  A.readWidth r J ≤ A.W^2+A.L*(|J-A.secant|+r) ∧
  max (A.readWidth r J) (max (r*(|J|+A.L)) (r^2/4)) ≤ A.fixedWidth r J ∧
  A.fixedWidth r J ≤ A.readWidth r J+r*(|J|+A.L+r/2)

def optima (r j : ℝ) :=
  ∀ a b : ℝ, a ≤ b → ∀ u : ℝ,
    (IsMinOn (A.readWidth r) (Icc a b) u ∧ u ∈ Icc a b ↔ u = clip a b j) ∧
    (IsMinOn (A.fixedWidth r) (Icc a b) u ∧ u ∈ Icc a b ↔
      u ∈ Icc (clip a b (A.first r)) (clip a b (A.last r)))

end Mount

def AlignmentTarget : Prop :=
  ∀ A : Mount, A.matched ∧ 0 ≤ A.secant ∧ ∀ r : ℝ, 0 ≤ r →
    (∀ J : ℝ, A.prices r J ∧ ∀ h : ℝ,
      (A.readCover r J h ↔ A.readWidth r J ≤ 2*h) ∧
      (A.fixedCover r J h ↔ A.fixedWidth r J ≤ 2*h)) ∧
    ∃ j : ℝ, A.balance r j ∧ (∀ u, A.balance r u → u = j) ∧
      |j-A.secant| ≤ r ∧ A.optima r j

end Fusion.Geometry
