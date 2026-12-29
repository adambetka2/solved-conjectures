module

public import Fusion.Geometry.StripPower
public import Fusion.Geometry.PlateScan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest

namespace Pilot

structure Limits where
  Ω : ℝ
  I : ℝ
  c : ℝ
  u : ℝ
  L : ℝ

structure State where
  ω : ℝ
  φ : ℝ → ℝ

structure Trial (T : Rig) where
  F : Flux T.c
  μ : Landing T.c
  r : ℝ → ℝ

abbrev Tests := ℝ → ℝ

def shape (c L : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧ φ 1 = 0 ∧
  ∀ x ∈ Icc (0:ℝ) 1, |φ x| ≤ c ∧ |deriv φ x| ≤ c*L ∧ |deriv (deriv φ) x| ≤ c*L

def graded (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ g 0 = 0 ∧ g 1 = 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
    (y-x)/2 ≤ g y - g x ∧ g y - g x ≤ 3*(y-x)/2

def blend (β : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := x+φ x/β

def share (T : Rig) (φ : ℝ → ℝ) : ℝ :=
  bentInput T.c T.E.B.k (fun x y => φ (Strip.part (T.c.R*T.c.Q) (x*y)))

def signal (T : Rig) (s : State) : ℝ := Strip.response T*s.ω + share T s.φ

def reading (T : Rig) (β : ℝ) (s : State) (F : Flux T.c) : ℝ :=
  Transport.trace F.plus (fun z => blend β s.φ (Strip.part T.c.Q z))

def excess (T : Rig) (β : ℝ) (p : Trial T) : ℝ :=
  β * max (Strip.right p.μ p.r - Strip.base T β) (Strip.left p.μ p.r - 1 + Strip.base T β)

def exact (T : Rig) (p : Trial T) : Prop :=
  T.exactFace 1 p.F p.μ ∧ ∃ g, graded g ∧ p.r = g ∘ Strip.resistor T

namespace Limits

variable (D : Limits) (T : Rig) (β : ℝ)

def valid : Prop := 0 ≤ D.Ω ∧ 0 ≤ D.I ∧ 0 ≤ D.c ∧ 0 ≤ D.u

def allowed (s : State) : Prop := |s.ω| ≤ D.Ω ∧ shape D.c D.L s.φ

def pilot (η : ℝ) (s : State) (y : Tests) : Prop :=
  ∀ j, |j| ≤ D.I → y j ∈ Icc (0:ℝ) 1 ∧
    ∃ F, T.runs 1 β (s.ω+j) F ∧ |y j - reading T β s F| ≤ η/β

def deploy (s : State) (j : ℝ) (p : Trial T) : Prop :=
  T.runs 1 β (s.ω+j) p.F ∧ T.D.lands T.V T.E.B 1 p.F p.μ ∧ Strip.grade p.r ∧
  ∀ᵐ z ∂(p.μ : Measure (Segment T.c.Q × ℝ)),
    |p.r z.2 - blend β s.φ (Strip.part T.c.Q z.1.val)| ≤ D.u/β

def range : ℝ := Strip.response T*D.Ω + D.c

def informed : ℝ := max 0 (D.range T - Strip.response T*D.I)

def voltage : ℝ := D.c + max 0 (Strip.response T*(D.Ω-D.I))

def cost (η : ℝ) : ℝ := max (D.informed T) (min (D.range T) η)

def known (s : State) : ℝ := -Geometry.trim D.I (signal T s/Strip.response T)

def command (η : ℝ) (y : Tests) : ℝ :=
  if D.range T ≤ η then 0 else
    -Geometry.trim D.I (β*(y 0-Strip.base T β)/Strip.response T)

def protectedAt (h C : ℝ) (s : State) (j : ℝ) (p : Trial T) : Prop :=
  let v := signal T s+Strip.response T*j
  let e := D.u+C/β
  Strip.ledger p.F p.μ p.r T.E.B.k β (s.ω+j) (D.c+D.u) ∧
  1-load p.F.plus ≤ h ∧
  (∀ t ∈ Icc (0:ℝ) 1, Strip.temperature p.μ p.r t ≤ Strip.ambient T.c T.E.B.k t + h) ∧
  |β*(Strip.right p.μ p.r-Strip.base T β)-v| ≤ e ∧
  |β*(Strip.left p.μ p.r-1+Strip.base T β)+v| ≤ e

def upper (C : ℝ) (s : State) (j v : ℝ) : Prop :=
  |j| ≤ D.I ∧ ∀ p, D.deploy T β s j p → excess T β p ≤ D.u+v+C/β

def lower (C : ℝ) (s : State) (j v : ℝ) : Prop :=
  ∃ p, D.deploy T β s j p ∧ exact T p ∧ D.u+v-C/β ≤ excess T β p

def uniform (h C η : ℝ) : Prop :=
  0 < Strip.response T ∧
  (∀ σ, |σ| ≤ D.range T → ∃ s, D.allowed s ∧ signal T s = σ) ∧
  ∀ s, D.allowed s → graded (blend β s.φ) ∧ Strip.grade (blend β s.φ ∘ Strip.resistor T) ∧
    (∃ y, D.pilot T β η s y) ∧
    ∀ j, |j| ≤ D.I →
      (∃ p, D.deploy T β s j p ∧ exact T p) ∧
      (∀ p, D.deploy T β s j p → D.protectedAt T β h C s j p) ∧
      ∀ F, T.runs 1 β (s.ω+j) F →
        |β*(reading T β s F-Strip.base T β)-(signal T s+Strip.response T*j)| ≤ C/β

def policies (C η : ℝ) : Prop :=
  ∀ s, D.allowed s →
    D.upper T β C s 0 (D.range T) ∧
    D.upper T β C s (-Geometry.trim D.I s.ω) (D.voltage T) ∧
    D.upper T β C s (D.known T s) (D.informed T) ∧
    ∀ y, D.pilot T β η s y → D.upper T β C s (D.command T β η y) (D.cost T η)

def conflicts (C η : ℝ) : Prop :=
  (∀ j, |j| ≤ D.I → ∃ s, D.allowed s ∧ D.lower T β C s j (D.range T)) ∧
  (∃ ω, ∀ j, |j| ≤ D.I → ∃ s, D.allowed s ∧ s.ω = ω ∧ D.lower T β C s j (D.voltage T)) ∧
  (∃ s, D.allowed s ∧ ∀ j, |j| ≤ D.I → D.lower T β C s j (D.informed T)) ∧
  ∃ y, ∀ j, |j| ≤ D.I → ∃ s, D.allowed s ∧ D.pilot T β η s y ∧ D.lower T β C s j (D.cost T η)

def cameras {W : ScanRange} {n : ℕ} (B ε : ℝ) (q : ℝ → Catalogue W n) : Prop :=
  ∀ j, |j| ≤ D.I → ∀ Z : Query W n, Z.reference B (q j Z) ∧
    ∀ β, B ≤ β → ∀ ω, |ω| ≤ D.Ω → Z.feasible β (ω+j) ε (q j Z)

end Limits

end Pilot

def PilotControlTarget : Prop :=
  ∀ W : ScanRange, W.valid → ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ D : Pilot.Limits, D.valid → L₀ ≤ D.L →
    ∀ (n : ℕ) (ε h : ℝ), 0 < ε → 0 < h →
    ∃ B C : ℝ, 1 ≤ B ∧ 0 < C ∧ ∃ q : ℝ → Catalogue W n,
      D.cameras B ε q ∧ ∀ T, W.covers T → ∀ β, B ≤ β → ∀ η, 0 ≤ η →
        D.uniform T β h C η ∧ D.policies T β C η ∧ D.conflicts T β C η

end Fusion.Geometry
