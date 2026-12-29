module

public import Fusion.Geometry.ElectricRig
public import Fusion.Geometry.PhaseInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory

namespace Strip

def part (q x : ℝ) : ℝ := (1+x/q)/2

def grade (r : ℝ → ℝ) : Prop :=
  Continuous r ∧ Monotone r ∧ ∀ y, r y ∈ Icc 0 1

def projected (T : Rig) (y : ℝ) : ℝ :=
  (Survey.mk T.E.B T.E.B 0).adjusted T.D T.K T.V 1 y

def index (T : Rig) : ℝ → ℝ := T.E.B.register T.D.C.D T.D.P.R 1

def resistor (T : Rig) (y : ℝ) : ℝ :=
  part T.c.Q (trim T.c.Q (index T (projected T y)))

def calibrated (T : Rig) (β ρ : ℝ) (F : Flux T.c) (μ : Landing T.c) (r : ℝ → ℝ) : Prop :=
  T.D.lands T.V T.E.B 1 F μ ∧ grade r ∧
  ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)), |r z.2 - part T.c.Q z.1.val| ≤ ρ/β

def physical (T : Rig) : Prop :=
  grade (resistor T) ∧ ∃ a b, |a| ≤ T.D.C.B ∧ |b| ≤ T.D.C.B ∧ a < b ∧
    T.D.reaches T.V T.E.B 1 (-T.c.Q) a ∧ T.D.reaches T.V T.E.B 1 T.c.Q b ∧
    index T a = -T.c.Q ∧ index T b = T.c.Q ∧ resistor T a = 0 ∧ resistor T b = 1 ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      T.D.lowerSlope T.S T.K T.V * (y-x)/(2*T.c.Q) ≤ resistor T y - resistor T x ∧
      resistor T y - resistor T x ≤ T.D.upperSlope T.S T.K T.V * (y-x)/(2*T.c.Q)

end Strip

open Strip

def StripReceiverTarget : Prop :=
  ∀ T : Rig, T.ready → physical T ∧ ∀ (F : Flux T.c) (β ρ : ℝ), 0 < β → 0 ≤ ρ →
    (∃ μ, T.exactFace 1 F μ) ∧
    (∀ μ, T.exactFace 1 F μ → calibrated T β ρ F μ (resistor T)) ∧
    ∀ μ r ε, T.D.lands T.V T.E.B 1 F μ → grade r → 0 ≤ ε →
      (∀ y ∈ T.D.slab T.K T.V T.E.B 1, |r y - resistor T y| ≤ ε) →
      ε + T.D.labelError T.V/(2*T.c.Q) ≤ ρ/β → calibrated T β ρ F μ r

end Fusion.Geometry
