module

public import ControlledCurvature.Coefficient
public import ControlledCurvature.Subfree
public import Gromov.CurvedNonlinear.Statement
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Bundle ENNReal
open Filter Topology Set Gromov.Targets Gromov.Curved Gromov.CurvedNonlinear
open Gromov.LocalDecomp.Decomp75

namespace Gromov.Controlled

abbrev Eucl (q : ℕ) := EuclideanSpace ℝ (Fin q)

variable {m q : ℕ} {X Y : Type}

def MatchesDistance [EMetricSpace Y] [ChartedSpace (R q) Y] [ChartedSpace (Eucl q) Y]
    [Bundle.RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, Eucl q) y)]
    (h : Tensors q Y) : Prop :=
  ∀ y : Y,
    let d : Chart q Y := ⟨chartAt (R q) y, chart_mem_atlas _ _⟩
    d.val = (chartAt (Eucl q) y).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => ℝ)).toHomeomorph.toOpenPartialHomeomorph ∧
    ∀ v w : TangentSpace 𝓘(ℝ, Eucl q) y,
      contract (h d (d.val y)) (WithLp.ofLp (v : Eucl q)) (WithLp.ofLp (w : Eucl q)) =
        inner ℝ v w

section Maps

variable [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (R m) X] [ChartedSpace (R q) Y]

def StrictlyShort (g : Tensors m X) (h : Tensors q Y) (F : X → Y) : Prop :=
  Smooth m q F ∧ ∀ c, ∀ x ∈ c.val.target, ∀ v : R m, v ≠ 0 →
    contract (pullback h F c x) v v < contract (g c x) v v

def IsometricImmersion (g : Tensors m X) (h : Tensors q Y) (F : X → Y) : Prop :=
  Smooth m q F ∧ same (pullback h F) g

def CurvatureLE (g : Tensors m X) (h : Tensors q Y) (F : X → Y) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (c : Chart m X) (d : Chart q Y), ∀ x ∈ domain F c d, ∀ v : R m,
    let f := inCharts F c d
    let a := acceleration (g c) (h d) f x v
    contract (h d (f x)) a a ≤ K ^ 2 * contract (g c x) v v ^ 2

end Maps

section Approximation

variable [TopologicalSpace X] [EMetricSpace Y]
    [ChartedSpace (R m) X] [ChartedSpace (R q) Y]

def Approximates (F f₀ : X → Y) (δ : ℝ) : Prop :=
  ∀ x, edist (F x) (f₀ x) ≤ ENNReal.ofReal δ

def Family (g : Tensors m X) (h : Tensors q Y) (f₀ : X → Y) (C : ℝ)
    (extra : (X → Y) → Prop) : Prop :=
  ∃ F : ℝ → X → Y,
    (∀ δ : ℝ, 0 < δ → IsometricImmersion g h (F δ) ∧
      Approximates (F δ) f₀ δ ∧ extra (F δ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), CurvatureLE g h (F δ) ((C+ε)/δ)

def Approximation (g : Tensors m X) (h : Tensors q Y) (f₀ : X → Y) (C : ℝ) : Prop :=
  Family g h f₀ C (fun F => slots m + m ≤ q → Subfree g h F)

end Approximation

def Case3A (m q : ℕ) (C : ℝ) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [SecondCountableTopology X] [EMetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (R m) X] [IsManifold 𝓘(ℝ, R m) ∞ X]
    [ChartedSpace (R q) Y] [IsManifold 𝓘(ℝ, R q) ∞ Y]
    [ChartedSpace (Eucl q) Y] [IsManifold 𝓘(ℝ, Eucl q) ∞ Y]
    [Bundle.RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, Eucl q) y)]
    [IsRiemannianManifold 𝓘(ℝ, Eucl q) Y],
    ∀ (g : Tensors m X) (h : Tensors q Y),
      RiemannianTensor g → RiemannianTensor h → MatchesDistance h →
      ∀ f₀ : X → Y, StrictlyShort g h f₀ → Approximation g h f₀ C

def Conjecture3A (Δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ m q : ℕ, slots m + 1 ≤ q → Case3A m q (baseline m + Δ m q)

def SameBound : Prop :=
  ∀ m q : ℕ, 2 ≤ m*m → m*m ≤ 2*q → slots m + 1 ≤ q →
    ∀ C : ℝ, baseline m ≤ C → CliffordBound m q C → Case3A m q C

def JointStatement : Prop := ∃ Δ, SectionTwoA Δ ∧ Conjecture3A Δ

def LimitingStatement : Prop := ∃ Δ, LimitingTwoA Δ ∧ Conjecture3A Δ

def NumericalStatement : Prop := ∃ Δ, ErrorProfile Δ ∧ Conjecture3A Δ

end Gromov.Controlled
end
