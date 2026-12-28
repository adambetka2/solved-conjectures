module

public import Gromov.Freedom.Multiplicity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Set Targets Rigidity Unification Bendings Curved Lifting

def FlexibleClass (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop :=
  ∃ (k : ℕ) (C : Cover n M) (S : Nash.Machine n q k),
    let U := ClassOf C S
    GoodSet n U ∧ Infinitesimal n U ∧ LocallyOpen n U ∧ Lifts C S ∧
    Paths.Prescribes n U ∧ Paths.Integrates n U ∧
    ∀ X ∈ U, Law n (identityMetric q) X ∧ Abundant n X ∧ Extends n X ∧
      Paths.Germs n U X ∧ Slides n X ∧ Many n U X

def RigidClass (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop :=
  ∃ U : Set (M → R q), RelativeGeneric n U ∧
    ∀ X ∈ U, Rigid n X ∧ Full X ∧ Global n X ∧ KernelRigid n X ∧
      Vanishes n X ∧ Anchored n X ∧ Unique n X

structure GeometricTests (n q : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M] : Prop where
  abundant : Case42 n q ↔ Typically n (Abundant (M := M) (q := q) n)
  extension : Case42 n q ↔ Typically n (Extends (M := M) (q := q) n)
  germs : Case42 n q ↔ ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Paths.Germs n U X
  slides : Case42 n q ↔ Typically n (Slides (M := M) (q := q) n)
  cubes : Case42 n q ↔ Typically n (Many (M := M) (q := q) n univ)
  together : Case42 n q ↔ FlexibleClass n q M
  vanishing : ¬ Case42 n q ↔ Typically n (Vanishes (M := M) (q := q) n)
  kernel : ¬ Case42 n q ↔ Typically n (KernelRigid (M := M) (q := q) n)
  congruence : ¬ Case42 n q ↔ Typically n (Global (M := M) (q := q) n)
  anchored : ¬ Case42 n q ↔ Typically n (Anchored (M := M) (q := q) n)
  unique : ¬ Case42 n q ↔ Typically n (Unique (M := M) (q := q) n)
  rigid : ¬ Case42 n q ↔ RigidClass n q M

def MultiplicityCriterion : Prop :=
  ∀ (n q : ℕ), 0 < n → 0 < q → q ≠ slots n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] [ConnectedSpace M] [Nontrivial M],
      (∃ X : M → R q, Immersion n X) → GeometricTests n q M

end Gromov.Freedom
end
