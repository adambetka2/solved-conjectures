module

public import Gromov.Curved.Dual
public import Gromov.LocalDecomp.Decomp75

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Curved

namespace Gromov.Controlled

variable {m q k : ℕ}

def second (F : R m → R q) (x u v : R m) : R q :=
  fderiv ℝ (fderiv ℝ F) x u v

def acceleration (g : R m → Mat m) (h : R q → Mat q) (F : R m → R q)
    (x u : R m) : R q :=
  second F x u u + gamma h (F x, fderiv ℝ F x u) - fderiv ℝ F x (gamma g (x,u))

def ambientSecond (h : R q → Mat q) (F : R k → R q) (x u v : R k) : R q :=
  second F x u v + (2 : ℝ)⁻¹ •
    (gamma h (F x, fderiv ℝ F x (u + v)) -
     gamma h (F x, fderiv ℝ F x u) - gamma h (F x, fderiv ℝ F x v))

def FreeAt (h : R q → Mat q) (F : R k → R q) (x : R k) : Prop :=
  ∀ (u : R k) (B : Mat k), (∀ i j, B i j = B j i) →
    fderiv ℝ F x u + ∑ i, ∑ j, B i j •
      ambientSecond h F x (basisVector i) (basisVector j) = 0 →
    u = 0 ∧ B = 0

def ExponentialSlice (g : R m → Mat m) (x : R m) (p : R (m-1) → R m)
    (V : Set (R (m-1))) : Prop :=
  IsOpen V ∧ 0 ∈ V ∧ StarConvex ℝ 0 V ∧ p 0 = x ∧ ContDiffOn ℝ ∞ p V ∧
  IsEmbedding (V.domRestrict p) ∧ (∀ t ∈ V, Function.Injective (fderiv ℝ p t)) ∧
  ∀ t ∈ V, second p t t t + gamma g (p t, fderiv ℝ p t t) = 0

abbrev Words (m a : ℕ) := (j : Fin (a+1)) × (Fin j.val → Fin m)

def jetEntry {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ} (F : R m → E) (x : R m) (w : Words m a) : E :=
  iteratedFDeriv ℝ w.1.val F x (fun i => basisVector (w.2 i))

inductive PolynomialAlong (h : R q → Mat q) (F : R m → R q) (a : ℕ) :
    (R m → ℝ) → Prop
  | coeff (c : ℝ) : PolynomialAlong h F a (fun _ => c)
  | metric (i j : Fin q) (w : Words q a) :
      PolynomialAlong h F a (fun x => jetEntry h (F x) w i j)
  | coord (i : Fin q) (w : Words m a) :
      PolynomialAlong h F a (fun x => jetEntry F x w i)
  | add {A B} : PolynomialAlong h F a A → PolynomialAlong h F a B →
      PolynomialAlong h F a (A+B)
  | mul {A B} : PolynomialAlong h F a A → PolynomialAlong h F a B →
      PolynomialAlong h F a (A*B)

def FinitePoles (h : R q → Mat q) (F : R m → R q) (U S : Set (R m)) : Prop :=
  ∃ (a b : ℕ) (D : R m → ℝ)
    (P : Fin q → Fin m → Fin m → Words m b → R m → ℝ),
    PolynomialAlong h F a D ∧ (∀ r i j w, PolynomialAlong h F a (P r i j w)) ∧
    (∀ y ∈ U \ S, D y ≠ 0) ∧
    (∀ y ∈ U ∩ S, ∃ l : ℕ, iteratedFDeriv ℝ l D y ≠ 0) ∧
    ∀ A : R m → Mat m, ∀ y ∈ U \ S, ContDiffAt ℝ ∞ A y →
      (∀ᶠ z in 𝓝 y, ∀ i j, A z i j = A z j i) →
      let V : R m → R q := fun z r =>
        (∑ i, ∑ j, ∑ w, P r i j w z * jetEntry A z w i j) / D z
      change h F V y = A y

def SubfreeAt (g : R m → Mat m) (h : R q → Mat q) (F : R m → R q) :
    ℕ → R m → Prop
  | 0, x => FreeAt h F x
  | k+1, x =>
    ∃ (p : R (m-1) → R m) (V : Set (R (m-1))) (U : Set (R m)),
      ExponentialSlice g x p V ∧ IsOpen U ∧ x ∈ U ∧
      (∀ t ∈ V, FreeAt h (F ∘ p) t) ∧
      (∀ y ∈ U \ p '' V, SubfreeAt g h F k y) ∧ FinitePoles h F U (p '' V)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (R m) X] [ChartedSpace (R q) Y]

def Subfree (g : Tensors m X) (h : Tensors q Y) (F : X → Y) : Prop :=
  ∀ x : X, ∃ (c : Chart m X) (d : Chart q Y), x ∈ c.val.source ∧ F x ∈ d.val.source ∧
    SubfreeAt (g c) (h d) (inCharts F c d) m (c.val x)

end Gromov.Controlled
end
