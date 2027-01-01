module

public import ExpanderCutoff.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology ExpanderCutoff

abbrev PeresConjecture : Prop := ExpanderCutoff.Peres

variable {V W : Type} [Fintype V] [DecidableEq W]

def fibre (π : V → W) (x : V) : Finset V :=
  univ.filter (fun y => π y = π x)

def liftLaw (π : V → W) (p : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ fibre π x, p y) / (fibre π x).card

def deficit (π : V → W) (B : V → V → ℝ) : ℝ :=
  (∑ x, kl (B x) (liftLaw π (B x))) / Fintype.card V

def residual (π : V → W) (B : V → V → ℝ) : ℝ :=
  Real.sqrt (∑ x, ∑ y, (B x y - liftLaw π (B x) y) ^ 2)

def CollisionBound : Prop :=
  ∀ {A D : Type} [Fintype A] [Nonempty A] [DecidableEq D]
    (π : A → D) (B : A → A → ℝ), (∀ x y, 0 ≤ B x y) → (∀ x, ∑ y, B x y = 1) →
    deficit π B ≤ 2 * Real.log (1 + residual π B)

structure Walk (d : ℕ) where
  size : ℕ
  graph : SimpleGraph (Fin size)
  dec : DecidableRel graph.Adj
  connected : graph.Connected
  regular : letI := dec; ∀ x, graph.degree x = d
  kernel : RevKernel (Fin size)
  transition : letI := dec; ∀ x y, kernel.P x y = if graph.Adj x y then 1 / (d : ℝ) else 0

variable {d : ℕ}

def Walk.tailLaw (G : Walk d) : ℕ → Fin G.size → Fin G.size → Fin G.size → ℝ
  | 0, _, x, y => if x = y then 1 else 0
  | k + 1, a, x, y =>
    letI := G.dec
    ∑ z, if G.graph.Adj x z ∧ z ≠ a then G.tailLaw k x z y / ((d : ℝ) - 1) else 0

def Walk.endpoint (G : Walk d) : ℕ → Fin G.size → Fin G.size → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z, G.kernel.P x z * G.tailLaw k x z y

structure Cover (d : ℕ) where
  up : Walk d
  base : Walk d
  proj : Fin up.size → Fin base.size
  onto : Function.Surjective proj
  localBij : ∀ x, Set.BijOn proj (up.graph.neighborSet x) (base.graph.neighborSet (proj x))
  transitive : ∀ x y, ∃ σ : up.graph ≃g up.graph, σ x = y

def Propagation : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (G : Cover d) (r s : ℕ),
    deficit G.proj (G.up.endpoint (r + s)) ≤ deficit G.proj (G.up.endpoint r) +
      Real.log ((d : ℝ) / ((d : ℝ) - 1))

def radialMoment (d : ℕ) (a : ℝ) : ℝ := ((d : ℝ) - 1) / d * a + (1 / d) / a

def HeatTransfer : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (G : Cover d) (r : ℕ) (t a : ℝ), 0 < t → 0 < a → a ≤ 1 →
    deficit G.proj (G.up.kernel.heatKernel t) ≤
      deficit G.proj (G.up.endpoint r) + Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
        Real.log G.up.size / a ^ r * Real.exp (t * (radialMoment d a - 1))

def WorstStartBound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (G : Cover d) (t s γ ε δ : ℝ),
    0 < t → 0 ≤ s → 0 < γ → 0 < ε → ε < 1 → 0 ≤ δ →
    (∀ g : Fin G.up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet G.up.kernel.P (fun _ => 1) g g) →
    (∀ z, tvDist (G.base.kernel.heatKernel t z) (fun _ => 1 / (G.base.size : ℝ)) ≤ δ) →
    let B := deficit G.proj (G.up.kernel.heatKernel t) + 1 + 4 * δ * Real.log G.up.size
    ∀ x, tvDist (G.up.kernel.heatKernel (t+s) x) (fun _ => 1 / (G.up.size : ℝ)) ≤
      ε + 1 / 2 * Real.exp (-γ * s + (B + (2 * B + 2) / ε) / 2)

def AtScale (G : ℕ → Walk d) (T : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < T n) ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    Tendsto (fun n => (G n).kernel.mixingTime ε / T n) atTop (𝓝 1)

def speed (d : ℕ) : ℝ := ((d : ℝ) - 2) / d

def location (G : Cover d) (s : ℝ) : ℝ :=
  max (Real.log G.up.size / (Real.log ((d : ℝ) - 1) * speed d)) s

def lengthAt (G : Cover d) (s : ℝ) : ℕ := ⌈speed d * location G s⌉₊

def CoverCriterion : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ (G : ℕ → Cover d) (s : ℕ → ℝ),
    Tendsto (fun n => (G n).up.size) atTop atTop →
    (∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ f : Fin (G n).up.size → ℝ, ∑ x, f x = 0 →
      γ * ∑ x, f x ^ 2 ≤ dirichlet (G n).up.kernel.P (fun _ => 1) f f) →
    (AtScale (fun n => (G n).base) s ∨
      (s = 0 ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun n => (G n).base.kernel.mixingTime ε / Real.log (G n).up.size)
          atTop (𝓝 0))) →
    (AtScale (fun n => (G n).up) (fun n => location (G n) (s n)) ↔
      Tendsto (fun n => deficit (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n))) /
        Real.log (G n).up.size) atTop (𝓝 0))

end CoverEntropy
end
