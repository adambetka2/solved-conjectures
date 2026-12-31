module

public import Conway99.AdjacencyRigidity
public import Conway99.MathlibStatement

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def nonexistence : Prop := ¬ Conway99Problem

def carrier (w : V → ℤ) := univ.filter fun i => w i ≠ 0

def energy (w : V → ℤ) : ℤ := ∑ x, w x ^ 2

def totalEnergy (K : V → V → ℤ) : ℤ := ∑ x, energy (K x)

def rows (K : V → V → ℤ) := univ.filter fun i => energy (K i) ≠ 0

def light (K : V → V → ℤ) := univ.filter fun i => energy (K i) = 2

def targets (K : V → V → ℤ) := (light K).biUnion fun i => carrier (K i)

structure Balanced (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : V → ℤ) : Prop where
  inside : carrier w ⊆ S
  zero : ∑ x, w x = 0
  outside : ∀ x ∉ S, ∑ y, edge G x y * w y = 0

structure Residual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : V → V → ℤ) : Prop where
  balance : ∀ i, Balanced G (rows K) (K i)
  square : ∀ i j, K i j ^ 2 = K j i ^ 2
  diag : ∀ i, K i i = 0
  onEdge : ∀ {i j}, G.Adj i j → K i j = 0

def EnergyGap (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ K : V → V → ℤ, Residual G K → 136 < totalEnergy K ∨ K = 0

def change (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℤ) (i j : V) :=
  ∑ k, (edge G i k * P k j - P i k * edge G k j)

structure CycleOrientation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℤ) : Prop where
  binary : ∀ i j, P i j = 0 ∨ P i j = 1
  orientation : ∀ i j, P i j + P j i = edge G i j
  cycle : ∀ {i j k}, G.Adj i j → G.Adj j k → G.Adj k i → P i j = P j k

structure Selection (G : _root_.SimpleGraph V) (P : V → V → ℤ) : Prop where
  binary : ∀ i j, P i j = 0 ∨ P i j = 1
  symmetric : ∀ i j, P i j = P j i
  support : ∀ {i j}, ¬ G.Adj i j → P i j = 0
  triangle : ∀ {i j k}, G.Adj i j → G.Adj j k → G.Adj k i → P i j = P j k

def UnsignedBound (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ P : V → V → ℤ, Selection G P → P ≠ 0 → P ≠ edge G → 144 ≤ totalEnergy (change G P)

def SignedBound (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ P : V → V → ℤ, CycleOrientation G P → 144 ≤ totalEnergy (change G P)

end Conway99.Transport
