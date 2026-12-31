module

public import Conway99.TriangleFrame
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]

def rationalQuarter : Matrix (Fin 2) (Fin 2) ℚ := !![0,1;-1,0]

def planeForm (U : Matrix ι (Fin 2) ℚ) : Matrix ι ι ℚ := U * rationalQuarter * Uᵀ

def combination (U : T → Matrix ι (Fin 2) ℚ) (t : T → ℚ) : Matrix ι ι ℚ :=
  ∑ L, t L • planeForm (U L)

def IsCrossing (U : T → Matrix ι (Fin 2) ℚ) (L : T) (t : T → ℚ) : Prop :=
  (∀ M, M ≠ L → t M = 1 ∨ t M = -1) ∧ -1 < t L ∧ t L < 1 ∧ (combination U t).det = 0

def crossingKernels (U : T → Matrix ι (Fin 2) ℚ) : Set (ι → ℚ) :=
  {v | ∃ (L : T) (t : T → ℚ), IsCrossing U L t ∧ combination U t *ᵥ v = 0}

def threeSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Submodule ℚ (V → ℚ) :=
  Module.End.eigenspace (G.adjMatrix ℚ).mulVecLin 3

def Corners.restriction (c : Corners G) (Q : Matrix V ι ℚ) (L : Face G) : Matrix ι (Fin 2) ℚ :=
  Qᵀ * (c.directions L).map (Int.castRingHom ℚ)

def CrossingSpan (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (c : Corners G) (Q : Matrix V ι ℚ), LinearIndependent ℚ Q.col →
    Submodule.span ℚ (Set.range Q.col) = threeSpace G →
    Submodule.span ℚ (Q.mulVec '' crossingKernels (c.restriction Q)) = threeSpace G

end Conway99.Transport
