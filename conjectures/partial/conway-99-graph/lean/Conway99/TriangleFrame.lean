module

public import Conway99.TriangleCut
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

abbrev Face (G : _root_.SimpleGraph V) [DecidableRel G.Adj] := ↥(G.cliqueFinset 3)

structure Corners (G : _root_.SimpleGraph V) [DecidableRel G.Adj] where
  x : Face G → V
  y : Face G → V
  z : Face G → V
  sides : ∀ L, G.Adj (x L) (y L) ∧ G.Adj (x L) (z L) ∧ G.Adj (y L) (z L)
  points : ∀ L, L.val = {x L,y L,z L}

def quarter : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;-1,0]

def pencil (U : Matrix V (Fin 2) ℤ) := U * quarter * Uᵀ

def Corners.directions (c : Corners G) (L : Face G) : Matrix V (Fin 2) ℤ :=
  Matrix.of fun i => ![pulse (c.x L) (c.z L) i, pulse (c.y L) (c.z L) i]

def Corners.form (c : Corners G) (L : Face G) := pencil (c.directions L)

def Corners.spin (c : Corners G) (s : Finset (Face G)) : Matrix V V ℤ :=
  ∑ L : Face G, if L ∈ s then -c.form L else c.form L

def center (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℤ := (3 : ℤ) • (1 : Matrix V V ℤ) - Matrix.of (edge G)

def liftThree (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (11 : ℤ) • Matrix.of (edge G) + (44 : ℤ) • (1 : Matrix V V ℤ) -
    (2 : ℤ) • constantMatrix V

def Corners.axis (c : Corners G) (L : Face G) := liftThree G * c.directions L

def compress (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℤ) :=
  center G + liftThree G * W * liftThree G

def Corners.hinge (c : Corners G) (s : Finset (Face G)) (L : Face G) (a b : ℤ) :=
  a • c.spin s + (b-a) • c.form L

def SingularPlane (c : Corners G) : Prop :=
  ∃ (s : Finset (Face G)) (L : Face G) (a b : ℤ) (X : Matrix V (Fin 2) ℤ),
    L ∉ s ∧ Odd a ∧ Even b ∧ |b| < |a| ∧
    Matrix.of (edge G) * X = (3 : ℤ) • X ∧
    liftThree G * c.hinge s L a b * X = 0 ∧
    (c.axis L)ᵀ * X = (-a) • quarter ∧
    (Int.castRingHom (ZMod 2)).mapMatrix (X * Xᵀ) =
      (Int.castRingHom (ZMod 2)).mapMatrix (c.axis L * (c.axis L)ᵀ)

end Conway99.Transport
