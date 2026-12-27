module

public import SquareGap.Range.CycleTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Results.YMSurfaceGap
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)

namespace Results.YMSquareBound.Range.Count
abbrev Letter := Bool × Bool

def sig (s : Bool) : ℤ := if s then -1 else 1

def digit (i s : Letter) : ℤ :=
  (if i.1 then sig s.1 else 1) * (if i.2 then sig s.2 else 1)

def pairCost (a b : Bool) : ℤ := 100 + 23 * (sig a * sig b)

def block (a b : Letter) : ℤ :=
  (pairCost a.1 b.1 * pairCost a.1 b.2) * (pairCost a.2 b.1 * pairCost a.2 b.2)

def mass (a b c d : Letter) : ℤ :=
  block a b * block a c * block a d * block b c * block b d * block c d

def four (i : Letter) (f : Letter → ℤ) : ℤ :=
  digit i (false, false) * f (false, false) + digit i (false, true) * f (false, true) +
  digit i (true, false) * f (true, false) + digit i (true, true) * f (true, true)

def total (i j k l : Letter) : ℤ :=
  four i fun a => four j fun b => four k fun c => four l (mass a b c)

def size (i : Letter) : ℕ := (if i.1 then 1 else 0) + (if i.2 then 1 else 0)

def sep (i : Letter) : Bool := !(i.1 && i.2)

def denom : ℤ := 256 * 100 ^ 24

def bounds (n : ℕ) (u : Bool) (x : ℤ) : Bool :=
  if n == 0 then 2170 * denom ≤ 1000 * x && 1000 * x ≤ 2171 * denom
  else if n == 2 then
    (if u then 1421 else 1333) * denom ≤ 1000 * x && 1000 * x ≤ 1422 * denom
  else if n == 4 then 1078 * denom ≤ 1000 * x && 1000 * x ≤ 1109 * denom
  else 1000 * x ≤ 894 * denom

def test (i j k l : Letter) : Bool :=
  bounds (size i + size j + size k + size l) (sep i && sep j && sep k && sep l)
    (total i j k l)

set_option maxHeartbeats 3000000 in
theorem test_all : ∀ a b c d e f g h : Bool, test (a,b) (c,d) (e,f) (g,h) = true := by
  decide +kernel

end Results.YMSquareBound.Range.Count
