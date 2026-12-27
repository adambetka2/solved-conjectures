module

public import SquareGap.Range.CharacterField
public import SquareGap.Range.WilsonMean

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

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball

open Sheet (dot density)

def smear (b : ℝ) (K : SU2 → SU2 → ℝ) (x y : SU2) :=
  ∫ u, density b x u * K u y ∂su2Haar

def tripleDensity (r s t : ℝ) := smear r (smear s (density t))

def averageSize (r s t : ℝ) := su2Mean r * su2Mean s * su2Mean t

def PinSize (r : ℝ) := r ∈ Set.Icc (0:ℝ) (13/4)

def TripleUpper : Prop :=
  ∀ {r s t : ℝ}, PinSize r → PinSize s → PinSize t → ∀ x y : SU2,
    let m := averageSize r s t
    tripleDensity r s t x y ≤ (1 + 3*m^2/2) * density (4*m) x y

def TripleLower : Prop :=
  ∀ {r s t : ℝ}, PinSize r → PinSize s → PinSize t →
    ∀ {b : ℝ}, 0 ≤ b → b ≤ 13/20 → ∀ x y : SU2,
    let m := averageSize r s t
    (1 - m^2/4) * smear b (density (4*m)) x y ≤ smear b (tripleDensity r s t) x y

end Results.YMSquareBound.Range.Ball
