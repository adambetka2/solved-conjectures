module

public import SquareGap.Range.ThermalMoments

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
abbrev Site := SpaceRect 4 4 4
abbrev ν := spaceHaar 4 4 4
abbrev K (β : ℝ) := wilsonKernel 4 4 4 β

def act (β : ℝ) (f : Site → ℝ) (x : Site) : ℝ :=
  ∫ y, K β x y * f y ∂ν

def moment (β : ℝ) (f : Site → ℝ) : ℝ := ∫ x, f x * act β f x ∂ν

def center (β : ℝ) (f : Site → ℝ) (x y : Site) : ℝ :=
  K β x y - act β f x * f y - f x * (act β f y - moment β f * f y)

def cost (β : ℝ) (f : Site → ℝ) : ℝ :=
  ∫ x, moment β (center β f x) ∂ν

def Identity : Prop :=
  ∀ (β : ℝ) (f : Site → ℝ), Continuous f → (∫ x, f x ^ 2 ∂ν) = 1 →
    let a := moment β f
    let b := ∫ x, (act β f x) ^ 2 ∂ν
    let c := moment β (act β f)
    cost β f = wilsonPartitionRect 4 4 4 3 β - 3*c + 3*a*b - a^3

def Compression : Prop :=
  ∀ {β : ℝ}, 0 ≤ β → ∀ (f : Site → ℝ), Continuous f → (∫ x, f x ^ 2 ∂ν) = 1 →
    wilsonPartitionRect 4 4 4 3 β - (wilsonTopEig 4 4 4 β)^3 ≤ cost β f

def TrialGap : Prop :=
  ∀ {β a_time : ℝ}, 0 ≤ β → 0 < a_time →
    ∀ (f : Site → ℝ), Continuous f → (∫ x, f x ^ 2 ∂ν) = 1 →
      cost β f ≤ 3 / 1000 * (moment β f)^3 →
      ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 5760 ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m

end Results.YMSquareBound.Range.Cubic
