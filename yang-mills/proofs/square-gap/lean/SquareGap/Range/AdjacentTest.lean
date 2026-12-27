module

public import SquareGap.Range.ThermalIteration

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range
def adjacentFold (k : ℕ) [NeZero k] (β : ℝ) : ℝ :=
  4 * log (wilsonPartitionRect (4*k) (4*k) (4*k) (3*k) β) -
    3 * log (wilsonPartitionRect (4*k) (4*k) (4*k) (4*k) β)

def AdjacentTest : Prop :=
  ∀ {β : ℝ} {k : ℕ} [NeZero k], 0 ≤ β → adjacentFold k β ≤ 3 / 250 →
    shortFold (3*k) β ≤ 1 / 24

def AdjacentGap : Prop :=
  ∀ {β a_time : ℝ} {k : ℕ} [NeZero k], 0 ≤ β → 0 < a_time → adjacentFold k β ≤ 3 / 250 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 5760 * k ≤ n),
      have : NeZero n := ⟨by have := NeZero.pos k; omega⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time m

end Results.YMSquareBound.Range
