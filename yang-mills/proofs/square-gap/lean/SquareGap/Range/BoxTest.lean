module

public import CubeDoubling
public import SquareGap.Range.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range

def shortFold (t : ℕ) [NeZero t] (β : ℝ) : ℝ :=
  2 * log (wilsonPartitionRect (2 * t) (2 * t) (2 * t) t β) -
    log (wilsonPartitionRect (2 * t) (2 * t) (2 * t) (2 * t) β)

def ShortBoxTest : Prop :=
  ∀ {β : ℝ} {t : ℕ} [NeZero t], 0 ≤ β → 3 ≤ t → shortFold t β ≤ 1 / 24 →
    ∃ s : ℕ, t ≤ s ∧ s ≤ 640 * t ∧ rectDefect s β ≤ 1 / 1000

def ShortBoxGap : Prop :=
  ∀ {β a_time : ℝ} {t : ℕ} [NeZero t], 0 ≤ β → 0 < a_time → ∀ (_ht : 3 ≤ t), shortFold t β ≤ 1 / 24 →
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) (_hn : 1920 * t ≤ n),
      have : NeZero n := ⟨by omega⟩
      TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
        (wilsonTopEig n n n β) a_time m

end Results.YMSquareBound.Range
