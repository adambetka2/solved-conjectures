module

public import MassGap.VolumeGap.TransferOperator

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap.VolumeGap

namespace Results.YMSquareBound.Range

def WilsonRange (B : ℝ) : Prop :=
  ∀ {β a_time : ℝ}, 0 ≤ β → β ≤ B → 0 < a_time →
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m

def Target : Prop := WilsonRange (11 / 5)

def Milestone : Prop := WilsonRange (3 / 2)

end Results.YMSquareBound.Range
