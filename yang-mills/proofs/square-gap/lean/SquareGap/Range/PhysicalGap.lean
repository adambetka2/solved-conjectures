module

public import SquareGap.Range.FieldIntervals
public import SquareGap.Range.RangeCriterion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Results.YMSquareBound.Range

theorem Direction.range_bound : Direction.RangeTarget := by
  unfold Direction.RangeTarget
  have p : WilsonRange (unitRate Grid.fields.β) :=
    Grid.fields_valid.range Grid.fields_rows (by decide) (by decide +kernel) (by decide +kernel)
      (m := 300) (t₀ := 160427 / 1000000) (t₁ := 3216 / 1000000)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e : Grid.fields.β = 631000 := rfl
  rw [e] at p
  convert @p using 1
  norm_num [unitRate, N]

theorem wilson_physical_gap : WilsonRange (5 / 8) := by
  intro β a hb hB
  exact Direction.range_bound hb (hB.trans (by norm_num))

end Results.YMSquareBound.Range
