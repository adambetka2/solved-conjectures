import YangMills.StressTensor

set_option autoImplicit false
noncomputable section

namespace YangMills.Wilson

structure VolumeChoice {g : GaugeGroup} (family : WilsonFamily g) where
  indices : ℕ → ℕ
  increasing : StrictMono indices
  hierarchy : Hierarchy family

structure Construction (g : GaugeGroup) where
  family : WilsonFamily g
  refine : (p : ℕ → ℕ) → StrictMono p → VolumeChoice family

end YangMills.Wilson
