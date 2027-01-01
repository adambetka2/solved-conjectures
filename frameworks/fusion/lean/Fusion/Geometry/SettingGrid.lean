module

public import Fusion.Geometry.CalibrationSpots

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real

def mesh (n : ℕ) : Detector := ⟨n,1,0,0,zero_lt_one,⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩

theorem mesh_step (n : ℕ) (r : ℝ) : r*(mesh n).radius = r/((n+1:ℕ):ℝ) := by
  simp [Detector.radius,mesh,div_eq_mul_inv]

theorem mesh_endpoint (n : ℕ) (i : Fin (n+1)) :
    (mesh n).weight i-(mesh n).radius ∈ Icc (-1) 1 := by
  let J := mesh n
  have hh : J.span+J.radius = 1 := by
    have := J.partition
    change ((J.n:ℝ)+1)*J.radius = 1-0 at this
    unfold Detector.span
    linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (J.weight_bound i)
  change J.weight i-J.radius ∈ Icc (-1) 1
  constructor <;> linarith only [hh,hl,hu,J.radius_nonneg]

theorem general_settings (center : ℝ) {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) :
    ∃ a : Fin (n+1) → ℝ, (∀ i, a i ∈ Icc (center-r) (center+r)) ∧
      ∀ i j, i < j → 2*(r/n) ≤ a j-a i := by
  obtain _|n := n
  · omega
  let J := mesh n
  let a := fun i : Fin (n+1+1) => center+r*J.level i
  refine ⟨a,?_,?_⟩
  · intro i
    have hh := J.level_range i
    change -(1-0) ≤ J.level i ∧ J.level i ≤ 1-0 at hh
    unfold a
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hh.1 hr,
      mul_le_mul_of_nonneg_left hh.2 hr]
  intro i j h
  have he : r*J.radius = r/((n+1:ℕ):ℝ) := mesh_step n r
  have hh := J.level_gap (i := i) (j := j) h
  unfold a
  linarith only [mul_le_mul_of_nonneg_left hh hr,he]

end Fusion.Geometry.Optic
