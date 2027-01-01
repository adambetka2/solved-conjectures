module

public import CoverEntropy.TreeLower

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

namespace Cover

variable (G : Cover d) (hd : 3 ≤ d)
include hd

theorem uniform_test (f : Fin G.base.size → ℝ) (hf : ∀ z, 0 ≤ f z) (hu : ∀ z, f z ≤ 1) :
    ∑ y, 1 / (G.up.size : ℝ) * f (G.proj y) ≤ ∑ z, 1 / (G.base.size : ℝ) * f z := by
  let a := ∑ y, 1 / (G.up.size : ℝ) * f (G.proj y)
  let b := ∑ z, 1 / (G.base.size : ℝ) * f z
  change a ≤ b
  by_contra! h
  obtain ⟨t,_,ht⟩ := G.base.mixes hd (half_pos (sub_pos.mpr h))
  have hh (x) : ∑ y, G.up.kernel.heatKernel t x y * f (G.proj y) ≤ b+(a-b)/2 := by
    rw [G.project_heat t x f]
    have h1 := (test_tv f _ _ (G.base.kernel.heatKernel_row_sum t (G.proj x))
      G.base.uniform_sum hf hu).trans (ht (G.proj x))
    exact sub_le_iff_le_add'.mp h1
  have hs := sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (hh x)
    (show 0 ≤ 1 / (G.up.size : ℝ) by positivity))
  rw [← sum_mul,G.up.uniform_sum,one_mul,← mul_sum,sum_comm] at hs
  simp only [← sum_mul,G.up.kernel.heatKernel_col_sum,one_mul] at hs
  rw [mul_sum] at hs
  change a ≤ b+(a-b)/2 at hs
  linarith

theorem base_mixing {ε : ℝ} (hε : 0 < ε) :
    G.base.kernel.mixingTime ε ≤ G.up.kernel.mixingTime ε := by
  conv => rhs; rw [RevKernel.mixingTime,Fintype.card_fin]
  apply le_csInf (show {u : ℝ | 0 ≤ u ∧ ∀ x, G.up.distance u x ≤ ε}.Nonempty from
    G.up.mixes hd hε)
  rintro t ⟨ht,hh⟩
  apply G.base.mixing_le ht
  intro z
  obtain ⟨x,rfl⟩ := G.onto z
  let p := G.base.kernel.heatKernel t (G.proj x)
  let q := fun _ : Fin G.base.size => 1 / (G.base.size : ℝ)
  let f y := if q y ≤ p y then (1:ℝ) else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> simp
  have hu (y) : f y ≤ 1 := by unfold f; split <;> simp
  have he : G.base.distance t (G.proj x) = (∑ y, p y * f y) - ∑ y, q y * f y := by
    rw [Walk.distance,tvDist_eq_sum_pos_part (G.base.kernel.heatKernel_row_sum _ _)
      G.base.uniform_sum,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    change max (p y - q y) 0 = _
    unfold f
    split
    · rename_i h
      rw [max_eq_left (sub_nonneg.mpr h),mul_one,mul_one]
    · rename_i h
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,mul_zero,sub_zero]
  have h1 := (test_tv (fun y => f (G.proj y)) _ _ (G.up.kernel.heatKernel_row_sum t x)
    G.up.uniform_sum (fun y => hf _) (fun y => hu _)).trans (hh x)
  rw [G.project_heat t x f] at h1
  rw [he]
  exact (sub_le_sub_left (G.uniform_test hd f hf hu) _).trans h1

end Cover

end CoverEntropy
end
