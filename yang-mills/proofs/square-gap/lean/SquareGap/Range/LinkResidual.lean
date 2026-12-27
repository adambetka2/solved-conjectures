module

public import SquareGap.Range.ProjectionOverlap
public import SquareGap.RowNumbers

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
open Results.YMSquareBound.Layers

namespace Results.YMSquareBound.Range
namespace Overlap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : Layers H}
  {a d : Fin 4 → Fin 4 → ℝ} {b : Fin 4 → Fin 4 → Fin 4 → ℝ} {i j k l : Fin 4} {x : H}

def residual (L : Layers H) (i : Fin 4) (x : H) : H :=
  L.P (others i) x - ∑ j ∈ univ.erase i, L.P {j} x

lemma residual_mem (L : Layers H) (i : Fin 4) (x : H) :
    residual L i x ∈ L.space (others i) :=
  Submodule.sub_mem _ (L.P_mem _ _) (Submodule.sum_mem _ fun _ hj =>
    L.mono (singleton_subset_iff.mpr hj) (L.P_mem _ _))

lemma residual_inner (L : Layers H) (i : Fin 4) (x : H) {y : H} (hy : ∀ j : Fin 4, L.P {j} y = 0) :
    ⟪residual L i x, y⟫ = ⟪L.P (others i) x, y⟫ := by
  simp only [residual, inner_sub_left, sum_inner, L.inner_P, hy, inner_zero_right, sum_const_zero, sub_zero]

lemma proj_pair {p q : H} (h : L.Pairs a d b) (ij : i ≠ j) (mp : p ∈ L.space {i})
    (mq : q ∈ L.space {j}) (hp : ⟪p, L.one⟫ = 0) (hq : ⟪q, L.one⟫ = 0) :
    ⟪p, q⟫ ≤ d i j * (‖p‖ * ‖q‖) := by
  have t := (le_abs_self _).trans (h.none i j ij p mp q mq)
  rwa [L.P_empty hp, L.P_empty hq, sub_zero, sub_zero, mul_assoc] at t

lemma one_zero (hx : ⟪x, L.one⟫ = 0) (j : Fin 4) : ⟪L.P {j} x, L.one⟫ = 0 := by
  rw [L.inner_P, L.P_of_mem (L.one_mem _), hx]

lemma point_pair (h : L.Pairs a d b) (hx : ⟪x, L.one⟫ = 0) (jk : j ≠ k) :
    ⟪L.P {j} x, L.P {k} x⟫ ≤ d j k * (‖L.P {j} x‖ * ‖L.P {k} x‖) :=
  proj_pair h jk (L.P_mem _ _) (L.P_mem _ _) (one_zero hx _) (one_zero hx _)

lemma inner_one {U : Finset (Fin 4)} (hj : j ∈ U) :
    ⟪L.P U x, L.P {j} x⟫ = ‖L.P {j} x‖ ^ 2 := by
  rw [L.inner_P, L.P_small (singleton_subset_iff.mpr hj), L.inner_P_self]

lemma projection_le (h : L.Pairs a d b) (mx : x ∈ L.space {i}) (hx : ⟪x, L.one⟫ = 0)
    (ij : i ≠ j) : ‖L.P {j} x‖ ≤ d i j * ‖x‖ := by
  have r := proj_pair h ij mx (L.P_mem {j} x) hx (one_zero hx j)
  rw [L.inner_P_self, ← mul_assoc, sq] at r
  rcases (norm_nonneg (L.P {j} x)).eq_or_lt with e | e
  · rw [← e]; exact mul_nonneg (h.d0 i j) (norm_nonneg _)
  · exact le_of_mul_le_mul_right r e

lemma step_pair (h : L.Pairs a d b) (mx : x ∈ L.space {i}) (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l) :
    ‖L.P {k, l} x‖ ^ 2 ≤ ‖L.P {l} x‖ ^ 2 + b i k l ^ 2 * ‖x‖ ^ 2 := by
  rw [L.grow (subset_insert k {l}) x]
  exact add_le_add le_rfl ((h.one i k l ik il kl).step_sq (h.b0 _ _ _) (L.mono (by simp) mx))

lemma top_level (h : L.Pairs a d b) (mx : x ∈ L.space {i}) (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ‖L.P (others i) x‖ ^ 2 ≤ ‖L.P {l} x‖ ^ 2 + (a i j ^ 2 + b i k l ^ 2) * ‖x‖ ^ 2 := by
  have base := step_pair h mx ik il kl
  rw [← pinned_eq ij ik il jk jl kl] at base
  rw [← (insert_pinned ij).1, L.grow (subset_insert _ _)]
  have step := (h.two i j ij).step_sq (h.a0 i j) (L.mono (by simp) mx)
  linarith only [base, step]

lemma expand_residual (L : Layers H) (x : H) (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    residual L i x = L.P (others i) x - (L.P {j} x + L.P {k} x + L.P {l} x) := by
  rw [residual, erase_three ij ik il jk jl kl, sum_insert (by simp [jk, jl]), sum_insert (by simp [kl]),
    sum_singleton, add_assoc]

lemma full_residual (h : L.Pairs a d b) (hx : ⟪x, L.one⟫ = 0) (ij : i ≠ j) (ik : i ≠ k)
    (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ‖residual L i x‖ ^ 2 ≤ ‖L.P (others i) x‖ ^ 2 -
      (‖L.P {j} x‖ ^ 2 + ‖L.P {k} x‖ ^ 2 + ‖L.P {l} x‖ ^ 2) +
      2 * (d j k * (‖L.P {j} x‖ * ‖L.P {k} x‖) + d j l * (‖L.P {j} x‖ * ‖L.P {l} x‖) +
        d k l * (‖L.P {k} x‖ * ‖L.P {l} x‖)) := by
  rw [expand_residual L x ij ik il jk jl kl, norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real,
    inner_add_right, inner_add_right, inner_add_left,
    inner_one (show j ∈ others i by simp [others, ij.symm]),
    inner_one (show k ∈ others i by simp [others, ik.symm]),
    inner_one (show l ∈ others i by simp [others, il.symm])]
  linarith only [point_pair h hx jk, point_pair h hx jl, point_pair h hx kl]

lemma pair_residual (h : L.Pairs a d b) (mx : x ∈ L.space {i}) (hx : ⟪x, L.one⟫ = 0)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ‖L.P (pinned i j) (residual L i x)‖ ^ 2 ≤
      21 / 20 * (b i k l ^ 2 * ‖x‖ ^ 2 - ‖L.P {k} x‖ ^ 2 + 2 * (d k l * (‖L.P {k} x‖ * ‖L.P {l} x‖))) +
      21 * ((b j k l ^ 2 + d j l ^ 2) * ‖L.P {j} x‖ ^ 2) := by
  let v := L.P {k, l} x - (L.P {k} x + L.P {l} x)
  let u := L.P {k, l} (L.P {j} x)
  have e : L.P (pinned i j) (residual L i x) = v - u := by
    have sub : ({k, l} : Finset (Fin 4)) ⊆ others i := by
      rw [← pinned_eq ij ik il jk jl kl]
      exact erase_subset _ _
    rw [pinned_eq ij ik il jk jl kl, expand_residual L x ij ik il jk jl kl,
      map_sub, L.P_tower sub, map_add, map_add,
      L.P_small (show ({k} : Finset (Fin 4)) ⊆ {k, l} by simp),
      L.P_small (show ({l} : Finset (Fin 4)) ⊆ {k, l} by simp)]
    unfold v u
    abel
  have p := chain (h.b0 _ _ _) (h.d0 _ _) (h.none j l jl) (h.one j k l jk jl kl)
    (L.P_mem {j} x) (one_zero hx _)
  have q : ‖v‖ ^ 2 = ‖L.P {k, l} x‖ ^ 2 - (‖L.P {k} x‖ ^ 2 + ‖L.P {l} x‖ ^ 2) +
      2 * ⟪L.P {k} x, L.P {l} x⟫ := by
    unfold v
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_one (show k ∈ ({k, l} : Finset _) by simp),
      inner_one (show l ∈ ({k, l} : Finset _) by simp)]
    ring
  have r : ‖v - u‖ ^ 2 ≤ 21 / 20 * ‖v‖ ^ 2 + 21 * ‖u‖ ^ 2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v u) 2, sq_nonneg (‖v‖ - 20 * ‖u‖)]
  rw [e]
  unfold u at *
  linarith only [p, q, r, step_pair h mx ik il kl, point_pair h hx kl]

theorem charge (h : L.Pairs a d b) (mx : x ∈ L.space {i}) (hx : ⟪x, L.one⟫ = 0)
    {R W U K : ℝ} {Y : Fin 4 → ℝ} (hc : Layers.Cost a d b R W (fun _ => U) i K Y) :
    R * ‖L.P (others i) x‖ ^ 2 + W * ‖residual L i x‖ ^ 2 + U * energy L i (residual L i x) ≤
      K * ‖x‖ ^ 2 - ∑ j ∈ univ.erase i, Y j * ‖L.P {j} x‖ ^ 2 := by
  rw [energy, mul_sum]
  exact hc ‖x‖ _ _ (fun j => ‖L.P {j} x‖) (fun j => ‖L.P (pinned i j) (residual L i x)‖ ^ 2)
    (norm_nonneg x) (fun _ => norm_nonneg _) (fun _ ji => projection_le h mx hx ji.symm)
    (fun _ _ _ => top_level h mx) (fun _ _ _ => full_residual h hx) (fun _ _ _ => pair_residual h mx hx)

end Overlap
end Results.YMSquareBound.Range
