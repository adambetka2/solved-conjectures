module

public import SquareGap.PairCorrelation

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace
open Results.YMSquareBound.Layers

namespace Results.YMSquareBound.Range
namespace Overlap

lemma two_channels {W C L d r v s j t x : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hL : 0 < L)
    (hd : 0 < d) (hr : 0 < r) (er : r = d - C * L) (ev : v = d + W)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (h : (d * s - W * j) ^ 2 ≤ L * s * x)
    (hj : j ^ 2 ≤ s * t) :
    d * r * C * (s + 2 * j + t) ≤ r * x + v ^ 2 * C * t := by
  subst v r
  have bigger : 0 ≤ C * ((d + W) ^ 2 - d * (d - C * L)) := by
    refine mul_nonneg hC ?_
    nlinarith only [mul_nonneg hd.le hW, sq_nonneg W, mul_nonneg hd.le (mul_nonneg hC hL.le)]
  rcases hs.eq_or_lt with h0 | hp
  · subst s
    have j0 : j = 0 := by nlinarith only [hj]
    rw [j0]
    linarith only [mul_nonneg bigger ht, mul_nonneg hr.le hx]
  apply le_of_mul_le_mul_left _ (mul_pos hL hp)
  have m := mul_le_mul_of_nonneg_left h hr.le
  have p := mul_le_mul_of_nonneg_left hj (mul_nonneg hL.le bigger)
  have a := mul_nonneg hd.le (sq_nonneg ((d - C * L) * s - (W + C * L) * j))
  linarith only [a, m, p]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : Layers H)

def energy (i : Fin 4) (x : H) : ℝ := ∑ j ∈ univ.erase i, ‖L.P (pinned i j) x‖ ^ 2

def vector (i : Fin 4) (x : H) : H := ∑ j ∈ univ.erase i, L.P (pinned i j) x

lemma energy_nonneg (i : Fin 4) (x : H) : 0 ≤ energy L i x := sum_nonneg fun _ _ => sq_nonneg _

lemma vector_self (i : Fin 4) (x : H) : ⟪vector L i x, x⟫ = energy L i x := by
  rw [real_inner_comm, vector, inner_sum]
  simp only [L.inner_P_self, energy]

lemma vector_inner (i : Fin 4) (x y : H) :
    ⟪vector L i x, y⟫ = ∑ j ∈ univ.erase i, ⟪L.P (pinned i j) x, L.P (pinned i j) y⟫ := by
  rw [vector, sum_inner]
  exact sum_congr rfl fun j _ => by rw [L.inner_P, L.inner_P, L.P_small (Subset.rfl)]

lemma energy_add (i : Fin 4) (x y : H) :
    energy L i (x + y) = energy L i x + 2 * ⟪vector L i x, y⟫ + energy L i y := by
  simp only [energy, map_add, norm_add_sq_real, vector_inner, sum_add_distrib, ← mul_sum]

lemma vector_cs (i : Fin 4) (x y : H) :
    ⟪vector L i x, y⟫ ^ 2 ≤ energy L i x * energy L i y := by
  rw [vector_inner, energy, energy]
  refine le_trans (b := (∑ j ∈ univ.erase i, ‖L.P (pinned i j) x‖ * ‖L.P (pinned i j) y‖) ^ 2) ?_ ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => abs_real_inner_le_norm _ _)) 2
  · exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma vector_bound {B : ℝ} (hb : 0 ≤ B)
    (pair : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → L.Bound {k} i j B)
    {y : H} (hy : ∀ i : Fin 4, L.P {i} y = 0) (i : Fin 4) :
    ‖vector L i y‖ ^ 2 ≤ (1 + 2 * B) * energy L i y := by
  let z := fun j => L.P (pinned i j) y
  have two : ∀ j k, i ≠ j → i ≠ k → j ≠ k →
      2 * ⟪z j, z k⟫ ≤ B * (‖z j‖ ^ 2 + ‖z k‖ ^ 2) := by
    intro j k ij ik jk
    obtain ⟨l, il, jl, kl⟩ := (show ∀ i j k : Fin 4, ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l by decide) i j k
    have e := (pair k j l jk.symm kl jl).pair hb y
    unfold z
    rw [pinned_eq ij ik il jk jl kl, pinned_eq ik ij il jk.symm kl jl]
    rw [hy l, norm_zero] at e
    linarith only [e]
  obtain ⟨j, k, l, ij, ik, il, jk, jl, kl⟩ :=
    (show ∀ i : Fin 4, ∃ j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l by decide) i
  have total : vector L i y = z j + (z k + z l) := by
    rw [vector, erase_three ij ik il jk jl kl, sum_insert (by simp [jk, jl]), sum_insert (by simp [kl]), sum_singleton]
  have sq : energy L i y = ‖z j‖ ^ 2 + (‖z k‖ ^ 2 + ‖z l‖ ^ 2) := by
    rw [energy, erase_three ij ik il jk jl kl, sum_insert (by simp [jk, jl]), sum_insert (by simp [kl]), sum_singleton]
  rw [total, sq, norm_add_sq_real, norm_add_sq_real, inner_add_right]
  linarith only [two j k ij ik jk, two j l ij il jl, two k l ik il kl]

lemma observe {B : ℝ} (hb : 0 ≤ B)
    (pair : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → L.Bound {k} i j B)
    {y : H} (hy : ∀ i : Fin 4, L.P {i} y = 0) (i : Fin 4) :
    ‖vector L i (L.P (others i) y)‖ ^ 2 ≤
      (1 + 2 * B) * energy L i (L.P (others i) y) := by
  have tower : ∀ j, L.P (pinned i j) (L.P (others i) y) = L.P (pinned i j) y :=
    fun j => L.P_tower (erase_subset _ _) y
  simp only [vector, energy, tower]
  exact vector_bound L hb pair hy i

lemma weighted_square {W C b d r v : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hb : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (er : r = d - C * b) (ev : v = d + W)
    (i : Fin 4) (z u : H) (h : ‖vector L i z‖ ^ 2 ≤ b * energy L i z) :
    d * r * (W * ‖z + u‖ ^ 2 + C * energy L i (z + u)) ≤
      v * (d * r * ‖z‖ ^ 2 + r * W * ‖u‖ ^ 2 + v * C * energy L i u) := by
  let x := d • z - W • u
  have p : (d * energy L i z - W * ⟪vector L i z, u⟫) ^ 2 ≤ b * energy L i z * ‖x‖ ^ 2 := by
    have cs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (vector L i z) x) 2
    rw [sq_abs, mul_pow] at cs
    have e : ⟪vector L i z, x⟫ = d * energy L i z - W * ⟪vector L i z, u⟫ := by
      unfold x
      rw [inner_sub_right, inner_smul_right, inner_smul_right, vector_self]
    rw [← e]
    exact cs.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  have a := two_channels hW hC hb hd hr er ev (energy_nonneg L i z) (energy_nonneg L i u)
    (sq_nonneg _) p (vector_cs L i z u)
  have ex : ‖x‖ ^ 2 = d ^ 2 * ‖z‖ ^ 2 - 2 * (d * W * ⟪z, u⟫) + W ^ 2 * ‖u‖ ^ 2 := by
    unfold x
    rw [norm_sub_sq_real, real_inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  rw [ex] at a
  rw [norm_add_sq_real, energy_add]
  subst v
  linarith only [a]

variable {A B : ℝ}

def cost (A : ℝ) (i j : Fin 4) (x : H) : ℝ :=
  A * ‖x‖ ^ 2 + (1 - A) * ‖L.P (pinned i j) x‖ ^ 2

lemma interaction (ha : 0 ≤ A) {i j : Fin 4} (ij : i ≠ j) (pair : L.Bound (pinned i j) i j A)
    {x y : H} (hx : x ∈ L.space (others i)) (hy : y ∈ L.space (others j)) :
    2 * ⟪x, y⟫ ≤ cost L A i j x + cost L A j i y := by
  obtain ⟨e, f, _⟩ := insert_pinned ij
  rw [← e] at hx
  rw [← f] at hy
  let C := pinned i j
  have b : ⟪x, y⟫ ≤ ‖L.P C x‖ * ‖L.P C y‖ + A * ‖x - L.P C x‖ * ‖y - L.P C y‖ := by
    rw [L.inner_split C]
    refine add_le_add (real_inner_le_norm _ _) ?_
    exact ((le_abs_self _).trans (pair y hy x hx)).trans_eq (by unfold C; ring)
  have g := mix_le ha b
  rw [← L.sq_split C x, ← L.sq_split C y] at g
  unfold cost
  rw [show pinned j i = pinned i j from erase_right_comm]
  unfold C at g
  linarith only [g]

lemma gram (ha : 0 ≤ A) (two : ∀ i j, i ≠ j → L.Bound (pinned i j) i j A) {z : Fin 4 → H}
    (mem : ∀ i, z i ∈ L.space (others i)) :
    ‖∑ i, z i‖ ^ 2 ≤ ∑ i, ((1 + 3 * A) * ‖z i‖ ^ 2 + (1 - A) * energy L i (z i)) := by
  let c := fun i j => cost L A i j (z i)
  have h : 2 * (∑ i, ∑ j ∈ univ.erase i, ⟪z i, z j⟫) ≤
      ∑ i, ∑ j ∈ univ.erase i, (c i j + c j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have ij := (ne_of_mem_erase hj).symm
    exact interaction L ha ij (two i j ij) (mem i) (mem j)
  simp only [sum_add_distrib, ← sum_swap c] at h
  have e : ∀ i, ∑ j ∈ univ.erase i, c i j = 3 * A * ‖z i‖ ^ 2 + (1 - A) * energy L i (z i) := by
    intro i
    simp only [c, cost, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, energy]
    norm_num
    ring
  rw [norm_sum_sq]
  simp only [e] at h
  have e' : ∀ i, (1 + 3 * A) * ‖z i‖ ^ 2 + (1 - A) * energy L i (z i) =
      ‖z i‖ ^ 2 + (3 * A * ‖z i‖ ^ 2 + (1 - A) * energy L i (z i)) := fun i => by ring
  simp only [e', sum_add_distrib] at *
  linarith only [h]

lemma gram_weighted (ha : 0 ≤ A) (ha1 : A ≤ 1) (two : ∀ i j, i ≠ j → L.Bound (pinned i j) i j A)
    {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) {z : Fin 4 → H} (mem : ∀ i, z i ∈ L.space (others i)) :
    ‖∑ i, w i • z i‖ ^ 2 ≤ ∑ i, w i * ((1 + 3 * A) * ‖z i‖ ^ 2 + (1 - A) * energy L i (z i)) := by
  refine (gram L ha two (z := fun i => w i • z i) fun i => (L.space _).smul_mem _ (mem i)).trans ?_
  refine sum_le_sum fun i _ => ?_
  have h : w i ^ 2 ≤ w i := by nlinarith only [mul_le_mul_of_nonneg_left (hw i).2 (hw i).1]
  have c := sub_nonneg.mpr ha1
  have a := energy_nonneg L i (z i)
  have e : energy L i (w i • z i) = w i ^ 2 * energy L i (z i) := by
    simp only [energy, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_sum]
  rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h (by positivity))

lemma projection_cross (x y : H) (i : Fin 4) :
    ⟪L.P (others i) y + x, y⟫ = ‖L.P (others i) y‖ ^ 2 + ⟪x, y⟫ := by
  rw [inner_add_left, real_inner_comm y _, L.inner_P_self]

theorem overlap (ha : 0 ≤ A) (ha1 : A ≤ 1) (hb : 0 ≤ B)
    (two : ∀ i j, i ≠ j → L.Bound (pinned i j) i j A)
    (one : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → L.Bound {k} i j B)
    {w : Fin 4 → ℝ} (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    {d r v : ℝ} (hd : 0 < d) (hr : 0 < r) (er : r = d - (1 - A) * (1 + 2 * B))
    (ev : v = d + (1 + 3 * A))
    {u : Fin 4 → H} (mem : ∀ i, u i ∈ L.space (others i))
    {y : H} (hy : ∀ i : Fin 4, L.P {i} y = 0) :
    d * r * (∑ i, w i * (‖L.P (others i) y‖ ^ 2 + 2 * ⟪u i, y⟫)) ≤
      d * r * v * ‖y‖ ^ 2 + ∑ i, w i * (r * (1 + 3 * A) * ‖u i‖ ^ 2 + v * (1 - A) * energy L i (u i)) := by
  let z := fun i => L.P (others i) y
  let p := ∑ i, w i • (z i + u i)
  have hv : 0 < v := by rw [ev]; positivity
  have h1 := gram_weighted L ha ha1 two hw (z := fun i => z i + u i)
    fun i => Submodule.add_mem _ (L.P_mem _ y) (mem i)
  have h2 : d * r * ‖p‖ ^ 2 ≤ v * (d * r * (∑ i, w i * ‖z i‖ ^ 2) +
      ∑ i, w i * (r * (1 + 3 * A) * ‖u i‖ ^ 2 + v * (1 - A) * energy L i (u i))) := by
    refine (mul_le_mul_of_nonneg_left h1 (mul_pos hd hr).le).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have key := weighted_square L (by positivity) (sub_nonneg.mpr ha1) (by positivity)
      hd hr er ev i (z i) (u i) (observe L hb one hy i)
    linarith only [mul_le_mul_of_nonneg_left key (hw i).1]
  have h3 := sq_nonneg ‖p - v • y‖
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right] at h3
  have h4 : ⟪p, y⟫ = (∑ i, w i * ‖z i‖ ^ 2) + ∑ i, w i * ⟪u i, y⟫ := by
    simp only [p, z, sum_inner, real_inner_smul_left, projection_cross, mul_add, sum_add_distrib]
  rw [h4] at h3
  have e : (∑ i, w i * (‖z i‖ ^ 2 + 2 * ⟪u i, y⟫)) =
      (∑ i, w i * ‖z i‖ ^ 2) + 2 * ∑ i, w i * ⟪u i, y⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [e]
  apply le_of_mul_le_mul_left _ hv
  unfold z at *
  linarith only [h2, mul_nonneg (mul_pos hd hr).le h3]

end Overlap
end Results.YMSquareBound.Range
