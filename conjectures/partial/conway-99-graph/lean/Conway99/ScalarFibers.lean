module

public import Conway99.FiberMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {W : Type*} [AddCommGroup W] [DecidableEq W]

def pairs (f : V → W) : ℤ :=
  ∑ x, ∑ y, if f x = f y then 1 else 0

def triples (f : V → W) : ℤ :=
  ∑ x, ∑ y, ∑ z, if f x + f y + f z = 0 then 1 else 0

def extra (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → W) : ℤ :=
  ∑ x, ∑ y, ∑ z, if x ≠ y ∧ ¬G.Adj x y ∧ f x + f y + f z = 0 then 1 else 0

omit [DecidableEq V] in
lemma color_sum_by (c : V → ZMod 3) (f : ZMod 3 → ℤ) :
    (∑ x, f (c x)) = ∑ i, size c i * f i := by
  simp only [size, color, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset (ZMod 3)))]
  simp

omit [DecidableEq V] in
lemma pair_expansion (c : V → ZMod 3) :
    pairs c = ∑ i, size c i ^ 2 := by
  have p (x : V) : (∑ y, if c x = c y then (1:ℤ) else 0) = size c (c x) := by
    simp [size, color, eq_comm]
  unfold pairs
  simp_rw [p]
  simpa only [sq] using color_sum_by c (size c)

omit [DecidableEq V] in
lemma triple_expansion (c : V → ZMod 3) :
    triples c = ∑ i, size c i * ∑ j, size c j * size c (-(i+j)) := by
  have p (x y : V) : (∑ z, if c x + c y + c z = 0 then (1:ℤ) else 0) =
      size c (-(c x + c y)) := by
    apply sum_congr rfl
    intro z _
    simp only [color, ← neg_eq_iff_add_eq_zero, eq_comm]
  have q (x : V) : (∑ y, size c (-(c x + c y))) =
      ∑ j, size c j * size c (-(c x + j)) := color_sum_by c (fun j => size c (-(c x + j)))
  unfold triples
  simp_rw [p,q]
  exact color_sum_by c (fun i => ∑ j, size c j * size c (-(i+j)))

lemma three_zero (i : ZMod 3) : -(i+i) = i := by
  rw [neg_eq_iff_add_eq_zero, show i + i + i = (3:ZMod 3) * i by ring,
    show (3 : ZMod 3) = 0 by decide, zero_mul]

lemma third_color {i j k : ZMod 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    -(i+j) = k := by
  have m : ({i,j,k} : Finset (ZMod 3)) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [ij,ik,jk,ZMod.card])
  have e : -(i+j) ∈ ({i,j,k} : Finset (ZMod 3)) := by rw [m]; exact mem_univ _
  simp only [mem_insert, mem_singleton] at e
  rcases e with e | e | e
  · exact (ij (add_left_cancel (neg_injective ((three_zero i).trans e.symm)))).elim
  · rw [add_comm] at e
    exact (ij (add_left_cancel (neg_injective (e.trans (three_zero j).symm)))).elim
  exact e

omit [DecidableEq V] in
lemma three_counts (c : V → ZMod 3) {i j k : ZMod 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : ∀ f : ZMod 3 → ℤ, ∑ b, f b = f i + f j + f k) :
    triples c = size c i ^ 3 + size c j ^ 3 + size c k ^ 3 +
      6 * size c i * size c j * size c k := by
  rw [triple_expansion, u]
  simp only [u, three_zero, third_color ij ik jk, third_color ik ij jk.symm,
    third_color jk ij.symm ik.symm, third_color ij.symm jk ik, third_color ik.symm jk.symm ij,
    third_color jk.symm ik.symm ij.symm]
  ring

lemma cubic_lower {a b d : ℤ} (s : a + b + d = 0)
    (m : -3 ≤ a) (l : a ≤ b) (r : b ≤ d) :
    0 ≤ 7 * a * b * d + 3 * (a ^ 2 + b ^ 2 + d ^ 2) := by
  by_cases z : b ≤ 0
  · have u : 0 ≤ a * b * d := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by omega) z) (by omega)
    linarith only [u, sq_nonneg a, sq_nonneg b, sq_nonneg d]
  have e : 4 * (7 * a * b * d + 3 * (a ^ 2 + b ^ 2 + d ^ 2)) =
      (18 + 7 * a) * a ^ 2 + (6 - 7 * a) * (d - b) ^ 2 := by
    rw [show d = -a - b by omega]
    ring
  by_cases u : 0 ≤ 18 + 7 * a
  · linarith only [e, mul_nonneg u (sq_nonneg a),
      mul_nonneg (show 0 ≤ 6 - 7 * a by omega) (sq_nonneg (d - b))]
  have v : a = -3 := by omega
  rw [v] at e ⊢
  have t : 1 ≤ (d - b) ^ 2 := by nlinarith [show 1 ≤ d - b by omega]
  linarith only [e, t]

lemma scalar_inequality {x y z : ℤ} (s : x + y + z = 99)
    (m : 24 ≤ x) (l : x ≤ y) (r : y ≤ z)
    (p : 3 ∣ x) (q : 3 ∣ y) (w : 3 ∣ z) :
    0 ≤ 7 * (3 * (x ^ 3 + y ^ 3 + z ^ 3 + 6 * x * y * z) - 99 ^ 3) +
      81 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) - 99 ^ 2) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  obtain ⟨d,hd⟩ := w
  have f := cubic_lower (a := a-11) (b := b-11) (d := d-11)
    (by omega) (by omega) (by omega) (by omega)
  rw [ha,hb,hd, show d = 33 - a - b by omega]
  rw [show d = 33 - a - b by omega] at f
  linear_combination 729 * f

lemma scalar_fiber (h : G.IsSRGWith 99 14 1 2) (c : labels G) :
    0 ≤ 7 * (3 * triples c.val - 99 ^ 3) + 81 * (3 * pairs c.val - 99 ^ 2) := by
  by_cases n : ∃ i, ∀ x, c.val x = i
  · obtain ⟨i,m⟩ := n
    have q : i + i + i = 0 := neg_eq_iff_add_eq_zero.mp (three_zero i)
    simp [pairs, triples, m, q, h.card]
  obtain ⟨i,j,k,ij,ik,jk,l,r,_,u⟩ := order_three (size c.val)
  have s := size_total h c.val
  rw [u] at s
  rw [three_counts c.val ij ik jk u, pair_expansion, u]
  exact scalar_inequality s (fiber_bound h c n i) l r (size_three h c i)
    (size_three h c j) (size_three h c k)

end Conway99.Ternary
