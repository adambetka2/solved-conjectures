module

public import Conway99.IsotropicLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {c : V → ZMod 3}

lemma order_three (n : ZMod 3 → ℤ) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ n i ≤ n j ∧ n j ≤ n k ∧
      (∀ a, n i ≤ n a) ∧ ∀ f : ZMod 3 → ℤ, ∑ b, f b = f i + f j + f k := by
  obtain ⟨i, _, m⟩ := exists_min_image univ n univ_nonempty
  have a (b) := m b (mem_univ _)
  obtain ⟨j,k,ij,ik,jk,e⟩ := other_colors i
  rcases le_total (n j) (n k) with l | l
  · exact ⟨i,j,k,ij,ik,jk,a j,l,a,e⟩
  exact ⟨i,k,j,ik,ij,jk.symm,a k,l,a,fun f => by rw [e]; ring⟩

def bandLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (a : ℤ) (x : V) : ℤ :=
  shift G c i x ^ 2 - (2 * a + 1) * shift G c i x + a * (a + 1) * color c i x

lemma band_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (a : ℤ) (x : V) : 0 ≤ bandLoss G c i a x := by
  by_cases e : c x = i
  · simp only [bandLoss, color, e, ↓reduceIte]
    linarith only [consecutive (shift G c i x - a)]
  simp [bandLoss, shift_else e, color, e]

lemma band_total (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (a : ℤ) :
    ∑ x, bandLoss G c i a x =
      square G c i - (2 * a + 1) * deviation G c i + a * (a + 1) * size c i := by
  simp only [bandLoss, square, deviation, size, sum_add_distrib, sum_sub_distrib, ← mul_sum]

lemma band_lower (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (a : ℤ) :
    (2 * a + 1) * deviation G c i - a * (a + 1) * size c i ≤ square G c i := by
  have e := sum_nonneg (s := univ) (fun x _ => band_nonneg G c i a x)
  rw [band_total] at e
  linarith only [e]

lemma band_tight {i : ZMod 3} {a : ℤ}
    (m : (2 * a + 1) * deviation G c i - a * (a + 1) * size c i = square G c i) (x : V) :
    a * color c i x ≤ shift G c i x := by
  by_cases e : c x = i
  · have t : ∑ y, bandLoss G c i a y = 0 := by rw [band_total]; linarith only [m]
    have u := (sum_eq_zero_iff_of_nonneg (fun y _ => band_nonneg G c i a y)).mp t x (mem_univ _)
    simp only [bandLoss, color, e, ↓reduceIte, mul_one] at u ⊢
    by_contra! h
    linarith only [u, mul_pos (sub_pos.mpr h) (sub_pos.mpr
      (show shift G c i x < a + 1 by omega))]
  simp [color, e, shift_else e]

lemma imbalance {k r : ℤ} (k0 : 0 ≤ k) (k6 : k ≤ 6) (r0 : 0 ≤ r)
    (a : k ^ 2 ≤ 5 * r + 1) (b : 8 * r ≤ 2 - 6 * k + 4 * k ^ 2)
    (d : 14 * r ≤ 62 - 24 * k + 4 * k ^ 2) : r = 0 := by
  have l : k ≤ 3 := by
    by_contra! h
    linarith only [a, d, mul_nonneg (show 0 ≤ k - 4 by omega) (show 0 ≤ 16 - k by omega)]
  have t : k ^ 2 ≤ 3 * k := by nlinarith
  have u : r ≤ 1 := by omega
  have m : k ≤ 2 := by nlinarith
  have v : k ^ 2 ≤ 2 * k := by nlinarith
  omega

lemma empty_lines {i : ZMod 3} (e : ((lines G c i).card : ℤ) = 0) :
    (∀ x, shift G c i x = -color c i x) ∧ square G c i = size c i := by
  have t : lines G c i = ∅ := card_eq_zero.mp (by omega)
  have f (x : V) : shift G c i x = -color c i x := by simp [shift, t]
  refine ⟨f, sum_congr rfl fun x _ => ?_⟩
  rw [f, neg_sq]
  unfold color
  split <;> norm_num

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

lemma minimum_size (h : G.IsSRGWith 99 14 1 2)
    (n : ¬ ∃ i, ∀ x, c x = i) {i j k : ZMod 3} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (s : size c i + size c j + size c k = 99)
    (a : size c i ≤ size c j) (b : size c j ≤ size c k) : 18 < size c i := by
  by_contra! f
  have q : 0 ≤ size c i := by rw [color_card]; omega
  have t : 2 * size c i ≤ size c k := by omega
  have w : size c k * (99 - size c k) ≤ 126 * size c i := by
    have low : -size c i ≤ deviation G c i := by rw [deviation_eq]; omega
    linarith only [color_bound p h k, first_moment p h k i, low]
  have z : 0 < size c i := by
    by_contra! m
    have v : 33 ≤ size c k := by omega
    have r : size c k = 99 := by
      by_contra d
      linarith only [m, w, mul_pos (show 0 < size c k by omega)
        (show 0 < 99 - size c k by omega)]
    apply n
    refine ⟨k, fun x => ?_⟩
    rw [color_card] at r
    have e : univ.filter (fun y => c y = k) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_univ,h.card]; omega)
    exact (mem_filter.mp (e.symm ▸ (mem_univ x) : x ∈ univ.filter (fun y => c y = k))).2
  have u : (size c k - 2 * size c i) * (99 - 2 * size c i - size c k) +
      4 * size c i * (18 - size c i) ≤ 0 := by linarith only [w]
  have r : size c i = 18 := by
    by_contra m
    linarith only [u, mul_nonneg (sub_nonneg.mpr t)
      (show 0 ≤ 99 - 2 * size c i - size c k by omega),
      mul_pos z (show 0 < 18 - size c i by omega)]
  have l : size c j = 18 := by
    by_contra m
    rw [r] at u
    linarith only [u, mul_pos (show 0 < size c k - 2 * 18 by omega)
      (show 0 < 99 - 2 * 18 - size c k by omega)]
  have e : size c k = 63 := by omega
  have g := second_moment p h ij ik jk
  rw [r, l, e] at g
  have o := color_bound p h k
  rw [e] at o
  have q' := first_moment p h k i
  have t' := square_nonneg G c i
  omega

lemma bottom_moments (h : G.IsSRGWith 99 14 1 2)
    {i j k : ZMod 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {u : ℤ} (pos : 0 ≤ u) (lim : u ≤ 6)
    (a : size c i = 21) (b : size c j = 39 - 3 * u) (d : size c k = 39 + 3 * u) :
    ((lines G c i).card : ℤ) = 0 ∧ size c j = 36 ∧ size c k = 42 ∧
      deviation G c k = 105 ∧ square G c k = 273 := by
  let r : ℤ := (lines G c i).card
  have e : deviation G c i = 3 * r - 21 := by rw [deviation_eq, a]
  have f : deviation G c k = 3 * r + 87 + 18 * u := by
    linarith only [e, a, d, first_moment p h k i]
  have t : square G c i = 7 * r + 23 - 2 * u ^ 2 := by
    have v := second_moment p h ij ik jk
    rw [e,a,b,d] at v
    linarith only [v]
  have w : square G c k = 7 * r + 203 + 66 * u + 4 * u ^ 2 := by
    have v := second_moment p h ik.symm jk.symm ij
    rw [f,a,b,d] at v
    linarith only [v]
  have r0 : r = 0 := by
    apply imbalance pos lim (by unfold r; omega)
    · linarith only [t, e, band_lower G c i (-1)]
    · linarith only [d, f, w, band_lower G c k 2]
    · linarith only [d, f, w, band_lower G c k 3]
  have m := (empty_lines (c := c) (G := G) (i := i) r0).2
  have q : u = 1 := by nlinarith
  rw [q] at b d f w
  exact ⟨r0, by omega, by omega, by omega, by norm_num [r0] at w; exact w⟩

lemma low_neighbors (h : G.IsSRGWith 99 14 1 2)
    {i j k : ZMod 3} (ij : i ≠ j) (jk : j ≠ k)
    (a : size c i = 21) (d : size c k = 42)
    (v : ∀ x, shift G c i x = -color c i x)
    (w : ∀ x, 2 * color c k x ≤ shift G c k x) (x : V) :
    2 * color c j x ≤ shift G c j x := by
  by_cases e : c x = j
  · have m := neighbor_difference p h k i x
    have q := neighbor_difference p h j i x
    have r := residual_difference p h k i x
    have l := internal p h j e
    have si := shift_else (G := G) (c := c) (x := x) (i := i) (by rw [e]; exact ij.symm)
    have sk := shift_else (G := G) (c := c) (x := x) (i := k) (by rw [e]; exact jk)
    have t : 2 * (G.adjMatrix ℤ *ᵥ color c k) x ≤ (G.adjMatrix ℤ *ᵥ shift G c k) x := by
      simp only [G.adjMatrix_mulVec_apply, mul_sum]
      exact sum_le_sum fun y _ => w y
    have z : (G.adjMatrix ℤ *ᵥ shift G c i) x = -(G.adjMatrix ℤ *ᵥ color c i) x := by
      simp only [G.adjMatrix_mulVec_apply, v, sum_neg_distrib]
    simp only [residual, a, d, sk, si, z] at r
    simp only [si, sk, color, e, ij.symm, jk, ↓reduceIte] at m q l t r ⊢
    omega
  simp [color, e, shift_else e]

omit p in
theorem fiber_bound (h : G.IsSRGWith 99 14 1 2) (c : labels G)
    (n : ¬ ∃ i, ∀ x, c.val x = i) (i : ZMod 3) :
    24 ≤ size c.val i := by
  have t : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z →
      c.val x + c.val y + c.val z = 0 := fun _ _ _ a b d => line_sum c a b d
  obtain ⟨a,b,d,ab,ad,bd,l,r,m,u⟩ := order_three (size c.val)
  apply le_trans _ (m i)
  have s := size_total h c.val
  rw [u] at s
  have w := minimum_size t h n ab ad bd s l r
  have da := size_three h c a
  by_contra! no
  have z : size c.val a = 21 := by omega
  obtain ⟨v,e⟩ := size_three h c d
  obtain ⟨f,sb,sd,md,hd⟩ := bottom_moments t h ab ad bd (u := v - 13)
    (by omega) (by omega) z (by omega) (by omega)
  have low : 2 * size c.val b ≤ deviation G c.val b := by
    unfold size deviation
    rw [mul_sum]
    exact sum_le_sum fun x _ => low_neighbors t h ab bd z sd (empty_lines f).1
      (band_tight (a := 2) (by rw [md, sd, hd]; norm_num)) x
  have q := first_moment t h d b
  omega

end Conway99.Ternary
