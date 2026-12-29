module

public import Conway99.TernaryLines

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : V → ZMod 3}

omit [DecidableEq V] in
lemma symmetric_sum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℤ) :
    ∑ x, f x * (G.adjMatrix ℤ *ᵥ g) x = ∑ x, (G.adjMatrix ℤ *ᵥ f) x * g x := by
  change f ⬝ᵥ (G.adjMatrix ℤ *ᵥ g) = _
  rw [dotProduct_mulVec]
  simp only [dotProduct, _root_.SimpleGraph.adjMatrix_mulVec_apply,
    _root_.SimpleGraph.adjMatrix_vecMul_apply]

omit [DecidableEq V] in
lemma neighbor_total (h : G.IsSRGWith 99 14 1 2) (f : V → ℤ) :
    ∑ x, (G.adjMatrix ℤ *ᵥ f) x = 14 * ∑ x, f x := by
  simpa only [_root_.SimpleGraph.adjMatrix_mulVec_const_apply_of_regular h.regular,
    Function.const_apply, one_mul, mul_one, Nat.cast_ofNat, ← mul_sum]
    using symmetric_sum G (Function.const V 1) f

lemma neighbor_twice (h : G.IsSRGWith 99 14 1 2) (f : V → ℤ) (x : V) :
    (G.adjMatrix ℤ *ᵥ G.adjMatrix ℤ *ᵥ f) x =
      12 * f x + 2 * ∑ y, f y - (G.adjMatrix ℤ *ᵥ f) x := by
  have a (x y : V) : (G.adjMatrix ℤ * G.adjMatrix ℤ) x y =
      (if x = y then 12 else 0) + 2 - G.adjMatrix ℤ x y := by
    have e := Rigidity.pair h x y
    simp_rw [Rigidity.symm (G := G) _ x] at e
    simpa only [Matrix.mul_apply, _root_.SimpleGraph.adjMatrix_apply, Rigidity.edge] using e
  rw [mulVec_mulVec]
  simp only [Matrix.mulVec_apply, dotProduct, row_apply, a, sub_mul, add_mul, ite_mul, zero_mul,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]

lemma neighbor_square (h : G.IsSRGWith 99 14 1 2) (f : V → ℤ) :
    ∑ x, (G.adjMatrix ℤ *ᵥ f) x ^ 2 =
      12 * ∑ x, f x ^ 2 + 2 * (∑ x, f x) ^ 2 - ∑ x, f x * (G.adjMatrix ℤ *ᵥ f) x := by
  have a := symmetric_sum G f (G.adjMatrix ℤ *ᵥ f)
  simp_rw [neighbor_twice h, ← sq] at a
  rw [← a]
  have e (x : V) : f x * (12 * f x + 2 * ∑ y, f y - (G.adjMatrix ℤ *ᵥ f) x) =
      12 * f x ^ 2 + f x * (2 * ∑ y, f y) - f x * (G.adjMatrix ℤ *ᵥ f) x := by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

def residual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (x : V) : ℤ :=
  (G.adjMatrix ℤ *ᵥ shift G c i) x - 3 * shift G c i x

lemma square_nonneg (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) : 0 ≤ square G c i := sum_nonneg fun _ _ => sq_nonneg _

lemma other_colors (i : ZMod 3) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∀ f : ZMod 3 → ℤ, ∑ b, f b = f i + f j + f k := by
  have e : ((univ : Finset (ZMod 3)).erase i).card = 2 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, ZMod.card]
  obtain ⟨j,k,jk,b⟩ := card_eq_two.mp e
  have ij : i ≠ j := (mem_erase.mp (b.symm ▸ (show j ∈ ({j,k} : Finset _) by simp) :
    j ∈ univ.erase i)).1.symm
  have ik : i ≠ k := (mem_erase.mp (b.symm ▸ (show k ∈ ({j,k} : Finset _) by simp) :
    k ∈ univ.erase i)).1.symm
  refine ⟨j,k,ij,ik,jk,fun f => ?_⟩
  rw [← sum_erase_add _ _ (mem_univ i), b, sum_pair jk]
  ring

lemma shift_disjoint {i j : ZMod 3} (ne : i ≠ j) (x : V) :
    (color c i x - color c j x) * (shift G c i x - shift G c j x) =
      shift G c i x + shift G c j x ∧
    (shift G c i x - shift G c j x) ^ 2 = shift G c i x ^ 2 + shift G c j x ^ 2 := by
  by_cases a : c x = i
  · have b : c x ≠ j := a ▸ ne
    simp [color, a, ne, shift_else b]
  by_cases b : c x = j
  · simp [color, b, ne.symm, shift_else a]
  simp [shift_else a, shift_else b]

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

theorem first_moment (h : G.IsSRGWith 99 14 1 2) (i j : ZMod 3) :
    deviation G c i - deviation G c j = 6 * (size c i - size c j) := by
  have a := sum_congr (s₁ := univ) rfl fun x _ => neighbor_difference p h i j x
  simp only [sum_sub_distrib, ← mul_sum, neighbor_total h] at a
  unfold deviation size
  omega

theorem residual_difference (h : G.IsSRGWith 99 14 1 2) (i j : ZMod 3) (x : V) :
    3 * (residual G c i x - residual G c j x) = 2 * (size c i - size c j) := by
  have b := sum_congr (s₁ := G.neighborFinset x) rfl fun y _ => neighbor_difference p h i j y
  simp only [sum_sub_distrib, ← mul_sum] at b
  simp_rw [← G.adjMatrix_mulVec_apply] at b
  rw [neighbor_twice h, neighbor_twice h] at b
  unfold residual size
  linarith only [b, neighbor_difference p h i j x]

lemma pair_moment (h : G.IsSRGWith 99 14 1 2) {i j : ZMod 3} (ne : i ≠ j) :
    9 * (square G c i + square G c j) = 21 * (deviation G c i + deviation G c j) +
      2 * (size c i - size c j) ^ 2 := by
  let u := color c i - color c j
  let v := shift G c i - shift G c j
  let n := size c i - size c j
  have b (x : V) : (G.adjMatrix ℤ *ᵥ u) x = 3 * v x - 4 * u x := by
    unfold u v
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    exact neighbor_difference p h i j x
  have a (x : V) : 3 * (G.adjMatrix ℤ *ᵥ v) x = 9 * v x + 2 * n := by
    unfold v n
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.sub_apply]
    have q := residual_difference p h i j x
    unfold residual at q
    linarith
  have e := congrArg (fun z : ℤ => 3 * z) (symmetric_sum G u v)
  have ex (x : V) : 3 * (u x * (G.adjMatrix ℤ *ᵥ v) x) =
      9 * (shift G c i x + shift G c j x) + u x * (2 * n) := by
    have q : u x * v x = _ := (shift_disjoint (G := G) (c := c) ne x).1
    linear_combination u x * (a x) + 9 * q
  have ey (x : V) : 3 * ((G.adjMatrix ℤ *ᵥ u) x * v x) =
      9 * (shift G c i x ^ 2 + shift G c j x ^ 2) -
      12 * (shift G c i x + shift G c j x) := by
    have q : u x * v x = _ := (shift_disjoint (G := G) (c := c) ne x).1
    have r : v x ^ 2 = _ := (shift_disjoint (G := G) (c := c) ne x).2
    rw [b]
    linear_combination 9 * r - 12 * q
  have su : ∑ x, u x = n := by simp [u, n, size, sum_sub_distrib]
  rw [mul_sum, mul_sum] at e
  simp only [ex, ey, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, su] at e
  change 9 * (square G c i + square G c j) = 21 * (deviation G c i + deviation G c j) + 2 * n ^ 2
  unfold square deviation
  linarith only [e]

theorem second_moment (h : G.IsSRGWith 99 14 1 2) {i j k : ZMod 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    9 * square G c i = 21 * deviation G c i +
      2 * (size c i - size c j) * (size c i - size c k) := by
  linarith only [pair_moment p h ij, pair_moment p h ik, pair_moment p h jk]

omit p in
lemma size_arithmetic {n r s a b d t : ℤ} (card : n + r + s = 99)
    (low : -n ≤ a) (few : a + b + d ≤ 15) (left : a - b = 6 * (n - r))
    (right : a - d = 6 * (n - s)) (pos : 0 ≤ t)
    (eq : 9 * t = 21 * a + 2 * (n - r) * (n - s)) : 33 ≤ n := by
  have f : a ≤ 5 - 6 * (33 - n) := by omega
  have g : 28 ≤ n := by omega
  by_contra! h
  have e : 1 ≤ 33 - n := by omega
  have q : 0 ≤ (33 - n - 1) * (5 - (33 - n)) :=
    mul_nonneg (by omega) (by omega)
  have u : 8 * (n - r) * (n - s) ≤ 9 * (33 - n) ^ 2 := by
    rw [show 9 * (33 - n) ^ 2 = ((n - r) + (n - s)) ^ 2 by
      rw [show n - r + (n - s) = -3 * (33 - n) by omega]; ring]
    nlinarith [sq_nonneg ((n - r) - (n - s))]
  linarith

theorem balanced (h : G.IsSRGWith 99 14 1 2) (few : ∑ i, deviation G c i ≤ 15) :
    ∀ i, size c i = 33 := by
  have a (i : ZMod 3) : 33 ≤ size c i := by
    obtain ⟨j,k,ij,ik,jk,e⟩ := other_colors i
    have t := size_total h c
    rw [e] at t few
    have u : -size c i ≤ deviation G c i := by rw [deviation_eq]; omega
    exact size_arithmetic t u few (first_moment p h i j) (first_moment p h i k)
      (square_nonneg _ _ _) (second_moment p h ij ik jk)
  intro i
  obtain ⟨j,k,_,_,_,e⟩ := other_colors i
  have t := size_total h c
  rw [e] at t
  linarith [a i, a j, a k]

theorem balanced_moments (h : G.IsSRGWith 99 14 1 2) (few : ∑ i, deviation G c i ≤ 15) :
    (∀ i x, shift G c i x = 0) ∨ (∀ i, deviation G c i = 3 ∧ square G c i = 7) := by
  have t := balanced p h few
  have m (i : ZMod 3) : deviation G c i = deviation G c 0 := by
    have e := first_moment p h i 0
    rw [t, t] at e
    omega
  have u (i : ZMod 3) : 3 * square G c i = 7 * deviation G c 0 := by
    obtain ⟨j,k,ij,ik,jk,_⟩ := other_colors i
    have q := second_moment p h ij ik jk
    rw [t, t, t, m] at q
    linarith
  have a : ∑ i, deviation G c i = 3 * deviation G c 0 := by
    rw [sum_congr rfl fun i _ => m i, sum_const, card_univ, ZMod.card]
    simp
  have d := square_nonneg G c 0
  have e := u 0
  by_cases z : deviation G c 0 = 0
  · left
    intro i x
    have q : square G c i = 0 := by have := u i; omega
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun y _ => sq_nonneg (shift G c i y))).mp q x (mem_univ _))
  · right
    intro i
    have := u i
    rw [m]
    omega

end Conway99.Ternary
