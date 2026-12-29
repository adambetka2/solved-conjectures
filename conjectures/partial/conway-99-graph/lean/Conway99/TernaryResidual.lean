module

public import Conway99.TernaryMoments
public import Conway99.ColorPacking

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : V → ZMod 3}

lemma consecutive (n : ℤ) : 0 ≤ n * (n - 1) := by
  rcases le_or_gt n 0 with h | h <;> nlinarith

lemma bounds (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {f : V → ℤ}
    (m : ∑ x, f x = 3) (e : ∑ x, f x ^ 2 = 7) (x : V) :
    -2 ≤ (G.adjMatrix ℤ *ᵥ f) x ∧ (G.adjMatrix ℤ *ᵥ f) x ≤ 5 - f x := by
  have q (y : V) : f y - f y ^ 2 ≤ 2 * (G.adjMatrix ℤ x y * f y) ∧
      2 * (G.adjMatrix ℤ x y * f y + if x = y then f y else 0) ≤ f y ^ 2 + f y := by
    have a := consecutive (f y)
    have b := consecutive (-f y)
    by_cases h : G.Adj x y
    · simp [h, h.ne, _root_.SimpleGraph.adjMatrix_apply]
      constructor <;> linarith
    simp only [_root_.SimpleGraph.adjMatrix_apply, h, ↓reduceIte, zero_mul, zero_add]
    split <;> constructor <;> linarith
  have u := sum_le_sum (s := univ) fun y _ => (q y).1
  have v := sum_le_sum (s := univ) fun y _ => (q y).2
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, m, e] at u v
  simp only [Matrix.mulVec_apply, dotProduct, row_apply]
  omega

def negative (f : V → ℤ) (x : V) : ℤ := if f x = -1 then 1 else 0

def pairing (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) : ℤ := ∑ x, shift G c i x * residual G c i x

lemma negative_pairs (h : G.IsSRGWith 99 14 1 2) {f : V → ℤ}
    (m : ∑ x, f x = 3) (e : ∑ x, f x ^ 2 = 7) (b : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    ∑ x, (G.adjMatrix ℤ *ᵥ negative f) x * ((G.adjMatrix ℤ *ᵥ negative f) x - 1) ≤ 4 := by
  have u (x : V) : 2 * negative f x = f x ^ 2 - f x := by
    unfold negative
    split
    · rename_i h
      rw [h]
      norm_num
    · have a := b x
      have t : 0 ≤ f x := by omega
      nlinarith [consecutive (f x)]
  have w : ∑ x, negative f x = 2 := by
    have z := sum_congr (s₁ := univ) rfl fun x _ => u x
    rw [← mul_sum, sum_sub_distrib, m, e] at z
    omega
  have r : ∑ x, negative f x ^ 2 = 2 := by
    simp_rw [show ∀ x, negative f x ^ 2 = negative f x from
      fun x => by unfold negative; split <;> norm_num, w]
  have n (x : V) : 0 ≤ negative f x := by unfold negative; split <;> norm_num
  have q : 0 ≤ ∑ x, negative f x * (G.adjMatrix ℤ *ᵥ negative f) x := by
    refine sum_nonneg fun x _ => mul_nonneg (n _) ?_
    rw [G.adjMatrix_mulVec_apply]
    exact sum_nonneg fun _ _ => n _
  simp only [mul_sub, ← sq, mul_one, sum_sub_distrib, neighbor_square h,
    neighbor_total h, r, w]
  linarith

lemma residual_norm (h : G.IsSRGWith 99 14 1 2) (c : V → ZMod 3) (i : ZMod 3) :
    ∑ x, residual G c i x ^ 2 = 2 * deviation G c i ^ 2 - 7 * pairing G c i := by
  let f := shift G c i
  have a (x : V) : residual G c i x ^ 2 + 7 * (f x * residual G c i x) =
      (G.adjMatrix ℤ *ᵥ f) x ^ 2 - 12 * f x ^ 2 + f x * (G.adjMatrix ℤ *ᵥ f) x := by
    unfold residual f
    ring
  have u := sum_congr (s₁ := univ) rfl fun x _ => a x
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, neighbor_square h] at u
  unfold pairing deviation
  unfold f at u
  linarith

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

lemma isolated_value (h : G.IsSRGWith 99 14 1 2) {i : ZMod 3} {x : V}
    (n : shift G c i x = -1) : residual G c i x = 3 := by
  have u : ∑ y ∈ G.neighborFinset x, shift G c i y = 0 :=
    sum_eq_zero fun y m => shift_else (isolated p h (show G.Adj x y by simpa using m) n)
  rw [residual, G.adjMatrix_mulVec_apply, u, n]
  norm_num

variable (h : G.IsSRGWith 99 14 1 2) (t : ∀ i, size c i = 33)
include h t

lemma common (i j : ZMod 3) : residual G c i = residual G c j := by
  funext x
  have q := residual_difference p h i j x
  rw [t, t] at q
  omega

variable (d : ∀ i, deviation G c i = 3 ∧ square G c i = 7)
include d

lemma small (i : ZMod 3) (x : V) : -1 ≤ shift G c i x ∧ shift G c i x ≤ 1 := by
  refine ⟨shift_lower G c i x, ?_⟩
  obtain ⟨j,_,ne,_,_,_⟩ := other_colors i
  by_cases a : c x = i
  · have u := congrFun (common p h t i j) x
    unfold residual at u
    rw [shift_else (a ▸ ne : c x ≠ j)] at u
    have b := bounds G (f := shift G c i) (d i).1 (d i).2 x
    have b' := bounds G (f := shift G c j) (d j).1 (d j).2 x
    omega
  rw [shift_else a]
  norm_num

lemma pairing_lower (i : ZMod 3) : -13 ≤ pairing G c i := by
  obtain ⟨j,_,ne,_,_,_⟩ := other_colors i
  let k := G.adjMatrix ℤ *ᵥ negative (shift G c j)
  have lower (x : V) : -k x ≤ (G.adjMatrix ℤ *ᵥ shift G c j) x := by
    unfold k
    simp only [G.adjMatrix_mulVec_apply, ← sum_neg_distrib]
    apply sum_le_sum
    intro y _
    have := shift_lower G c j y
    unfold negative
    split <;> omega
  have val (x : V) :
      -(4 * shift G c i x ^ 2 - 2 * shift G c i x) - k x * (k x - 1) ≤
        2 * (shift G c i x * residual G c i x) := by
    have b := small p h t d i x
    have a := consecutive (k x)
    by_cases w : shift G c i x = -1
    · rw [isolated_value p h w, w]
      linarith
    by_cases w' : shift G c i x = 0
    · rw [w']
      linarith
    have u : shift G c i x = 1 := by omega
    have m : c x = i := by
      by_contra v
      rw [shift_else v] at u
      contradiction
    rw [u, common p h t i j, residual, shift_else (m ▸ ne : c x ≠ j)]
    linarith only [lower x, consecutive (k x - 1)]
  have u := sum_le_sum (s := univ) fun x _ => val x
  simp only [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at u
  have l := negative_pairs h (f := shift G c j) (d j).1 (d j).2 (small p h t d j)
  have m := d i
  unfold deviation square at m
  unfold pairing
  unfold k at u
  linarith

lemma pairing_equal (i j : ZMod 3) : pairing G c i = pairing G c j := by
  have u := residual_norm h c i
  have v := residual_norm h c j
  rw [(d i).1, common p h t i j] at u
  rw [(d j).1] at v
  omega

lemma pairing_upper (i : ZMod 3) : pairing G c i ≤ -15 := by
  let z := residual G c i
  have a (x : V) : 0 ≤ z x ^ 2 - z x + 2 * ∑ j, shift G c j x * residual G c j x := by
    have r : ∑ j, shift G c j x * residual G c j x = shift G c (c x) x * z x := by
      rw [sum_eq_single_of_mem (c x) (mem_univ _) ?_, common p h t (c x) i]
      · intro j _ nj
        rw [shift_else nj.symm, zero_mul]
    rw [r]
    have b := small p h t d (c x) x
    by_cases m : shift G c (c x) x = -1
    · have e : z x = 3 := by rw [show z = _ from common p h t i (c x), isolated_value p h m]
      rw [m, e]
      norm_num
    by_cases n : shift G c (c x) x = 0
    · rw [n]
      linarith [consecutive (z x)]
    rw [show shift G c (c x) x = 1 by omega]
    linarith [consecutive (-z x)]
  have u := sum_nonneg (s := univ) fun x _ => a x
  have q : ∑ x, z x = 33 := by
    have m := (d i).1
    unfold deviation at m
    simp only [z, residual, sum_sub_distrib, ← mul_sum, neighbor_total h, m]
    norm_num
  have l : ∑ j, pairing G c j = 3 * pairing G c i := by
    rw [sum_congr rfl fun j _ => pairing_equal p h t d j i, sum_const, card_univ, ZMod.card]
    simp
  have e : ∑ x, z x ^ 2 = 18 - 7 * pairing G c i := by
    rw [show z = _ from rfl, residual_norm h c i, (d i).1]
    norm_num
  rw [sum_add_distrib, sum_sub_distrib, e, q, ← mul_sum, sum_comm] at u
  unfold pairing at l u ⊢
  linarith

omit p h d t in
theorem monochromatic_bound (h : G.IsSRGWith 99 14 1 2) (c : V → ZMod 3)
    (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0) :
    39 ≤ ((G.cliqueFinset 3).filter fun L => (L.image c).card = 1).card := by
  by_contra! w
  have few : ∑ i, deviation G c i ≤ 15 := by rw [deviation_total h]; omega
  have n := balanced p h few
  rcases balanced_moments p h few with a | b
  · exact no_flat p h n a
  exact (by omega : ¬ (-13 : ℤ) ≤ -15)
    ((pairing_lower p h n b 0).trans (pairing_upper p h n b 0))

end Conway99.Ternary
