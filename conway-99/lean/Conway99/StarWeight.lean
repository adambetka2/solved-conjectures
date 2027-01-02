module

public import Conway99.TernaryResidual

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : V → ZMod 3}

lemma adjacency_bound (h : G.IsSRGWith 99 14 1 2) (f : V → ℤ) :
    9 * ∑ x, f x * (G.adjMatrix ℤ *ᵥ f) x ≤ 27 * ∑ x, f x ^ 2 + (∑ x, f x) ^ 2 := by
  let n := ∑ x, f x
  let g := G.adjMatrix ℤ *ᵥ f
  have sq (x : V) :
      0 ≤ 729 * f x ^ 2 - 486 * (f x * g x) + 81 * g x ^ 2 +
        54 * n * f x - 18 * n * g x + n ^ 2 := by
    linarith only [sq_nonneg (27 * f x - 9 * g x + n)]
  have b := sum_nonneg (s := univ) fun x _ => sq x
  unfold g n at b
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, neighbor_square h,
    neighbor_total h, sum_const, card_univ, h.card, nsmul_eq_mul, Nat.cast_ofNat] at b
  linarith only [b]

omit [DecidableEq V] in
lemma color_total (h : G.IsSRGWith 99 14 1 2) (c : V → ZMod 3) (x : V) :
    ∑ i, (G.adjMatrix ℤ *ᵥ color c i) x = 14 := by
  simp only [G.adjMatrix_mulVec_apply, color]
  rw [sum_comm]
  simp [h.regular x]

omit [DecidableEq V] in
lemma color_card (c : V → ZMod 3) (i : ZMod 3) :
    size c i = ((univ.filter fun y => c y = i).card : ℤ) := by simp [size, color]

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

lemma internal (h : G.IsSRGWith 99 14 1 2) (i : ZMod 3) {x : V} (hx : c x = i) :
    (G.adjMatrix ℤ *ᵥ color c i) x = 2 + 2 * shift G c i x := by
  obtain ⟨j,k,ij,ik,_,e⟩ := other_colors i
  have a := neighbor_difference p h i j x
  have b := neighbor_difference p h i k x
  have t := color_total h c x
  rw [e] at t
  rw [shift_else (hx ▸ ij : c x ≠ j)] at a
  rw [shift_else (hx ▸ ik : c x ≠ k)] at b
  simp only [color, hx, ij, ik, ↓reduceIte] at a b
  linarith only [a,b,t]

lemma color_bound (h : G.IsSRGWith 99 14 1 2) (i : ZMod 3) :
    18 * deviation G c i ≤ size c i ^ 2 + 9 * size c i := by
  have a (x : V) : color c i x * (G.adjMatrix ℤ *ᵥ color c i) x =
      2 * color c i x + 2 * shift G c i x := by
    by_cases q : c x = i
    · rw [internal p h i q]
      simp [color, q]
    simp [shift_else q, color, q]
  have b (x : V) : color c i x ^ 2 = color c i x := by
    unfold color
    split <;> norm_num
  have s := adjacency_bound h (color c i)
  simp only [a,b,sum_add_distrib, ← mul_sum] at s
  unfold size deviation
  linarith only [s]

lemma equal_size (h : G.IsSRGWith 99 14 1 2) {x : V} (m : c x = 0)
    (a : ∀ y, G.Adj x y → c y = 0) {i j : ZMod 3} (i0 : i ≠ 0) (j0 : j ≠ 0) :
    size c i = size c j := by
  have u (b : ZMod 3) (n : b ≠ 0) : residual G c b x = 0 := by
    have e : ∑ y ∈ G.neighborFinset x, shift G c b y = 0 := by
      apply sum_eq_zero
      intro y hy
      exact shift_else ((a y (by simpa using hy)) ▸ n.symm : c y ≠ b)
    rw [residual, G.adjMatrix_mulVec_apply, e, shift_else (m ▸ n.symm : c x ≠ b)]
    norm_num
  have t := residual_difference p h i j x
  rw [u i i0, u j j0] at t
  omega

theorem star_weight (h : G.IsSRGWith 99 14 1 2) {x : V} (m : c x = 0)
    (a : ∀ y, G.Adj x y → c y = 0) (non : c ≠ 0) :
    48 ≤ (univ.filter fun y => c y ≠ 0).card := by
  obtain ⟨i,j,hi,hj,ij,e⟩ := other_colors 0
  have eq := equal_size p h m a hi.symm hj.symm
  have t := size_total h c
  rw [e, ← eq] at t
  have s := second_moment p h hi.symm ij hj
  rw [← eq, sub_self, mul_zero, add_zero] at s
  have u := square_nonneg G c i
  have b := first_moment p h 0 i
  have d := deviation_eq G c i
  have z := color_bound p h 0
  have l := univ.card_filter_add_card_filter_not (fun y => c y = 0)
  rw [card_univ, h.card] at l
  change (univ.filter fun y => c y = 0).card + (univ.filter fun y => c y ≠ 0).card = 99 at l
  have r := color_card c 0
  have nt : 0 < (univ.filter fun y => c y ≠ 0).card := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp non
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have q : size c 0 ≤ 54 := by
    have lt : size c 0 < 99 := by omega
    by_contra! h'
    have g : 0 ≤ deviation G c i := by omega
    nlinarith only [z, g, b, t, mul_pos (sub_pos.mpr lt) (sub_pos.mpr h')]
  omega

end Conway99.Ternary
