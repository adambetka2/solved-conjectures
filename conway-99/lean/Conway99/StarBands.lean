module

public import Conway99.PentagonCut

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

structure ShortWord (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (c : V → ZMod 3) : Prop where
  graph : G.IsSRGWith 99 14 1 2
  center : c x = 0
  near : ∀ y, G.Adj x y → c y = 0
  line : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → G.Adj v w → c u + c v + c w = 0
  zeros : size c 0 = 51
  rest : ∀ i, i ≠ 0 → size c i = 24

namespace ShortWord

variable {x y : V} {c : V → ZMod 3} (F : ShortWord G x c)

def root (x y : V) : ℤ := if x = y then 1 else 0

def loss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) (c : V → ZMod 3)
    (y : V) : ℤ :=
  shift G c 0 y ^ 2 - 7 * shift G c 0 y + 12 * color c 0 y +
    2 * (Rigidity.edge G x y * shift G c 0 y) - 6 * Rigidity.edge G x y - 6 * root x y

lemma root_sum (x : V) : ∑ y, root x y = 1 := by simp [root]

lemma center_degree
    (p : ∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → G.Adj v w → c u + c v + c w = 0)
    (h : G.IsSRGWith 99 14 1 2) (m : c x = 0) (a : ∀ y, G.Adj x y → c y = 0) :
    shift G c 0 x = 6 := by
  have t := internal p h 0 m
  have a : (G.adjMatrix ℤ *ᵥ color c 0) x = 14 := by
    rw [G.adjMatrix_mulVec_apply, sum_congr rfl (g := fun _ => 1) (fun y hy => by
      simp [color, a y (by simpa using hy)]), sum_const]
    simp [h.regular x]
  omega

include F

lemma root_shift : shift G c 0 x = 6 := center_degree F.line F.graph F.center F.near

lemma residual_root : residual G c 0 x = 18 := by
  have n : (1 : ZMod 3) ≠ 0 := one_ne_zero
  have a : residual G c 1 x = 0 := by
    rw [residual, G.adjMatrix_mulVec_apply, sum_eq_zero
      (fun y m => shift_else (show c y ≠ 1 by rw [F.near y (by simpa using m)]; exact n.symm)),
      shift_else (show c x ≠ 1 by rw [F.center]; exact n.symm)]
    norm_num
  have b := residual_difference F.line F.graph 0 1 x
  rw [F.zeros,F.rest _ n,a] at b
  omega

lemma parent_sum : ∑ y, Rigidity.edge G x y * shift G c 0 y = 36 := by
  have a := F.residual_root
  rw [residual, F.root_shift] at a
  change (∑ y, Rigidity.edge G x y * shift G c 0 y) - 3 * 6 = 18 at a
  omega

lemma loss_nonneg (y : V) : 0 ≤ loss G x c y := by
  by_cases e : x = y
  · subst y
    simp [loss, F.root_shift, Rigidity.edge, root, color, F.center]
  by_cases a : G.Adj x y
  · simp only [loss, Rigidity.edge, a, root, e, color, F.near _ a, ↓reduceIte]
    linarith only [consecutive (shift G c 0 y - 2)]
  by_cases k : c y = 0
  · simp only [loss, Rigidity.edge, a, root, e, color, k, ↓reduceIte]
    linarith only [consecutive (shift G c 0 y - 3)]
  simp [loss, Rigidity.edge, a, root, e, color, k, shift_else k]

lemma loss_total :
    ∑ y, loss G x c y = square G c 0 - 7 * deviation G c 0 + 594 := by
  simp only [loss, sum_add_distrib, sum_sub_distrib, ← mul_sum, F.parent_sum, root_sum,
    Rigidity.degree F.graph]
  rw [← size, F.zeros, ← square, ← deviation]
  ring

lemma moments : deviation G c 0 = 162 ∧ ∑ y, loss G x c y = 0 := by
  obtain ⟨i,j,hi,hj,ij,_⟩ := other_colors 0
  have t := second_moment F.line F.graph hi hj ij
  rw [F.zeros, F.rest _ hi.symm, F.rest _ hj.symm] at t
  have s := second_moment F.line F.graph hi.symm ij hj
  rw [F.rest _ hi.symm, F.rest _ hj.symm] at s
  have u := square_nonneg G c i
  have q := first_moment F.line F.graph 0 i
  rw [F.zeros, F.rest _ hi.symm] at q
  have b := sum_nonneg (s := univ) fun y _ => F.loss_nonneg y
  have a := F.loss_total
  omega

lemma loss_zero (y : V) : loss G x c y = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun z _ => F.loss_nonneg z)).mp F.moments.2 y (mem_univ _)

lemma residual_all (y : V) : (G.adjMatrix ℤ *ᵥ shift G c 0) y = 3 * shift G c 0 y + 18 := by
  obtain ⟨i,j,hi,hj,ij,_⟩ := other_colors 0
  have s := second_moment F.line F.graph hi.symm ij hj
  rw [F.rest _ hi.symm, F.rest _ hj.symm] at s
  have q := first_moment F.line F.graph 0 i
  rw [F.zeros, F.rest _ hi.symm, F.moments.1] at q
  have a : shift G c i = 0 := by
    ext z
    have e : ∑ z, shift G c i z ^ 2 = 0 := by unfold square at s; omega
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun z _ => sq_nonneg (shift G c i z))).mp e z (mem_univ _))
  have b := residual_difference F.line F.graph 0 i y
  rw [F.zeros, F.rest _ hi.symm, residual, residual, a, Matrix.mulVec_zero, Pi.zero_apply] at b
  omega

lemma parent_band (m : G.Adj x y) : shift G c 0 y = 2 ∨ shift G c 0 y = 3 := by
  have a := F.loss_zero y
  simp only [loss, Rigidity.edge, m, root, m.ne, color, F.near y m, ↓reduceIte] at a
  have b : (shift G c 0 y - 2) * (shift G c 0 y - 3) = 0 := by linarith
  rw [mul_eq_zero] at b
  omega

lemma outer_band (e : x ≠ y) (m : ¬G.Adj x y) (b : c y = 0) :
    shift G c 0 y = 3 ∨ shift G c 0 y = 4 := by
  have a := F.loss_zero y
  simp only [loss, Rigidity.edge, m, root, e, color, b, ↓reduceIte] at a
  have b : (shift G c 0 y - 3) * (shift G c 0 y - 4) = 0 := by linarith
  rw [mul_eq_zero] at b
  omega

end ShortWord

end Conway99.Ternary
