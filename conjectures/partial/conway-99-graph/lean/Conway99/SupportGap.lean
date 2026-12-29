module

public import Conway99.StarCut

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {c : V → ZMod 3} {x y : V}
  (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
  (h : G.IsSRGWith 99 14 1 2) (m : c x = 0) (a : ∀ y, G.Adj x y → c y = 0)
include p h m a

lemma star_sizes {i : ZMod 3} (n : i ≠ 0) :
    size c 0 + 2 * size c i = 99 ∧ 3 ∣ size c i ∧
    3 * square G c i = 7 * deviation G c i := by
  obtain ⟨j,k,hj,hk,jk,e⟩ := other_colors 0
  have b := equal_size p h m a n hj.symm
  have d := equal_size p h m a n hk.symm
  have t := size_total h c
  rw [e] at t
  have f : ∃ t, i ≠ t ∧ (0 : ZMod 3) ≠ t := by
    by_cases r : i = j
    · exact ⟨k,r.symm ▸ jk,hk⟩
    exact ⟨j,r,hj⟩
  obtain ⟨l,il,nl⟩ := f
  have u := second_moment p h n il nl
  rw [← equal_size p h m a n nl.symm, sub_self, mul_zero, add_zero] at u
  have := deviation_eq G c i
  omega

lemma frequency_sum {i : ZMod 3} (n : i ≠ 0) :
    2 * size c i = ((univ.filter fun y => c y ≠ 0).card : ℤ) := by
  have b := (star_sizes p h m a n).1
  have u := univ.card_filter_add_card_filter_not (fun y => c y = 0)
  rw [card_univ, h.card] at u
  rw [color_card] at b
  change (univ.filter fun y => c y = 0).card + (univ.filter fun y => c y ≠ 0).card = 99 at u
  omega

theorem supported_weight (non : c ≠ 0) :
    54 ≤ (univ.filter fun y => c y ≠ 0).card := by
  have t := star_weight p h m a non
  have b (i : ZMod 3) (n : i ≠ 0) := star_sizes p h m a n
  by_contra! e
  have u := frequency_sum p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have := b 1 one_ne_zero
  have q : ShortWord G x c := ⟨h,m,a,p,by omega, fun i n => by have := b i n; omega⟩
  exact q.impossible

theorem weight_six : 6 ∣ (univ.filter fun y => c y ≠ 0).card := by
  have t := star_sizes p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have u := frequency_sum p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)
  omega

omit m in
lemma outer_shift (e : y ∈ Diagonal.across G x) (t : c y = 0) : 1 ≤ shift G c 0 y := by
  have b : Diagonal.common G y x ∪ Diagonal.tips G y x ⊆
      (G.neighborFinset y).filter (fun z => c z = 0) := by
    intro z hz
    rcases mem_union.mp hz with j|j
    · obtain ⟨yz,xz⟩ := Diagonal.mem_common.mp j
      exact mem_filter.mpr ⟨by simpa using yz,a z xz⟩
    obtain ⟨yz,w,k,zw⟩ := Diagonal.mem_tips.mp j
    obtain ⟨yw,xw⟩ := Diagonal.mem_common.mp k
    exact mem_filter.mpr ⟨by simpa using yz, by simpa [t,a w xw] using p yz yw zw⟩
  have d : Disjoint (Diagonal.common G y x) (Diagonal.tips G y x) :=
    disjoint_left.mpr fun _ j v => Diagonal.tip_private h (Diagonal.reverse e) v
      (Diagonal.mem_common.mp j).2
  have q := card_le_card b
  rw [card_union_of_disjoint d, Diagonal.two h (Diagonal.reverse e),
    Diagonal.tips_card h (Diagonal.reverse e)] at q
  have u := internal p h 0 t
  rw [G.adjMatrix_mulVec_apply] at u
  simp only [color, sum_boole] at u
  omega

lemma many_zero_lines : 2 * size c 0 - 24 ≤ deviation G c 0 := by
  have s := ShortWord.center_degree p h m a
  have b := residual_difference p h 0 1 x
  have u := (star_sizes p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)).1
  have v : residual G c 1 x = 0 := by
    rw [residual, G.adjMatrix_mulVec_apply, sum_eq_zero
      (fun y k => shift_else (show c y ≠ 1 by rw [a y (by simpa using k)]; exact zero_ne_one)),
      shift_else (show c x ≠ 1 by rw [m]; exact zero_ne_one)]
    norm_num
  rw [v, residual, s] at b
  change 3 * ((∑ y, Rigidity.edge G x y * shift G c 0 y) - 3 * 6 - 0) = _ at b
  have z (y : V) : color c 0 y + Rigidity.edge G x y * shift G c 0 y -
      Rigidity.edge G x y + 5 * ShortWord.root x y ≤ shift G c 0 y := by
    by_cases q : x = y
    · subst y
      simp [color,m,s,Rigidity.edge,ShortWord.root]
    by_cases r : G.Adj x y
    · simp [color, a y r, Rigidity.edge, ShortWord.root, q, r]
    by_cases t : c y = 0
    · simpa [color, t, Rigidity.edge, ShortWord.root, q, r] using
        outer_shift p h a (Diagonal.mem_across.mpr ⟨q,r⟩) t
    simp [color,t,shift_else t,Rigidity.edge,ShortWord.root,q,r]
  have w := sum_le_sum (s := univ) fun y _ => z y
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, Rigidity.degree h, ShortWord.root_sum] at w
  unfold size deviation at *
  linarith

theorem upper_weight : (univ.filter fun y => c y ≠ 0).card ≤ 66 := by
  have t := star_sizes p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have f := frequency_sum p h m a (one_ne_zero : (1 : ZMod 3) ≠ 0)
  have q := first_moment p h 0 1
  have e := many_zero_lines p h m a
  have b (z : V) : 5 * shift G c 1 z - 6 * color c 1 z ≤ shift G c 1 z ^ 2 := by
    by_cases k : c z = 1
    · simp only [color,k,↓reduceIte]
      linarith only [consecutive (shift G c 1 z - 2)]
    simp [color,k,shift_else k]
  have w := sum_le_sum (s := univ) fun z _ => b z
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← deviation, ← size, ← square] at w
  omega

end Conway99.Ternary
