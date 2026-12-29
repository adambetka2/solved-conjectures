module

public import Conway99.FaceWeights
public import Conway99.TrianglePacking

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : V → ZMod 3}

def color (c : V → ZMod 3) (i : ZMod 3) (x : V) : ℤ := if c x = i then 1 else 0

def lines (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3) (i : ZMod 3) :=
  univ.filter fun L : Face G => L.val.image c = {i}

def shift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (x : V) : ℤ :=
  (∑ L ∈ lines G c i, Rigidity.mark L.val x) - color c i x

def size (c : V → ZMod 3) (i : ZMod 3) : ℤ := ∑ x, color c i x

def deviation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) : ℤ := ∑ x, shift G c i x

def square (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) : ℤ := ∑ x, shift G c i x ^ 2

omit [DecidableEq V] in
lemma size_total (h : G.IsSRGWith 99 14 1 2) (c : V → ZMod 3) : ∑ i, size c i = 99 := by
  unfold size color
  rw [sum_comm]
  simp [h.card]

lemma deviation_eq (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) :
    deviation G c i = 3 * (lines G c i).card - size c i := by
  unfold deviation shift size
  rw [sum_sub_distrib, sum_comm]
  simp [Rigidity.mark_sum, fun L : Face G => (triangle_face L).card_eq, mul_comm]

lemma deviation_total (h : G.IsSRGWith 99 14 1 2) (c : V → ZMod 3) :
    ∑ i, deviation G c i =
      3 * ((G.cliqueFinset 3).filter fun L => (L.image c).card = 1).card - 99 := by
  have count (L : Face G) :
      ∑ i : ZMod 3, (if L.val.image c = {i} then (1:ℤ) else 0) =
        if (L.val.image c).card = 1 then 1 else 0 := by
    split
    · rename_i e
      obtain ⟨j, hj⟩ := card_eq_one.mp e
      simp [hj]
    · rename_i e
      exact sum_eq_zero fun i _ => ite_eq_right (fun k => e (card_eq_one.mpr ⟨i, k⟩))
  have a : ∑ i, ((lines G c i).card : ℤ) =
      ((G.cliqueFinset 3).filter fun L => (L.image c).card = 1).card := by
    simp only [lines, ← sum_boole]
    rw [sum_comm]
    simp_rw [count]
    exact (sum_subtype (G.cliqueFinset 3) (fun _ => Iff.rfl)
      (fun L => if (L.image c).card = 1 then (1:ℤ) else 0)).symm
  simp only [deviation_eq, sum_sub_distrib, ← mul_sum, a, size_total h]

lemma at_line {i : ZMod 3} {L : Face G} (m : L ∈ lines G c i)
    {x : V} (hx : x ∈ L.val) : c x = i := by
  have b := mem_image_of_mem c hx
  rw [(mem_filter.mp m).2, mem_singleton] at b
  exact b

lemma shift_else {i : ZMod 3} {x : V} (hx : c x ≠ i) : shift G c i x = 0 := by
  have b : ∑ L ∈ lines G c i, Rigidity.mark L.val x = 0 :=
    sum_eq_zero fun _ m => ite_eq_right fun e => hx (at_line m e)
  simp [shift, color, b, hx]

lemma shift_lower (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (x : V) : -1 ≤ shift G c i x := by
  have b : 0 ≤ ∑ L ∈ lines G c i, Rigidity.mark L.val x :=
    sum_nonneg fun _ _ => by unfold Rigidity.mark; split <;> norm_num
  unfold shift color
  split <;> omega

lemma shift_count (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : V → ZMod 3)
    (i : ZMod 3) (x : V) :
    (((lines G c i).filter fun L => x ∈ L.val).card : ℤ) =
      shift G c i x + color c i x := by
  simp [shift, Rigidity.mark]

lemma star (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ L : Face G, Rigidity.mark L.val x = 7 := by
  have a (L : Face G) : ∑ y, singleTriangle L.val x y = 2 * Rigidity.mark L.val x := by
    by_cases m : x ∈ L.val
    · have e : univ.filter (fun y => x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y) = L.val.erase x := by
        ext y
        simp [m, ne_comm, and_comm]
      unfold singleTriangle
      rw [← sum_filter, e, sum_const, card_erase_of_mem m, (triangle_face L).card_eq]
      simp [Rigidity.mark, m]
    simp [singleTriangle, Rigidity.mark, m]
  have e := Rigidity.degree h x
  simp_rw [← faces_cover h] at e
  rw [sum_comm] at e
  simp only [a, ← mul_sum] at e
  omega

variable (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
include p

lemma equal_line {L : Face G} {x y : V} {i : ZMod 3}
    (hx : x ∈ L.val) (hy : y ∈ L.val) (n : x ≠ y)
    (a : c x = i) (b : c y = i) : L ∈ lines G c i := by
  obtain ⟨z, xz, yz, e⟩ := Diagonal.line_triple (triangle_face L) hx hy n
  have t := p ((triangle_face L).isClique hx hy n) xz yz
  rw [a, b] at t
  have k : i + i + i = 0 := by
    rw [show i + i + i = (3 : ZMod 3) * i by ring, show (3 : ZMod 3) = 0 by decide, zero_mul]
  have d := add_left_cancel (t.trans k.symm)
  simp [lines, e, a, b, d]

lemma distinct_line {L : Face G} (n : ∀ i, L ∉ lines G c i) :
    Set.InjOn c ↑L.val := by
  intro x hx y hy e
  by_contra a
  exact n (c x) (equal_line p hx hy a rfl e.symm)

lemma color_sum (L : Face G) (i j : ZMod 3) :
    (∑ x ∈ L.val, color c i x) - (∑ x ∈ L.val, color c j x) =
    (if L ∈ lines G c i then 3 else 0) - (if L ∈ lines G c j then 3 else 0) := by
  by_cases a : ∃ k, L ∈ lines G c k
  · obtain ⟨k, hk⟩ := a
    have e (b : ZMod 3) : ∑ x ∈ L.val, color c b x =
        if L ∈ lines G c b then 3 else 0 := by
      have u : L ∈ lines G c b ↔ k = b := by simp [lines, (mem_filter.mp hk).2]
      simp only [color, u]
      rw [sum_congr rfl (g := fun _ => if k = b then (1:ℤ) else 0)
        fun x hx => by rw [at_line hk hx]]
      split <;> simp [(triangle_face L).card_eq]
    rw [e, e]
  push Not at a
  have inj := distinct_line p a
  have im : L.val.image c = univ :=
    (card_eq_iff_eq_univ _).mp (by rw [card_image_of_injOn inj, (triangle_face L).card_eq,
      ZMod.card])
  have e (b : ZMod 3) : ∑ x ∈ L.val, color c b x = 1 := by
    unfold color
    rw [← sum_image inj (f := fun z => if z = b then (1:ℤ) else 0), im]
    simp
  simp [e, a]

omit p in
lemma local_sum (L : Face G) (x : V) (f : V → ℤ) :
    ∑ y, singleTriangle L.val x y * f y =
      Rigidity.mark L.val x * ((∑ y ∈ L.val, f y) - f x) := by
  by_cases m : x ∈ L.val
  · have e : univ.filter (fun y => x ∈ L.val ∧ y ∈ L.val ∧ x ≠ y) = L.val.erase x := by
      ext y
      simp [m, ne_comm, and_comm]
    simp only [singleTriangle, ite_mul, one_mul, zero_mul, ← sum_filter, e]
    rw [show Rigidity.mark L.val x = 1 by simp [Rigidity.mark, m], one_mul]
    exact eq_sub_of_add_eq (sum_erase_add _ _ m)
  simp [singleTriangle, Rigidity.mark, m]

lemma neighbor_difference (h : G.IsSRGWith 99 14 1 2) (i j : ZMod 3) (x : V) :
    (G.adjMatrix ℤ *ᵥ color c i) x - (G.adjMatrix ℤ *ᵥ color c j) x =
      3 * (shift G c i x - shift G c j x) - 4 * (color c i x - color c j x) := by
  have eq (b : ZMod 3) : (G.adjMatrix ℤ *ᵥ color c b) x =
      ∑ L : Face G, Rigidity.mark L.val x * ((∑ y ∈ L.val, color c b y) - color c b x) := by
    simp only [← local_sum, Matrix.mulVec_apply, dotProduct, row_apply]
    rw [sum_comm]
    simp only [← sum_mul, faces_cover h, Rigidity.edge, _root_.SimpleGraph.adjMatrix_apply]
  rw [eq, eq, ← sum_sub_distrib]
  have step (L : Face G) :
      Rigidity.mark L.val x * ((∑ y ∈ L.val, color c i y) - color c i x) -
        Rigidity.mark L.val x * ((∑ y ∈ L.val, color c j y) - color c j x) =
      3 * (if L ∈ lines G c i then Rigidity.mark L.val x else 0) -
        3 * (if L ∈ lines G c j then Rigidity.mark L.val x else 0) -
        Rigidity.mark L.val x * (color c i x - color c j x) := by
    have a := congrArg (Rigidity.mark L.val x * ·) (color_sum p L i j)
    simp only [mul_sub, mul_ite, mul_zero] at a
    simp only [mul_sub, mul_ite, mul_zero, mul_comm _ (3:ℤ)] at *
    linarith
  simp only [step, sum_sub_distrib, ← mul_sum, ← sum_mul, star h, ← sum_filter,
    filter_mem_eq_inter, univ_inter, shift]
  ring

end Conway99.Ternary
