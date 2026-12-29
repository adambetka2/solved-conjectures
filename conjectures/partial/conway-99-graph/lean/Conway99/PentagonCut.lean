module

public import Conway99.StarWeight

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def traffic (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℤ) :=
  ∑ y, f y * (G.adjMatrix ℤ *ᵥ g) y

def amount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (L : Face G) :=
  ∑ y ∈ L.val, f y

omit [DecidableEq V] in
lemma traffic_symm (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℤ) :
    traffic G f g = traffic G g f := by
  rw [traffic, symmetric_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma traffic_lines (h : G.IsSRGWith 99 14 1 2) {c : V → ZMod 3}
    (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
    {f g : V → ℤ} (u : ∀ x, f x ≠ 0 → c x = 0) (v : ∀ x, g x ≠ 0 → c x = 0)
    (d : ∀ x, f x * g x = 0) :
    traffic G f g = ∑ L ∈ lines G c 0, amount G f L * amount G g L := by
  have b (x y : V) :
      f x * (G.adjMatrix ℤ x y * g y) = ∑ L ∈ lines G c 0,
        (if x ∈ L.val then f x else 0) * (if y ∈ L.val then g y else 0) := by
    by_cases a : x = y
    · subst y
      simp [_root_.SimpleGraph.adjMatrix_apply, d]
    by_cases l : f x = 0
    · simp [l]
    by_cases r : g y = 0
    · simp [r]
    have w : ∑ L ∈ lines G c 0, singleTriangle L.val x y = Rigidity.edge G x y := by
      rw [← faces_cover h]
      apply sum_subset (subset_univ _)
      intro L _ q
      by_contra e
      simp only [singleTriangle, ne_eq, a, not_false_eq_true, and_true] at e
      have m : x ∈ L.val ∧ y ∈ L.val := by
        by_contra z
        simp [z] at e
      exact q (equal_line p m.1 m.2 a (u x l) (v y r))
    rw [show G.adjMatrix ℤ x y = Rigidity.edge G x y from rfl, ← w, sum_mul, mul_sum]
    refine sum_congr rfl fun L _ => ?_
    simp only [singleTriangle, ne_eq, a, not_false_eq_true, and_true, ite_and, ite_mul, mul_ite,
      zero_mul, mul_zero, one_mul]
    by_cases q : x ∈ L.val <;> simp [q]
  simp only [traffic, Matrix.mulVec_apply, Matrix.row_apply, dotProduct, mul_sum, b]
  simp_rw [sum_comm (t := lines G c 0)]
  refine sum_congr rfl fun L _ => ?_
  simp only [← mul_sum, ← sum_mul, ← sum_filter,
    show univ.filter (fun y => y ∈ L.val) = L.val by ext; simp, amount]

lemma five_product {r a b l y : ℤ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hy : 0 ≤ y) (total : r+a+y+l+b ≤ 3) :
    r*a + a*y + y*l + l*b + b*r ≤ 2 := by
  have bound {u v : ℤ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (sum : u+v ≤ 3) : u*v ≤ 2 := by
    nlinarith [consecutive (u-1)]
  rcases le_total l y with e | e
  · nlinarith [bound hr (show 0 ≤ a+b+l+y by omega) (by omega),
      bound (show 0 ≤ a+b+l by omega) (show 0 ≤ r+y by omega) (by omega)]
  · nlinarith [bound (show 0 ≤ b+a+y by omega) (show 0 ≤ r+l by omega) (by omega)]

theorem pentagon_cut (h : G.IsSRGWith 99 14 1 2) {c : V → ZMod 3}
    (p : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → G.Adj y z → c x + c y + c z = 0)
    {r a b l y : V → ℤ}
    (m : ∀ z, 0 ≤ r z ∧ 0 ≤ a z ∧ 0 ≤ b z ∧ 0 ≤ l z ∧ 0 ≤ y z ∧
      r z + a z + y z + l z + b z = color c 0 z) :
    traffic G r a + traffic G a y + traffic G y l + traffic G l b + traffic G b r ≤
      2 * (lines G c 0).card := by
  have t (z : V) : color c 0 z ≤ 1 := by unfold color; split <;> norm_num
  have u {f g : V → ℤ} (q : ∀ z, 0 ≤ f z ∧ 0 ≤ g z ∧ f z + g z ≤ color c 0 z) :
      traffic G f g = ∑ L ∈ lines G c 0, amount G f L * amount G g L := by
    apply traffic_lines h p
    · intro z fz
      by_contra nz
      have a := q z
      simp only [color, nz, ↓reduceIte] at a
      omega
    · intro z gz
      by_contra nz
      have a := q z
      simp only [color, nz, ↓reduceIte] at a
      omega
    · intro z
      have := q z
      have := t z
      rw [mul_eq_zero]
      omega
  rw [u (f := r) (g := a) (fun z => by have := m z; omega),
    u (f := a) (g := y) (fun z => by have := m z; omega),
    u (f := y) (g := l) (fun z => by have := m z; omega),
    u (f := l) (g := b) (fun z => by have := m z; omega),
    u (f := b) (g := r) (fun z => by have := m z; omega)]
  simp only [← sum_add_distrib]
  have z : 2 * ((lines G c 0).card : ℤ) = ∑ _L ∈ lines G c 0, (2 : ℤ) := by
    simp [mul_comm]
  rw [z]
  refine sum_le_sum fun L _ => five_product ?_ ?_ ?_ ?_ ?_ ?_
  · exact sum_nonneg fun z _ => (m z).1
  · exact sum_nonneg fun z _ => (m z).2.1
  · exact sum_nonneg fun z _ => (m z).2.2.1
  · exact sum_nonneg fun z _ => (m z).2.2.2.1
  · exact sum_nonneg fun z _ => (m z).2.2.2.2.1
  unfold amount
  simp only [← sum_add_distrib]
  have a := sum_le_sum (s := L.val) fun z _ => t z
  simp only [sum_const, (triangle_face L).card_eq, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at a
  simpa only [fun z => (m z).2.2.2.2.2] using a

end Conway99.Ternary
