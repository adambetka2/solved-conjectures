module

public import Conway99.KernelLoad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X : Matrix V V ℚ} {r : ℕ}

local notation "A" => G.adjMatrix ℚ

lemma kernel_off (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) {x y : V}
    (e : ¬G.Adj x y) : X x y = 0 := by
  by_cases n : x = y
  · exact n ▸ (edge_diagonal h p x).1
  exact p.1.2 n e

lemma kernel_row (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G) (x : V) :
    ∑ y, X x y = 0 := by
  rw [← (edge_diagonal h p x).2, G.neighborFinset_eq_filter, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with e
  · rfl
  exact kernel_off h p e

lemma signed_sum (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (u : ∀ x, #{y | X x y = 1} = r) (x : V) : ∑ y, X x y ^ 2 = 2 * r := by
  have t : ∑ y, (X x y ^ 2 + X x y) = ∑ y, if X x y = 1 then (2:ℚ) else 0 :=
    sum_congr rfl fun y _ => by rcases s x y with q|q|q <;> rw [q] <;> norm_num
  rw [sum_add_distrib, kernel_row h p, add_zero, ← sum_filter, sum_const, u, nsmul_eq_mul] at t
  linarith

lemma signed_even (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (u : ∀ x, #{y | X x y = 1} = r) : Even r := by
  let H : _root_.SimpleGraph V :=
    { Adj := fun x y => X x y = 1
      symm := ⟨fun x y e => (p.1.1.apply x y).trans e⟩
      loopless := ⟨fun x e => by
        rw [(edge_diagonal h p x).1] at e
        exact zero_ne_one e⟩ }
  have d : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (X x y = 1))
  have t := H.sum_degrees_eq_twice_card_edges
  have k (x : V) : H.degree x = r := by
    rw [← u x, ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [H]
  simp only [k, sum_const, card_univ, h.card, smul_eq_mul] at t
  rcases Nat.even_or_odd r with e|⟨a,e⟩
  · exact e
  omega

lemma signed_triangles (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1) :
    3 * ∑ x, ∑ y, X x y ^ 2 ≤ 2772 := by
  let T (x y z : V) : ℚ := A x y * A y z * A z x
  have q (x y : V) (e : G.Adj x y) : ∑ z, T x y z = 1 := by
    obtain ⟨w,a,b⟩ := Diagonal.triangle h e
    rw [sum_eq_single w]
    · simp [T, _root_.SimpleGraph.adjMatrix_apply, e, b, a.symm]
    · intro z _ n
      by_contra f
      have g : z ∈ Diagonal.common G x y := by
        rw [Diagonal.mem_common]
        constructor <;> by_contra k <;> apply f
        · have l : ¬G.Adj z x := fun m => k m.symm
          simp [T, _root_.SimpleGraph.adjMatrix_apply, l]
        · simp [T, _root_.SimpleGraph.adjMatrix_apply, k]
      rw [triangle_common h e a b, mem_singleton] at g
      exact n g
    simp
  have a : ∑ x, ∑ y, ∑ z, T x y z * X x y ^ 2 = ∑ x, ∑ y, X x y ^ 2 := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← sum_mul]
    by_cases e : G.Adj x y
    · rw [q x y e, one_mul]
    rw [kernel_off h p e]
    ring
  have b : ∑ x, ∑ y, ∑ z, T x y z * X y z ^ 2 = ∑ x, ∑ y, X x y ^ 2 := by
    rw [← a, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [T]; ring
  have c : ∑ x, ∑ y, ∑ z, T x y z * X z x ^ 2 = ∑ x, ∑ y, X x y ^ 2 := by
    rw [← b, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by simp only [T]; ring
  have m : ∑ x, ∑ y, ∑ z, T x y z * 2 = 2772 := by
    have f (x y : V) : ∑ z, T x y z * 2 = 2 * A x y := by
      rw [← sum_mul]
      by_cases e : G.Adj x y
      · rw [q x y e]
        simp [_root_.SimpleGraph.adjMatrix_apply, e]
      simp [T, _root_.SimpleGraph.adjMatrix_apply, e]
    have g (x : V) : ∑ y, 2 * A x y = 28 := by
      rw [← mul_sum]
      simp only [_root_.SimpleGraph.adjMatrix_apply]
      rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, G.card_neighborFinset_eq_degree,
        h.regular.degree_eq]
      norm_num
    simp_rw [f, g, sum_const, card_univ, h.card]
    norm_num
  have o : ∑ x, ∑ y, ∑ z, (T x y z * X x y ^ 2 + T x y z * X y z ^ 2 + T x y z * X z x ^ 2) ≤
      ∑ x, ∑ y, ∑ z, T x y z * 2 := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    by_cases e : G.Adj x y
    · by_cases f : G.Adj y z
      · by_cases g : G.Adj z x
        · have t := edge_triangle h p e g.symm f
          have v : T x y z = 1 := by simp [T, _root_.SimpleGraph.adjMatrix_apply, e, f, g]
          rw [v]
          rcases s x y with i|i|i <;> rcases s y z with j|j|j <;> rcases s z x with k|k|k <;>
            rw [i,j,k] at t ⊢ <;> first | (exfalso; norm_num at t; done) | norm_num
        simp [T, _root_.SimpleGraph.adjMatrix_apply, g]
      simp [T, _root_.SimpleGraph.adjMatrix_apply, f]
    simp [T, _root_.SimpleGraph.adjMatrix_apply, e]
  simp only [sum_add_distrib] at o
  rw [a,b,c,m] at o
  linarith

theorem signed_degrees (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (u : ∀ x, #{y | X x y = 1} = r) : r = 0 ∨ r = 2 ∨ r = 4 := by
  have t := signed_triangles h p s
  simp_rw [signed_sum h p s u, sum_const, card_univ, h.card, nsmul_eq_mul] at t
  have b : (r:ℚ) < 5 := by
    push_cast at t
    linarith
  have c : r < 5 := by exact_mod_cast b
  obtain ⟨a,e⟩ := signed_even h p u
  omega

theorem signed_cut (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (u : ∀ x, #{y | X x y = 1} = r) (S : Finset V)
    (c : ∀ x y, G.Adj x y → (X x y ≠ 0 ↔ (x ∈ S ↔ y ∉ S))) : X = 0 := by
  by_contra n
  let a : V → ℚ := fun x => if x ∈ S then 1 else 0
  have d (x : V) : ∑ y, X x y ^ 2 = ∑ y ∈ G.neighborFinset x, (a x + a y - 2 * (a x * a y)) := by
    rw [G.neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with e
    · have k := c x y e
      by_cases i : x ∈ S <;> by_cases j : y ∈ S <;> simp only [i,j,a,not_true,not_false_iff,
        iff_true,iff_false,ite_true,ite_false,ne_eq,not_not] at k ⊢ <;>
        rcases s x y with q|q|q <;> rw [q] at k ⊢ <;>
        first | (exfalso; norm_num at k; done) | norm_num
    rw [kernel_off h p e, zero_pow two_ne_zero]
  have b (x : V) : (A *ᵥ a) x = 2 * r + (14 - 4 * r) * a x := by
    have t := d x
    rw [signed_sum h p s u, sum_sub_distrib, sum_add_distrib, sum_const,
      G.card_neighborFinset_eq_degree, h.regular.degree_eq, ← mul_sum, ← mul_sum,
      nsmul_eq_mul, ← _root_.SimpleGraph.adjMatrix_mulVec_apply] at t
    push_cast at t
    by_cases i : x ∈ S <;> simp only [a,i,ite_true,ite_false] at t ⊢ <;> linarith
  have m (x : V) : (A *ᵥ (A *ᵥ a)) x = 28 * r + (14 - 4 * r) * (A *ᵥ a) x := by
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, sum_congr rfl fun y _ => b y, sum_add_distrib,
      sum_const, G.card_neighborFinset_eq_degree, h.regular.degree_eq, ← mul_sum,
      ← _root_.SimpleGraph.adjMatrix_mulVec_apply, nsmul_eq_mul]
    push_cast
    ring
  have w (x : V) : (A *ᵥ (A *ᵥ a)) x + (A *ᵥ a) x = 12 * a x + 2 * ∑ y, a y := by
    have t := congrArg (fun M : Matrix V V ℚ => (M *ᵥ a) x) (adjMatrix_sq_rat h)
    simp only [← mulVec_mulVec,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
    have j : (onesMatrix V *ᵥ a) x = ∑ y, a y := by simp [mulVec,dotProduct,onesMatrix]
    rw [j] at t
    linarith
  obtain ⟨x,y,i,j⟩ : ∃ x y, x ∈ S ∧ y ∉ S := by
    by_contra f
    push Not at f
    refine n (Matrix.ext fun x y => ?_)
    by_cases e : G.Adj x y
    · by_contra k
      have t := (c x y e).mp k
      by_cases i : x ∈ S
      · exact t.mp i (f x y i)
      exact i (t.mpr fun j => i (f y x j))
    exact kernel_off h p e
  have o := w x
  have q := w y
  rw [m, b] at o q
  simp only [a,i,j,ite_true,ite_false] at o q
  rcases signed_degrees h p s u with e|e|e <;> rw [e] at o q <;> push_cast at o q <;> linarith

end Conway99.Correspondence
