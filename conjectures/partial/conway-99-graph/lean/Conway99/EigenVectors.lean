module

public import Conway99.TriangleGram

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def neighborSum (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℤ) (v : V) : ℤ :=
  ∑ w, G.adjMatrix ℤ v w * b w

def IsEigenvector (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℤ) : Prop :=
  ∀ v, neighborSum G b v = -4 * b v

omit [Fintype V] [DecidableEq V] in
theorem adj_comm_int (v w : V) : G.adjMatrix ℤ v w = G.adjMatrix ℤ w v := by
  simp only [SimpleGraph.adjMatrix_apply, G.adj_comm v w]

omit [DecidableEq V] in
theorem neighborSum_nonneg {b : V → ℤ} (hb : ∀ v, 0 ≤ b v) (v : V) : 0 ≤ neighborSum G b v := by
  refine Finset.sum_nonneg fun w _ => mul_nonneg ?_ (hb w)
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

theorem sum_neighborSum (hG : IsConway99 G) (b : V → ℤ) :
    ∑ v, neighborSum G b v = 14 * ∑ v, b v := by
  unfold neighborSum
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun v _ => adj_comm_int v w, sum_adj hG]

omit [DecidableEq V] in
theorem sum_mul_neighborSum (b c : V → ℤ) :
    ∑ v, b v * neighborSum G c v = ∑ v, neighborSum G b v * c v := by
  unfold neighborSum
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  rw [adj_comm_int w v]
  ring

theorem neighborSum_neighborSum (hG : IsConway99 G) (b : V → ℤ) (v : V) :
    neighborSum G (neighborSum G b) v = 12 * b v + 2 * ∑ w, b w - neighborSum G b v := by
  have h1 : neighborSum G (neighborSum G b) v =
      ∑ w, (∑ x, G.adjMatrix ℤ v x * G.adjMatrix ℤ x w) * b w := by
    unfold neighborSum
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  simp only [adjMatrix_int_sq hG, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  simp [neighborSum]

theorem sum_neighborSum_sq (hG : IsConway99 G) (b : V → ℤ) :
    ∑ v, neighborSum G b v ^ 2 =
      12 * ∑ v, b v ^ 2 + 2 * (∑ v, b v) ^ 2 - ∑ v, b v * neighborSum G b v := by
  have h1 : ∑ v, neighborSum G b v ^ 2 = ∑ v, b v * neighborSum G (neighborSum G b) v := by
    rw [sum_mul_neighborSum]
    exact Finset.sum_congr rfl fun v _ => sq _
  rw [h1, Finset.sum_congr rfl fun v _ => by rw [neighborSum_neighborSum hG]]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  have h2 : ∑ v, b v * (12 * b v) = 12 * ∑ v, b v ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h2]
  ring

omit [DecidableEq V] in
theorem IsEigenvector.neg {b : V → ℤ} (h : IsEigenvector G b) : IsEigenvector G (-b) := by
  intro v
  have h1 := h v
  unfold neighborSum at h1 ⊢
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, h1]

omit [DecidableEq V] in
theorem IsEigenvector.sub {b c : V → ℤ} (h : IsEigenvector G b) (h' : IsEigenvector G c) :
    IsEigenvector G (b - c) := by
  intro v
  have h1 := h v
  have h2 := h' v
  unfold neighborSum at h1 h2 ⊢
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2]

theorem IsEigenvector.sum_eq_zero (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b) :
    ∑ v, b v = 0 := by
  have h1 := sum_neighborSum hG b
  rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum] at h1
  linarith

def posPart (b : V → ℤ) (v : V) : ℤ := max (b v) 0

def negPart (b : V → ℤ) (v : V) : ℤ := max (-b v) 0

omit [Fintype V] [DecidableEq V] in
theorem part_cases (b : V → ℤ) (v : V) :
    (posPart b v = b v ∧ negPart b v = 0 ∧ 0 ≤ b v) ∨
      (posPart b v = 0 ∧ negPart b v = -b v ∧ b v ≤ 0) := by
  unfold posPart negPart
  rcases le_total 0 (b v) with h | h
  · exact Or.inl ⟨max_eq_left h, max_eq_right (by omega), h⟩
  · exact Or.inr ⟨max_eq_right h, max_eq_left (by omega), h⟩

omit [DecidableEq V] in
theorem IsEigenvector.neighborSum_negPart {b : V → ℤ} (h : IsEigenvector G b) (v : V) :
    neighborSum G (negPart b) v = neighborSum G (posPart b) v + 4 * b v := by
  have h1 := h v
  have h2 : neighborSum G b v = neighborSum G (posPart b) v - neighborSum G (negPart b) v := by
    unfold neighborSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases part_cases b w with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> rw [h3, h4] <;> ring
  linarith

omit [DecidableEq V] in
theorem IsEigenvector.four_mul_le {b : V → ℤ} (h : IsEigenvector G b) (v : V) :
    4 * posPart b v ≤ neighborSum G (negPart b) v := by
  have h1 := h.neighborSum_negPart v
  have h2 : 0 ≤ neighborSum G (posPart b) v :=
    neighborSum_nonneg (fun w => le_max_right _ _) v
  have h3 : 0 ≤ neighborSum G (negPart b) v :=
    neighborSum_nonneg (fun w => le_max_right _ _) v
  rcases part_cases b v with ⟨h4, -, -⟩ | ⟨h4, -, -⟩ <;> rw [h4] <;> linarith

theorem sq_gap {f p : ℤ} (hp : 0 ≤ p) (h : 4 * p ≤ f) : 0 ≤ (f - 4 * p) * (f + 4 * p - 1) := by
  rcases eq_or_lt_of_le h with h1 | h1
  · rw [← h1]
    simp
  · exact mul_nonneg (by omega) (by omega)

theorem IsEigenvector.defect_identity (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b) :
    ∑ v, (neighborSum G (negPart b) v - 4 * posPart b v) *
        (neighborSum G (negPart b) v + 4 * posPart b v - 1) +
      ∑ v, negPart b v * neighborSum G (negPart b) v =
      12 * ∑ v, negPart b v ^ 2 + 2 * (∑ v, posPart b v) ^ 2 - 16 * ∑ v, posPart b v ^ 2 -
        10 * ∑ v, posPart b v := by
  have hs : ∑ v, negPart b v = ∑ v, posPart b v := by
    have h1 := h.sum_eq_zero hG
    have h2 : ∑ v, b v = ∑ v, posPart b v - ∑ v, negPart b v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rcases part_cases b w with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> rw [h3, h4] <;> ring
    linarith
  have h1 := sum_neighborSum_sq hG (negPart b)
  have h2 := sum_neighborSum hG (negPart b)
  rw [hs] at h1 h2
  have h3 : ∑ v, (neighborSum G (negPart b) v - 4 * posPart b v) *
        (neighborSum G (negPart b) v + 4 * posPart b v - 1) =
      ∑ v, neighborSum G (negPart b) v ^ 2 - ∑ v, neighborSum G (negPart b) v -
        16 * ∑ v, posPart b v ^ 2 + 4 * ∑ v, posPart b v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h3, h1, h2]
  ring

omit [Fintype V] [DecidableEq V] in
theorem posPart_neg (b : V → ℤ) : posPart (-b) = negPart b := rfl

omit [Fintype V] [DecidableEq V] in
theorem negPart_neg (b : V → ℤ) : negPart (-b) = posPart b := by
  funext v
  simp [negPart, posPart]

theorem IsEigenvector.half_bound (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b) :
    16 * ∑ v, posPart b v ^ 2 + 10 * ∑ v, posPart b v ≤
      12 * ∑ v, negPart b v ^ 2 + 2 * (∑ v, posPart b v) ^ 2 := by
  have h1 := h.defect_identity hG
  have h2 : 0 ≤ ∑ v, (neighborSum G (negPart b) v - 4 * posPart b v) *
      (neighborSum G (negPart b) v + 4 * posPart b v - 1) :=
    Finset.sum_nonneg fun v _ => sq_gap (le_max_right _ _) (h.four_mul_le v)
  have h3 : 0 ≤ ∑ v, negPart b v * neighborSum G (negPart b) v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (le_max_right _ _)
      (neighborSum_nonneg (fun w => le_max_right _ _) v)
  linarith

theorem IsEigenvector.sum_parts (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b) :
    ∑ v, negPart b v = ∑ v, posPart b v := by
  have h1 := h.sum_eq_zero hG
  have h2 : ∑ v, b v = ∑ v, posPart b v - ∑ v, negPart b v := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases part_cases b w with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> rw [h3, h4] <;> ring
  linarith

omit [DecidableEq V] in
theorem sum_sq_parts (b : V → ℤ) :
    ∑ v, b v ^ 2 = ∑ v, posPart b v ^ 2 + ∑ v, negPart b v ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases part_cases b w with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> rw [h3, h4] <;> ring

omit [DecidableEq V] in
theorem sum_abs_defect (b : V → ℤ) :
    ∑ v, b v ^ 2 - (∑ v, posPart b v + ∑ v, negPart b v) = ∑ v, |b v| * (|b v| - 1) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases part_cases b w with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
  · rw [h3, h4, abs_of_nonneg h5]
    ring
  · rw [h3, h4, abs_of_nonpos h5]
    ring

theorem abs_defect_nonneg (n : ℤ) : 0 ≤ |n| * (|n| - 1) := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · exact mul_nonneg (abs_nonneg n) (by have := Int.one_le_abs h; omega)

theorem IsEigenvector.seven_le (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b)
    (hb : b ≠ 0) : 7 ≤ ∑ v, posPart b v := by
  have h1 := h.half_bound hG
  have h2 := h.neg.half_bound hG
  have h3 := h.sum_parts hG
  rw [posPart_neg, negPart_neg, h3] at h2
  have h4 := sum_abs_defect b
  have h5 : 0 ≤ ∑ v, |b v| * (|b v| - 1) := Finset.sum_nonneg fun v _ => abs_defect_nonneg _
  have h6 := sum_sq_parts b
  have h7 : 0 < ∑ v, b v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hb
    exact Finset.sum_pos' (fun w _ => sq_nonneg _)
      ⟨v, Finset.mem_univ v, by have : b v ≠ 0 := hv; positivity⟩
  have h8 : 0 ≤ ∑ v, posPart b v := Finset.sum_nonneg fun v _ => le_max_right _ _
  rw [h3] at h4
  set s := ∑ v, posPart b v
  by_contra hcon
  push Not at hcon
  interval_cases s <;> omega

theorem IsEigenvector.fourteen_le (hG : IsConway99 G) {b : V → ℤ} (h : IsEigenvector G b)
    (hb : b ≠ 0) : 14 ≤ ∑ v, b v ^ 2 := by
  have h1 := h.seven_le hG hb
  have h2 := h.sum_parts hG
  have h4 := sum_abs_defect b
  have h5 : 0 ≤ ∑ v, |b v| * (|b v| - 1) := Finset.sum_nonneg fun v _ => abs_defect_nonneg _
  linarith

theorem eq_three_mul_of_norm_lt (hG : IsConway99 G) {z : V → ℤ} (h : IsEigenvector G z)
    (hmod : ∀ u v, (3 : ℤ) ∣ z u - z v) (hz : ∑ v, z v ^ 2 < 198) :
    ∃ b : V → ℤ, ∀ v, z v = 3 * b v := by
  by_cases h3 : ∀ v, (3 : ℤ) ∣ z v
  · choose b hb using h3
    exact ⟨b, hb⟩
  · exfalso
    push Not at h3
    obtain ⟨u, hu⟩ := h3
    have hsum := h.sum_eq_zero hG
    have hcard : ∑ _v : V, (2 : ℤ) = 198 := by
      rw [Finset.sum_const, Finset.card_univ, hG.card_eq]
      norm_num
    have key : ∀ r : ℤ, (r = 1 ∨ r = -1) → (3 : ℤ) ∣ z u - r → 198 ≤ ∑ v, z v ^ 2 := by
      intro r hr hur
      have h1 : 0 ≤ ∑ v, (z v - r) * (z v + 2 * r) := by
        refine Finset.sum_nonneg fun v _ => ?_
        obtain ⟨w, hw⟩ : (3 : ℤ) ∣ z v - r := by
          have := dvd_sub hur (hmod u v)
          have e : z u - r - (z u - z v) = z v - r := by ring
          rwa [e] at this
        have e : z v = r + 3 * w := by linarith
        rw [e]
        rcases hr with rfl | rfl <;> rcases lt_trichotomy w 0 with hw0 | hw0 | hw0 <;>
          first
          | (subst hw0; simp)
          | nlinarith
      have h2 : ∑ v, (z v - r) * (z v + 2 * r) =
          ∑ v, z v ^ 2 + r * ∑ v, z v - r ^ 2 * ∑ _v : V, (2 : ℤ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h2, hsum, hcard] at h1
      rcases hr with rfl | rfl <;> linarith
    have hcase : (3 : ℤ) ∣ z u - 1 ∨ (3 : ℤ) ∣ z u - (-1) := by omega
    rcases hcase with hc | hc
    · linarith [key 1 (Or.inl rfl) hc]
    · linarith [key (-1) (Or.inr rfl) hc]

theorem norm_ge_of_congruent (hG : IsConway99 G) {z : V → ℤ} (h : IsEigenvector G z)
    (hz : z ≠ 0) (hmod : ∀ u v, (3 : ℤ) ∣ z u - z v) : 126 ≤ ∑ v, z v ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := eq_three_mul_of_norm_lt hG h hmod (by omega)
  have hbe : IsEigenvector G b := by
    intro v
    have h1 := h v
    have h2 : neighborSum G z v = 3 * neighborSum G b v := by
      unfold neighborSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hb w]; ring
    rw [h2, hb v] at h1
    linarith
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hz (funext fun v => by rw [hb v]; simp)
  have h1 := hbe.fourteen_le hG hb0
  have h2 : ∑ v, z v ^ 2 = 9 * ∑ v, b v ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hb v]; ring
  linarith

end Conway99
