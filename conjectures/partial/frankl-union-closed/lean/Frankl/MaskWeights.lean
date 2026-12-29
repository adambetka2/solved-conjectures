module

public import Frankl.LogSums

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

theorem cube_split {M : Type*} [AddCommMonoid M] (f : Finset α → M) (hx : x ∉ W) :
    (∑ A ∈ (insert x W).powerset, f A) =
      (∑ A ∈ W.powerset, f A) + ∑ A ∈ W.powerset, f (insert x A) := by
  have hn : ∀ A ∈ W.powerset, x ∉ A := fun _ h h' => hx (mem_powerset.mp h h')
  have hd : Disjoint W.powerset (W.powerset.image (insert x)) := by
    refine disjoint_left.mpr ?_
    intro A ha hb
    obtain ⟨B, -, rfl⟩ := mem_image.mp hb
    exact hn _ ha (mem_insert_self _ _)
  have hi : Set.InjOn (insert x) (↑W.powerset : Set (Finset α)) := by
    intro A ha B hb h
    simpa only [erase_insert (hn _ ha), erase_insert (hn _ hb)] using
      congrArg (fun L : Finset α => L.erase x) h
  rw [powerset_insert, sum_union hd, sum_image hi]

variable {p s : Finset α → ℝ}

structure Table (W : Finset α) (p s : Finset α → ℝ) : Prop where
  mass : ∀ B ⊆ W, 0 ≤ p B
  size : ∀ B ⊆ W, 0 ≤ s B
  support : ∀ B ⊆ W, 0 < p B → 0 < s B
  anti : ∀ B ⊆ W, ∀ A ⊆ B, s B ≤ s A

omit [DecidableEq α] in
theorem Table.restrict (h : Table W p s) (hB : B ⊆ W) : Table B p s :=
  ⟨fun _ h' => h.mass _ (h'.trans hB), fun _ h' => h.size _ (h'.trans hB),
    fun _ h' => h.support _ (h'.trans hB), fun _ h' => h.anti _ (h'.trans hB)⟩

theorem Table.upper (h : Table (insert x W) p s) :
    Table W (fun A => p (insert x A)) (fun A => s (insert x A)) :=
  ⟨fun _ h' => h.mass _ (insert_subset_insert _ h'),
   fun _ h' => h.size _ (insert_subset_insert _ h'),
   fun _ h' => h.support _ (insert_subset_insert _ h'),
   fun _ h' _ h'' => h.anti _ (insert_subset_insert _ h') _ (insert_subset_insert _ h'')⟩

omit [DecidableEq α] in
theorem Table.nonneg (h : Table W p s) : 0 ≤ ∑ A ∈ W.powerset, p A :=
  sum_nonneg fun _ ha => h.mass _ (mem_powerset.mp ha)

theorem Table.bound (h : Table W p s) (R : Finset α) :
    0 ≤ ∑ A ∈ (W ∩ R).powerset, s A :=
  sum_nonneg fun _ ha => h.size _ ((mem_powerset.mp ha).trans inter_subset_left)

theorem Table.pos (h : Table W p s) (R : Finset α) (hp : 0 < ∑ A ∈ W.powerset, p A) :
    0 < ∑ A ∈ (W ∩ R).powerset, s A := by
  obtain ⟨A, ha, hp'⟩ : ∃ A ∈ W.powerset, 0 < p A := by
    by_contra! h'
    exact hp.not_ge (sum_nonpos h')
  have hw := mem_powerset.mp ha
  have he := (h.support _ hw hp').trans_le (h.anti _ hw ∅ (empty_subset _))
  exact sum_pos' (fun _ hb => h.size _ ((mem_powerset.mp hb).trans inter_subset_left))
    ⟨∅, mem_powerset.mpr (empty_subset _), he⟩

theorem projection_step {P Q : ℝ} (h : Table (insert x W) p s)
    (hx : x ∉ W) (hP : P = ∑ A ∈ W.powerset, p A)
    (hQ : Q = ∑ A ∈ W.powerset, p (insert x A)) (R : Finset α) :
    P * log (∑ A ∈ (W ∩ R).powerset, s A) +
      Q * log (∑ A ∈ (W ∩ R).powerset, s (insert x A)) +
      (if x ∈ R then splitCost P Q else 0) ≤
    (P+Q) * log (∑ A ∈ (insert x W ∩ R).powerset, s A) := by
  have h₀ := h.restrict (subset_insert x W)
  have h₁ := h.upper
  subst P Q
  by_cases hr : x ∈ R
  · rw [ite_eq_left hr, insert_inter_of_mem hr, cube_split s
      (show x ∉ W ∩ R from fun h => hx (mem_inter.mp h).1)]
    exact split_log h₀.nonneg h₁.nonneg (h₀.bound R) (h₁.bound R) (h₀.pos R) (h₁.pos R)
  · rw [ite_eq_right hr, insert_inter_of_notMem hr, add_zero, add_mul]
    apply add_le_add le_rfl
    rcases h₁.nonneg.eq_or_lt with he | hp
    · simp [← he]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply log_le_log (h₁.pos R hp)
    apply sum_le_sum
    intro A ha
    exact h.anti _ (insert_subset_insert _ ((mem_powerset.mp ha).trans inter_subset_left))
      _ (subset_insert x A)

theorem splitCost_nonneg {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ splitCost P Q := by
  have hp := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  rcases le_total Q P with h | h
  · exact (mul_nonneg (by positivity) hp).trans (split_lower hQ h)
  · have hh : splitCost P Q = splitCost Q P := by unfold splitCost; rw [add_comm P Q]; ring
    rw [hh]
    exact (mul_nonneg (by positivity) hp).trans (split_lower hP h)

theorem weighted_projection_rate (G : Finset (Finset α)) (h : Table W p s) (a : ℝ)
    (hc : ∀ i ∈ W, a ≤ (degree G i : ℝ)) :
    a * (((∑ B ∈ W.powerset, p B) * log (∑ B ∈ W.powerset, p B)) -
      ∑ B ∈ W.powerset, p B * log (p B)) +
      G.card * (∑ B ∈ W.powerset, p B * log (s B)) ≤
      (∑ B ∈ W.powerset, p B) *
        ∑ R ∈ G, log (∑ B ∈ (W ∩ R).powerset, s B) := by
  induction W using Finset.induction generalizing p s with
  | empty =>
    simp only [powerset_empty, sum_singleton, empty_inter, sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  | insert x W hx ih =>
    let P := ∑ B ∈ W.powerset, p B
    let Q := ∑ B ∈ W.powerset, p (insert x B)
    have hcov : ∀ i ∈ W, a ≤ (degree G i : ℝ) :=
      fun i hi => hc _ (mem_insert_of_mem hi)
    have h₀ := h.restrict (subset_insert x W)
    have h₁ := h.upper
    have low := ih h₀ hcov
    have high := ih h₁ hcov
    have hp := hc x (mem_insert_self _ _)
    have he := mul_le_mul_of_nonneg_right hp (splitCost_nonneg h₀.nonneg h₁.nonneg)
    have ht := sum_le_sum (s := G) fun R _ =>
      projection_step (P := P) (Q := Q) h hx rfl rfl R
    have hb : (∑ R ∈ G, if x ∈ R then splitCost P Q else 0) =
        (degree G x : ℝ) * splitCost P Q := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, degree]
    rw [sum_add_distrib, sum_add_distrib, hb, ← mul_sum, ← mul_sum, ← mul_sum] at ht
    simp only [cube_split _ hx]
    dsimp [P, Q, splitCost] at ht he
    linarith only [low, high, he, ht]

theorem weighted_projection (G : Finset (Finset α)) (h : Table W p s)
    (hc : ∀ i ∈ W, G.card ≤ 2 * degree G i) :
    G.card * (((∑ B ∈ W.powerset, p B) * log (∑ B ∈ W.powerset, p B)) +
      ∑ B ∈ W.powerset, p B * (2 * log (s B) - log (p B))) ≤
      2 * (∑ B ∈ W.powerset, p B) *
        ∑ R ∈ G, log (∑ B ∈ (W ∩ R).powerset, s B) := by
  have hr : ∀ i ∈ W, (G.card : ℝ) / 2 ≤ (degree G i : ℝ) := by
    intro i hi
    have hh : (G.card : ℝ) ≤ 2 * (degree G i : ℝ) := by exact_mod_cast hc i hi
    linarith
  have he := weighted_projection_rate G h _ hr
  simp_rw [mul_sub, sum_sub_distrib, mul_left_comm (p _) 2, ← mul_sum]
  linarith only [he]

end Frankl
