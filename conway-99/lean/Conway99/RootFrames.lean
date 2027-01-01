module

public import Conway99.RootPairs

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure RootFrame (G : SimpleGraph V) [DecidableRel G.Adj] (b : Fin 4 → V → ℤ) : Prop where
  root : ∀ i, IsRoot G (b i)
  orth : ∀ i j, i ≠ j → ∑ v, b i v * b j v = 0

def frameWeight (b : Fin 4 → V → ℤ) (v : V) : ℤ := ∑ i, b i v ^ 2

def frameFar (G : SimpleGraph V) [DecidableRel G.Adj] (b : Fin 4 → V → ℤ) (v : V) : ℤ :=
  ∑ i, farIndicator G (b i) v

namespace RootFrame

variable {b : Fin 4 → V → ℤ}

theorem far_zero (F : RootFrame G b) (hG : IsConway99 G) {i : Fin 4} {v : V}
    (h : farIndicator G (b i) v = 1) (j : Fin 4) : b j v = 0 := by
  by_cases hij : i = j
  · subst hij
    by_contra h1
    simp [farIndicator, h1] at h
  · have h1 := (root_pair_structure hG (F.root i) (F.root j) (F.orth i j hij)).1 v
    rw [h, one_mul] at h1
    exact pow_eq_zero_iff two_ne_zero |>.mp h1

theorem far_unique (F : RootFrame G b) (hG : IsConway99 G) {i : Fin 4} {v : V}
    (h : farIndicator G (b i) v = 1) (j : Fin 4) (hij : j ≠ i) : farIndicator G (b j) v = 0 := by
  have h1 := (root_pair_structure hG (F.root i) (F.root j) (F.orth i j hij.symm)).2.1 v
  rwa [h, one_mul] at h1

theorem far_sum (F : RootFrame G b) (hG : IsConway99 G) {i : Fin 4} {v : V}
    (h : farIndicator G (b i) v = 1) : frameFar G b v = 1 ∧ frameWeight b v = 0 := by
  constructor
  · unfold frameFar
    rw [Finset.sum_eq_single i (fun j _ hj => F.far_unique hG h j hj)
      (fun h2 => absurd (Finset.mem_univ i) h2), h]
  · unfold frameWeight
    exact Finset.sum_eq_zero fun j _ => by rw [F.far_zero hG h j]; norm_num

theorem far_cases (F : RootFrame G b) (hG : IsConway99 G) (v : V) :
    (frameFar G b v = 0 ∧ ∀ i, farIndicator G (b i) v = 0) ∨
      ∃ i, farIndicator G (b i) v = 1 ∧ frameFar G b v = 1 ∧ frameWeight b v = 0 := by
  by_cases h : ∃ i, farIndicator G (b i) v = 1
  · obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨i, hi, F.far_sum hG hi⟩
  · push Not at h
    have h1 : ∀ i, farIndicator G (b i) v = 0 := fun i =>
      (farIndicator_mem (b i) v).resolve_right (h i)
    exact Or.inl ⟨Finset.sum_eq_zero fun i _ => h1 i, h1⟩

theorem sq_mem (F : RootFrame G b) (hG : IsConway99 G) (i : Fin 4) (v : V) :
    b i v ^ 2 = 0 ∨ b i v ^ 2 = 1 := by
  rcases (F.root i).values hG v with h | h | h <;> rw [h] <;> norm_num

theorem sum_excess (F : RootFrame G b) (hG : IsConway99 G) :
    ∑ v, ((frameWeight b v - 1) * (frameWeight b v - 2) - 2 * frameFar G b v) = 14 := by
  have h1 : ∑ v, frameWeight b v = 56 := by
    unfold frameWeight
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (F.root i).norm]
    norm_num
  have h2 : ∑ v, frameWeight b v ^ 2 = 104 := by
    have h3 : ∀ v, frameWeight b v ^ 2 = ∑ i, ∑ j, b i v ^ 2 * b j v ^ 2 := by
      intro v
      unfold frameWeight
      rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun v _ => h3 v, Finset.sum_comm]
    have h4 : ∀ i, ∑ v, ∑ j, b i v ^ 2 * b j v ^ 2 = 26 := by
      intro i
      rw [Finset.sum_comm]
      have h5 : ∀ j, ∑ v, b i v ^ 2 * b j v ^ 2 = if j = i then 14 else 4 := by
        intro j
        by_cases hij : j = i
        · subst hij
          rw [ite_eq_left rfl, ← (F.root j).norm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rcases F.sq_mem hG j v with h | h <;> rw [h] <;> norm_num
        · rw [ite_eq_right hij]
          exact root_support hG (F.root i) (F.root j) (F.orth i j (Ne.symm hij))
      rw [Finset.sum_congr rfl fun j _ => h5 j]
      fin_cases i <;> simp [Fin.sum_univ_four]
    rw [Finset.sum_congr rfl fun i _ => h4 i]
    norm_num
  have h3 : ∑ v, frameFar G b v = 60 := by
    unfold frameFar
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (F.root i).sum_far hG]
    norm_num
  have h4 : ∑ _v : V, (2 : ℤ) = 198 := by
    rw [Finset.sum_const, Finset.card_univ, hG.card_eq]
    norm_num
  have h5 : ∑ v, ((frameWeight b v - 1) * (frameWeight b v - 2) - 2 * frameFar G b v) =
      ∑ v, frameWeight b v ^ 2 - 3 * ∑ v, frameWeight b v + ∑ _v : V, (2 : ℤ) -
        2 * ∑ v, frameFar G b v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h5, h1, h2, h3, h4]
  norm_num

theorem weight_range (F : RootFrame G b) (hG : IsConway99 G) (v : V) :
    0 ≤ frameWeight b v ∧ frameWeight b v ≤ 4 := by
  unfold frameWeight
  rw [Fin.sum_univ_four]
  rcases F.sq_mem hG 0 v with h0 | h0 <;> rcases F.sq_mem hG 1 v with h1 | h1 <;>
    rcases F.sq_mem hG 2 v with h2 | h2 <;> rcases F.sq_mem hG 3 v with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> norm_num

theorem adj_sum (F : RootFrame G b) (hG : IsConway99 G) (t : V) :
    ∑ u, G.adjMatrix ℤ t u * (frameWeight b u - 1 + frameFar G b u) =
      ∑ i, (5 * neighborSum G (negPart (b i)) t - 4 * b i t - 12 * posPart (b i) t) - 14 := by
  have h1 : ∀ i, ∑ u, G.adjMatrix ℤ t u * (b i u ^ 2 + farIndicator G (b i) u) =
      5 * neighborSum G (negPart (b i)) t - 4 * b i t - 12 * posPart (b i) t := by
    intro i
    have h2 := (F.root i).neighborSum_sq hG t
    have h3 := (F.root i).neighborSum_far hG t
    unfold neighborSum at h2 h3 ⊢
    simp only [mul_add, Finset.sum_add_distrib, h2, h3]
    ring
  rw [← Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, ← sum_adj hG t,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  unfold frameWeight frameFar
  ring

theorem adj_sum_far (F : RootFrame G b) (hG : IsConway99 G) {k : Fin 4} {t : V}
    (ht : farIndicator G (b k) t = 1) :
    ∑ u, G.adjMatrix ℤ t u * (frameWeight b u - 1 + frameFar G b u) = 1 := by
  rw [F.adj_sum hG]
  have h1 : ∀ i, 5 * neighborSum G (negPart (b i)) t - 4 * b i t - 12 * posPart (b i) t =
      5 - 5 * farIndicator G (b i) t := by
    intro i
    have h2 := F.far_zero hG ht i
    rw [(F.root i).negSum_eq hG]
    simp only [posPart, negPart, h2]
    norm_num
    ring
  have h3 := (F.far_sum hG ht).1
  unfold frameFar at h3
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, h3]
  norm_num

theorem exists_zero (F : RootFrame G b) (hG : IsConway99 G) :
    ∃ o, frameFar G b o = 0 ∧ ∀ i, b i o = 0 := by
  by_contra hcon
  push Not at hcon
  have hnn : ∀ v, 0 ≤ frameWeight b v - 1 + frameFar G b v := by
    intro v
    rcases F.far_cases hG v with ⟨h, -⟩ | ⟨i, -, h, h'⟩
    · obtain ⟨i, hi⟩ := hcon v h
      have h1 : b i v ^ 2 ≤ frameWeight b v :=
        Finset.single_le_sum (f := fun i => b i v ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have h2 : 0 < b i v ^ 2 := by positivity
      omega
    · rw [h, h']
      norm_num
  have h3 : ∀ v, frameWeight b v ≠ 3 := by
    intro v hv
    have hfar : ∀ i, farIndicator G (b i) v = 0 := by
      rcases F.far_cases hG v with ⟨-, h⟩ | ⟨i, -, -, h⟩
      · exact h
      · omega
    obtain ⟨k, hk⟩ : ∃ k, b k v = 0 := by
      by_contra hno
      push Not at hno
      have h4 : ∀ i, b i v ^ 2 = 1 := fun i => (F.sq_mem hG i v).resolve_left
        (pow_ne_zero 2 (hno i))
      unfold frameWeight at hv
      rw [Finset.sum_congr rfl fun i _ => h4 i] at hv
      norm_num at hv
    have h5 : neighborSum G (farIndicator G (b k)) v = 3 := by
      rw [(F.root k).neighborSum_far hG, (F.root k).negSum_eq hG, hfar k]
      simp [posPart, negPart, hk]
    obtain ⟨t, ht⟩ : ∃ t, G.adjMatrix ℤ v t * farIndicator G (b k) t ≠ 0 := by
      by_contra hno
      push Not at hno
      unfold neighborSum at h5
      rw [Finset.sum_eq_zero fun t _ => hno t] at h5
      norm_num at h5
    have h6 : G.Adj v t := by
      by_contra h
      simp [SimpleGraph.adjMatrix_apply, h] at ht
    have h7 : farIndicator G (b k) t = 1 :=
      (farIndicator_mem (b k) t).resolve_left (right_ne_zero_of_mul ht)
    have h8 := F.adj_sum_far hG h7
    have h9 : G.adjMatrix ℤ t v * (frameWeight b v - 1 + frameFar G b v) ≤ 1 := by
      refine le_trans ?_ h8.le
      refine Finset.single_le_sum
        (f := fun u => G.adjMatrix ℤ t u * (frameWeight b u - 1 + frameFar G b u))
        (fun u _ => mul_nonneg ?_ (hnn u)) (Finset.mem_univ v)
      rw [SimpleGraph.adjMatrix_apply]
      split_ifs <;> norm_num
    have h10 : frameFar G b v = 0 := Finset.sum_eq_zero fun i _ => hfar i
    simp only [SimpleGraph.adjMatrix_apply, G.symm h6, ↓reduceIte, hv, h10] at h9
    norm_num at h9
  have h6 : (6 : ℤ) ∣ ∑ v, ((frameWeight b v - 1) * (frameWeight b v - 2) -
      2 * frameFar G b v) := by
    refine Finset.dvd_sum fun v _ => ?_
    rcases F.far_cases hG v with ⟨h, -⟩ | ⟨i, -, h, h'⟩
    · have h1 := hnn v
      have h2 := F.weight_range hG v
      have h4 := h3 v
      rw [h] at h1 ⊢
      have h5 : frameWeight b v = 1 ∨ frameWeight b v = 2 ∨ frameWeight b v = 4 := by omega
      rcases h5 with h5 | h5 | h5 <;> rw [h5] <;> norm_num
    · rw [h, h']
      norm_num
  rw [F.sum_excess hG] at h6
  norm_num at h6

omit [DecidableEq V] in
theorem flip (F : RootFrame G b) (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    RootFrame G fun i v => s i * b i v := by
  constructor
  · intro i
    rcases hs i with h | h
    · simpa [h] using F.root i
    · have h1 := (F.root i).neg
      have h2 : (fun v => s i * b i v) = -b i := by
        funext v
        simp [h]
      rw [h2]
      exact h1
  · intro i j hij
    have h1 : ∑ v, s i * b i v * (s j * b j v) = s i * s j * ∑ v, b i v * b j v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1, F.orth i j hij, mul_zero]

theorem zero_neighbors (F : RootFrame G b) (hG : IsConway99 G) {o : V}
    (ho : frameFar G b o = 0) (hb : ∀ i, b i o = 0) :
    ∃ x y, G.Adj o x ∧ G.Adj o y ∧ (∀ i, b i x = 1 ∧ b i y = -1 ∨ b i x = -1 ∧ b i y = 1) := by
  have hk : ∀ i, farIndicator G (b i) o = 0 := by
    rcases F.far_cases hG o with ⟨-, h⟩ | ⟨i, -, h, -⟩
    · exact h
    · omega
  have hf : ∀ i, neighborSum G (negPart (b i)) o = 1 := by
    intro i
    rw [(F.root i).negSum_eq hG, hk i]
    simp [negPart, hb i]
  let W := univ.filter fun u => G.Adj o u ∧ frameFar G b u = 0
  have hW : W.card = 2 := by
    have h1 : (W.card : ℤ) = ∑ u, G.adjMatrix ℤ o u * (1 - frameFar G b u) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [SimpleGraph.adjMatrix_apply]
      rcases F.far_cases hG u with ⟨h, -⟩ | ⟨i, -, h, -⟩ <;> by_cases ha : G.Adj o u <;>
        simp [h, ha]
    have h2 : ∑ u, G.adjMatrix ℤ o u * (1 - frameFar G b u) =
        14 - ∑ i, neighborSum G (farIndicator G (b i)) o := by
      unfold neighborSum
      rw [Finset.sum_comm, ← sum_adj hG o, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      unfold frameFar
      ring
    have h3 : ∀ i, neighborSum G (farIndicator G (b i)) o = 3 := by
      intro i
      rw [(F.root i).neighborSum_far hG, hf i]
      simp [posPart, hb i]
    rw [h2, Finset.sum_congr rfl fun i _ => h3 i] at h1
    norm_num at h1
    exact_mod_cast h1
  have hmem : ∀ i, (∃ u ∈ W, b i u = 1) ∧ ∃ u ∈ W, b i u = -1 := by
    intro i
    have hW' : ∀ u, G.Adj o u → b i u ≠ 0 → u ∈ W := by
      intro u h1 h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1, ?_⟩
      rcases F.far_cases hG u with ⟨h, -⟩ | ⟨j, h, -, -⟩
      · exact h
      · exact absurd (F.far_zero hG h i) h2
    constructor
    · have h1 := (F.root i).eigen.neighborSum_negPart o
      rw [hf i, hb i, neighborSum_posPart_card hG (F.root i)] at h1
      have h2 : 0 < (univ.filter fun u => G.Adj o u ∧ b i u = 1).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp h2
      have h3 := (Finset.mem_filter.mp hu).2
      exact ⟨u, hW' u h3.1 (by omega), h3.2⟩
    · have h1 := hf i
      rw [neighborSum_negPart_card hG (F.root i)] at h1
      have h2 : 0 < (univ.filter fun u => G.Adj o u ∧ b i u = -1).card := by omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp h2
      have h3 := (Finset.mem_filter.mp hu).2
      exact ⟨u, hW' u h3.1 (by omega), h3.2⟩
  obtain ⟨x, y, hxy, hWxy⟩ := Finset.card_eq_two.mp hW
  have hx : x ∈ W := by rw [hWxy]; simp
  have hy : y ∈ W := by rw [hWxy]; simp
  refine ⟨x, y, (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hy).2.1, fun i => ?_⟩
  obtain ⟨⟨u, hu, hu1⟩, w, hw, hw1⟩ := hmem i
  rw [hWxy, Finset.mem_insert, Finset.mem_singleton] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · omega
  · exact Or.inl ⟨hu1, hw1⟩
  · exact Or.inr ⟨hw1, hu1⟩
  · omega

end RootFrame

end Conway99
