module

public import Conway99.HubCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {r u y g k x v p q e f s t a b : V}

local notation "A" => G.adjMatrix ℚ

lemma family_sum (h : G.IsSRGWith 99 14 1 2) {n : ℕ} {s : Fin n → V} (o : Function.Injective s) :
    (∑ w, ∑ i, A w (s i)) = 14 * (n : ℚ) ∧
    (∑ w, (∑ i, A w (s i))^2) = 12 * (n : ℚ) - (∑ i, ∑ j, A (s i) (s j)) + 2 * (n : ℚ)^2 := by
  constructor
  · rw [sum_comm]
    have t (i : Fin n) : (∑ w, A w (s i)) = 14 := by
      have a : (∑ w, A w (s i)) = ∑ w, A (s i) w := sum_congr rfl fun w _ => adj_flip_rat _ _
      rw [a]
      simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
      have b := h.regular (s i)
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at b
      have e : #{w | G.Adj (s i) w} = 14 := by
        rw [← b]
        congr 1
        ext w
        simp
      rw [e]
      norm_num
    simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · have t (i j : Fin n) : (∑ w, A w (s i) * A w (s j)) =
        (if i = j then 12 else 0) - A (s i) (s j) + 2 := by
      have a := congrFun (congrFun (adjMatrix_sq_rat h) (s i)) (s j)
      rw [Matrix.mul_apply] at a
      have b : (∑ w, A w (s i) * A w (s j)) = ∑ w, A (s i) w * A w (s j) :=
        sum_congr rfl fun w _ => by rw [adj_flip_rat w (s i)]
      rw [b,a]
      simp [onesMatrix,Matrix.one_apply,o.eq_iff]
    calc
      _ = ∑ w, ∑ i, ∑ j, A w (s i) * A w (s j) :=
        sum_congr rfl fun w _ => by rw [sq,sum_mul_sum]
      _ = ∑ i, ∑ j, ∑ w, A w (s i) * A w (s j) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
      _ = _ := by
        simp only [t,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,sum_ite_eq,mem_univ,↓reduceIte]
        ring

theorem outer_budget (h : G.IsSRGWith 99 14 1 2) {n : ℕ} {s : Fin n → V}
    (o : Function.Injective s) (m : Fin n → ℚ) (one : ∀ i, 1 ≤ m i)
    (low : ∀ i, m i ≤ ∑ j, A (s i) (s j)) (T : Finset V) (out : ∀ w ∈ T, ∀ i, s i ≠ w)
    (three : ∀ w ∈ T, 3 ≤ ∑ j, A w (s j)) :
    (∑ i, ((m i - 1)^2 + 1)) + 2 * (#T : ℚ) ≤ 2 * (n : ℚ)^2 - 30 * (n : ℚ) + 198 := by
  obtain ⟨a,b⟩ := family_sum h o
  let c : V → ℚ := fun w => (∑ i, A w (s i))^2 - 3 * (∑ i, A w (s i)) + 2
  have pos (w : V) : 0 ≤ c w := by
    have z : ∃ n : ℤ, (∑ i, A w (s i)) = n :=
      ⟨∑ i, if G.Adj w (s i) then 1 else 0,by
        push_cast; simp only [_root_.SimpleGraph.adjMatrix_apply]⟩
    obtain ⟨n,z⟩ := z
    have t : (0 : ℤ) ≤ n^2 - 3*n + 2 := by
      by_cases l : n ≤ 1
      · nlinarith only [l]
      · have l' : 2 ≤ n := by omega
        nlinarith only [l']
    change 0 ≤ _
    simp only [c,z]
    exact_mod_cast t
  have total : (∑ i, c (s i)) + 2 * (#T : ℚ) ≤ ∑ w, c w := by
    have t := sum_image (s := univ) (f := c) (g := s) fun i _ j _ r => o r
    have q : 2 * (#T : ℚ) ≤ ∑ w ∈ T, c w := by
      rw [mul_comm,← nsmul_eq_mul]
      refine card_nsmul_le_sum T c 2 fun w e => ?_
      change 2 ≤ (∑ i, A w (s i))^2 - 3 * (∑ i, A w (s i)) + 2
      nlinarith only [three w e]
    have d : Disjoint (univ.image s) T := disjoint_left.mpr fun w a b => by
      obtain ⟨i,_,e⟩ := mem_image.mp a
      exact out w b i e
    have u := sum_le_sum_of_subset_of_nonneg (f := c) (subset_univ (univ.image s ∪ T))
      fun w _ _ => pos w
    rw [sum_union d,t] at u
    linarith only [q,u]
  have value : (∑ w, c w) = 2 * (n : ℚ)^2 - 30 * (n : ℚ) + 198 - ∑ i, ∑ j, A (s i) (s j) := by
    simp only [c,sum_add_distrib,sum_sub_distrib,← mul_sum]
    rw [a,b]
    simp only [sum_const,card_univ,h.card,nsmul_eq_mul]
    push_cast
    ring
  have each (i : Fin n) : ((m i - 1)^2 + 1 : ℚ) ≤ c (s i) + ∑ j, A (s i) (s j) := by
    change _ ≤ (∑ j, A (s i) (s j))^2 - 3 * (∑ j, A (s i) (s j)) + 2 + ∑ j, A (s i) (s j)
    nlinarith only [one i,low i]
  have t := sum_le_sum (s := univ) fun i _ => each i
  have t' : (∑ i, (c (s i) + ∑ j, A (s i) (s j))) = (∑ i, c (s i)) + ∑ i, ∑ j, A (s i) (s j) :=
    sum_add_distrib
  rw [t'] at t
  linarith only [t,total,value]

theorem degree_budget (h : G.IsSRGWith 99 14 1 2) {n : ℕ} {s : Fin n → V}
    (o : Function.Injective s) (m : Fin n → ℚ) (one : ∀ i, 1 ≤ m i)
    (low : ∀ i, m i ≤ ∑ j, A (s i) (s j)) :
    (∑ i, ((m i - 1)^2 + 1)) ≤ 2 * (n : ℚ)^2 - 30 * (n : ℚ) + 198 := by
  have t := outer_budget h o m one low ∅ (by simp) (by simp)
  simpa using t

lemma many_near {n : ℕ} {s : Fin n → V} {i : Fin n} (t : Finset (Fin n)) {m : ℕ} (c : #t = m)
    (d : ∀ j ∈ t, G.Adj (s i) (s j)) : (m : ℚ) ≤ ∑ j, A (s i) (s j) := by
  calc
    (m : ℚ) = ∑ j ∈ t, 1 := by rw [sum_const,c]; simp
    _ = ∑ j ∈ t, A (s i) (s j) := sum_congr rfl fun j e => by simp [d j e]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => adj_nonneg_rat _ _

lemma three_near {n : ℕ} {s : Fin n → V} {w : V} (i j k : Fin n) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (a : G.Adj w (s i)) (b : G.Adj w (s j)) (c : G.Adj w (s k)) :
    3 ≤ ∑ j, A w (s j) := by
  calc
    (3 : ℚ) = ∑ l ∈ ({i,j,k} : Finset (Fin n)), A w (s l) := by
      rw [sum_insert (by simp [ij,ik]),sum_pair jk]
      simp only [_root_.SimpleGraph.adjMatrix_apply,a,b,c,↓reduceIte]
      norm_num
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => adj_nonneg_rat _ _

end Conway99.Correspondence
