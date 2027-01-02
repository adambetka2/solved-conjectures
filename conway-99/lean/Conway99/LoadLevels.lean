module

public import Conway99.EdgeVariation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {d : V → ℤ} {x y : V}

def below (d : V → ℤ) (r : ℤ) := univ.filter fun i => d i ≤ r

omit [DecidableEq V] in
lemma below_iff {i : V} {r : ℤ} : i ∈ below d r ↔ d i ≤ r := by simp [below]

omit [DecidableEq V] in
lemma below_proper (h : G.IsSRGWith 99 14 1 2) {r : ℤ} (a : d x ≤ r) (b : r < d y) :
    1 ≤ (below d r).card ∧ (below d r).card < 99 := by
  refine ⟨card_pos.mpr ⟨x,below_iff.mpr a⟩,?_⟩
  have p := card_lt_univ_of_notMem (s := below d r) (x := y) (by rw [below_iff]; omega)
  rwa [h.card] at p

lemma below_sum (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y) (i : V) :
    ∑ r ∈ Ico (d x) (d y), mark (below d r) i = d y - d i := by
  have w : (Ico (d x) (d y)).filter (fun r => i ∈ below d r) = Ico (d i) (d y) := by
    ext z
    simp only [mem_filter,mem_Ico,below_iff]
    have := l i
    omega
  unfold mark
  rw [← sum_filter,w,sum_const,Int.card_Ico,nsmul_eq_mul,mul_one,
    Int.toNat_of_nonneg (sub_nonneg.mpr (u i))]

lemma below_difference (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y) (i j : V) :
    ∑ r ∈ Ico (d x) (d y), |mark (below d r) i - mark (below d r) j| = |d i - d j| := by
  have E (a b : V) (q : d a ≤ d b) :
      ∑ r ∈ Ico (d x) (d y), |mark (below d r) a - mark (below d r) b| = |d a - d b| := by
    have m (r : ℤ) : 0 ≤ mark (below d r) a - mark (below d r) b := by
      simp only [mark,below_iff]
      split_ifs <;> omega
    simp only [abs_of_nonneg (m _),sum_sub_distrib,below_sum l u,abs_of_nonpos (sub_nonpos.mpr q)]
    ring
  rcases le_total (d i) (d j) with q|q
  · exact E i j q
  simp_rw [abs_sub_comm (mark _ i) (mark _ j),abs_sub_comm (d i) (d j)]
  exact E j i q

lemma variation_levels (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y) :
    variation G d = ∑ r ∈ Ico (d x) (d y), variation G (mark (below d r)) := by
  unfold variation
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← mul_sum,below_difference l u]

lemma variation_span (h : G.IsSRGWith 99 14 1 2)
    (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y) :
    28 * (d y - d x) ≤ variation G d := by
  have e (r : ℤ) (m : r ∈ Ico (d x) (d y)) : 28 ≤ variation G (mark (below d r)) := by
    obtain ⟨a,b⟩ := mem_Ico.mp m
    obtain ⟨p,q⟩ := below_proper h a b
    exact (variation_cut h p q).1
  have a := sum_le_sum e
  rw [sum_const,Int.card_Ico,nsmul_eq_mul,Int.toNat_of_nonneg (sub_nonneg.mpr (l y)),
    mul_comm,← variation_levels G l u] at a
  exact a

omit [DecidableEq V] in
lemma below_pair (ev : ∀ i, 2 ∣ d i) {r : ℤ} (e : 2 ∣ r) :
    below d (r+1) = below d r := by
  ext i
  rw [below_iff,below_iff]
  have := ev i
  omega

lemma sum_levels (h : G.IsSRGWith 99 14 1 2) (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y) :
    ∑ r ∈ Ico (d x) (d y), ((below d r).card : ℤ) = 99 * d y - ∑ i, d i := by
  simp_rw [← mark_sum]
  rw [sum_comm]
  simp only [below_sum l u,sum_sub_distrib,sum_const,card_univ,h.card,nsmul_eq_mul]
  norm_num

lemma pair_interval (f : ℤ → ℤ) (r : ℤ) :
    ∑ i ∈ Ico r (r+2), f i = f r + f (r+1) := by
  have a : Ico r (r+2) = {r,r+1} := by
    ext i
    simp only [mem_Ico,mem_insert,mem_singleton]
    omega
  rw [a,sum_pair (show r ≠ r+1 by omega)]

lemma four_interval (f : ℤ → ℤ) (r : ℤ) :
    ∑ i ∈ Ico r (r+4), f i = f r + f (r+1) + (f (r+2) + f (r+2+1)) := by
  have a : Ico r (r+4) = Ico r (r+2) ∪ Ico (r+2) (r+2+2) := by
    ext i
    simp only [mem_Ico,mem_union]
    omega
  have b : Disjoint (Ico r (r+2)) (Ico (r+2) (r+2+2)) := by
    simp only [disjoint_left,mem_Ico]
    omega
  rw [a,sum_union b,pair_interval,pair_interval]

end Conway99.Transport
