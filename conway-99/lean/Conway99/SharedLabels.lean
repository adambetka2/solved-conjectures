module

public import Conway99.CornerTotals

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x i k j l b : V}

noncomputable def shareLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k l b : V) : ℤ :=
  if b ≠ i ∧ b ≠ k ∧ b ≠ l then meet G x i k i l * (meet G x i k l b * meet G x i l k b) else 0

noncomputable def endCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k : V) : ℤ :=
  ∑ j, ∑ l, if G.Adj i j ∧ G.Adj k l then meet G x i k j l else 0

lemma share_symm (x i k l : V) : meet G x i l i k = meet G x i k i l := meet_swap _ _ _ _ _

lemma share_open (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k i l = 1) :
    isOpen G x i k ∧ isOpen G x i l ∧ k ≠ l := by
  obtain ⟨o,q⟩ := meet_open h e
  exact ⟨o,q,fun t => G.irrefl (meet_one.mp (t ▸ e))⟩

lemma share_mate (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k i l = 1) (a : G.Adj k l) (n : b ≠ i) :
    meet G x i k l b = 0 := by
  have t := (mate_blocks h (x := x) (i := k) (k := i) (j := l) (l := i)
    (by rwa [meet_first h,meet_second h]) a).1 b n
  rwa [meet_first h] at t

lemma share_readings (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k i l = 1) (n : b ≠ k)
    (m : b ≠ l) : readings G x i k i l b = meet G x i k l b + meet G x i l k b := by
  obtain ⟨o,q,_⟩ := share_open h e
  rw [readings,row_other (row_same h o) e m,
    row_other (row_same h q) (by rwa [share_symm]) n]
  ring

lemma share_nonneg (x i k l b : V) : 0 ≤ shareLoad G x i k l b := by
  unfold shareLoad
  split_ifs
  · exact mul_nonneg (meet_nonneg _ _ _ _ _) (mul_nonneg (meet_nonneg _ _ _ _ _) (meet_nonneg _ _ _ _ _))
  exact le_rfl

lemma share_point (h : G.IsSRGWith 99 14 1 2) (x i k l b : V) : shareLoad G x i k l b ≤
    (if isApart G i k l b then meet G x i k l b * meet G x i k l i else 0) +
      if G.Adj i b then shareLoad G x i k l b else 0 := by
  have z : (0 : ℤ) ≤ if isApart G i k l b then meet G x i k l b * meet G x i k l i else 0 := by
    split_ifs
    · exact mul_nonneg (meet_nonneg _ _ _ _ _) (meet_nonneg _ _ _ _ _)
    exact le_rfl
  by_cases a : G.Adj i b
  · rw [ite_eq_left (c := G.Adj i b) a]
    linarith
  rw [ite_eq_right (c := G.Adj i b) a,add_zero]
  by_cases t : b ≠ i ∧ b ≠ k ∧ b ≠ l
  swap
  · rw [shareLoad,ite_eq_right t]
    exact z
  rw [shareLoad,ite_eq_left t]
  rcases meet_cases (G := G) x i k i l with e|e
  · rw [e,zero_mul]
    exact z
  rcases meet_cases (G := G) x i k l b with u|u
  · rw [u,zero_mul,mul_zero]
    simp
  rcases meet_cases (G := G) x i l k b with v|v
  · rw [v,mul_zero,mul_zero]
    exact z
  obtain ⟨o,q,n⟩ := share_open h e
  have w := (meet_open h v).2
  have kl : ¬ G.Adj k l := fun r => by
    rw [share_mate h e r t.1] at u
    exact zero_ne_one u
  rw [ite_eq_left ⟨⟨q.2.2.1,t.1.symm,n,t.2.1.symm⟩,q.2.2.2,a,kl,w.2.2.2⟩,e,u,v,meet_second h,e]
  norm_num

noncomputable def shareTotal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  ∑ i, ∑ k, ∑ l, meet G x i k i l

noncomputable def prismCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  ∑ i, ∑ k, ∑ l, if G.Adj k l then meet G x i k i l else 0

noncomputable def pairCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  ∑ i, ∑ k, endCount G x i k

noncomputable def mateShare (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  ∑ i, ∑ k, ∑ l, ∑ b, if G.Adj i b then shareLoad G x i k l b else 0

lemma waste_nonneg (x : V) : 0 ≤ wasteCount G x := by
  refine sum_nonneg fun i _ => sum_nonneg fun k _ => sum_nonneg fun j _ => sum_nonneg fun l _ => ?_
  beta_reduce
  split_ifs
  · exact mul_nonneg (meet_nonneg _ _ _ _ _) (meet_nonneg _ _ _ _ _)
  exact le_rfl

theorem share_bound (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ i, ∑ k, ∑ l, ∑ b, shareLoad G x i k l b ≤ wasteCount G x + mateShare G x := by
  unfold wasteCount sumFour mateShare
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun b _ =>
    share_point h x i k l b

end Conway99.Correspondence
