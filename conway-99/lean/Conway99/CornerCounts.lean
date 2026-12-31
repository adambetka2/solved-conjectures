module

public import Conway99.SharedLabels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x i k j l b : V}

def bit (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

omit [DecidableEq V] in
lemma bit_neighbors (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ k, bit (G.Adj x k) = 14 := by
  have t : ∑ k, bit (G.Adj x k) = #(G.neighborFinset x) := by
    unfold bit
    rw [sum_boole,_root_.SimpleGraph.neighborFinset_eq_filter]
  rw [t,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq x]
  norm_num

lemma bit_common (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x i) :
    ∑ k, bit (G.Adj x k ∧ G.Adj i k) = 1 := by
  have t : ∑ k, bit (G.Adj x k ∧ G.Adj i k) = #(Diagonal.common G x i) := by
    unfold bit
    rw [sum_boole]
    congr 2
    ext k
    simp
  rw [t,Diagonal.card_common,h.of_adj _ _ a]
  norm_num

lemma open_row (h : G.IsSRGWith 99 14 1 2) (x i : V) :
    ∑ k, bit (isOpen G x i k) = 12 * bit (G.Adj x i) := by
  by_cases a : G.Adj x i
  · have e : ∑ k, bit (isOpen G x i k) = ∑ k, (bit (G.Adj x k) - (if k = i then 1 else 0) -
        bit (G.Adj x k ∧ G.Adj i k)) := by
      refine sum_congr rfl fun k _ => ?_
      by_cases n : k = i
      · subst n
        simp [bit,isOpen,a]
      by_cases c : G.Adj x k <;> by_cases d : G.Adj i k <;>
        simp [bit,isOpen,a,c,d,n,Ne.symm n]
    rw [e,sum_sub_distrib,sum_sub_distrib,bit_neighbors h,bit_common h a]
    simp [bit,a]
  simp [bit,isOpen,a]

lemma open_total (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ i, ∑ k, bit (isOpen G x i k) = 168 := by
  simp only [open_row h,← mul_sum,bit_neighbors h]
  norm_num

lemma share_row (h : G.IsSRGWith 99 14 1 2) (x i k : V) :
    ∑ l, meet G x i k i l = bit (isOpen G x i k) := by
  by_cases o : isOpen G x i k
  · obtain ⟨l,e⟩ := same_exists h o
    have t := single_le_sum (f := meet G x i k i) (fun b _ => meet_nonneg x i k i b) (mem_univ l)
    rw [e] at t
    rw [bit,ite_eq_left o]
    exact le_antisymm (row_same h o) t
  rw [bit,ite_eq_right o]
  exact sum_eq_zero fun l _ => (meet_cases x i k i l).resolve_right fun e => o (meet_open h e).1

lemma share_count (h : G.IsSRGWith 99 14 1 2) (x : V) : shareTotal G x = 168 := by
  simp only [shareTotal,share_row h,open_total h]

noncomputable def mateTotal (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  sumFour fun i k j l => if G.Adj i j then meet G x i k j l else 0

lemma mate_count (h : G.IsSRGWith 99 14 1 2) (x : V) : 168 ≤ mateTotal G x := by
  rw [← open_total h x]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
  have n (j l : V) : (0 : ℤ) ≤ if G.Adj i j then meet G x i k j l else 0 := by
    split_ifs
    · exact meet_nonneg _ _ _ _ _
    exact le_rfl
  by_cases o : isOpen G x i k
  · obtain ⟨j,a,c⟩ := Diagonal.triangle h o.1
    obtain ⟨l,e⟩ := mate_exists h o a c
    rw [bit,ite_eq_left o]
    calc (1 : ℤ) = if G.Adj i j then meet G x i k j l else 0 := by rw [ite_eq_left c,e]
      _ ≤ ∑ l, if G.Adj i j then meet G x i k j l else 0 :=
        single_le_sum (f := fun l => if G.Adj i j then meet G x i k j l else 0) (fun l _ => n j l)
          (mem_univ l)
      _ ≤ _ := single_le_sum (f := fun j => ∑ l, if G.Adj i j then meet G x i k j l else 0)
          (fun j _ => sum_nonneg fun l _ => n j l) (mem_univ j)
  rw [bit,ite_eq_right o]
  exact sum_nonneg fun j _ => sum_nonneg fun l _ => n j l

lemma all_count (h : G.IsSRGWith 99 14 1 2) (x : V) : sumFour (meet G x) ≤ 4032 := by
  have r (i k : V) : ∑ j, ∑ l, meet G x i k j l ≤ 24 * bit (isOpen G x i k) := by
    by_cases o : isOpen G x i k
    swap
    · rw [bit,ite_eq_right o]
      exact le_of_eq (sum_eq_zero fun j _ => sum_eq_zero fun l _ =>
        (meet_cases x i k j l).resolve_right fun e => o (meet_open h e).1)
    have t : ∑ j, ∑ l, meet G x i k j l ≤ ∑ j, (2 * bit (G.Adj x j) - (if j = i then 1 else 0) -
        (if j = k then 1 else 0) - bit (G.Adj x j ∧ G.Adj i j) - bit (G.Adj x j ∧ G.Adj k j)) := by
      refine sum_le_sum fun j _ => ?_
      by_cases a : G.Adj x j
      swap
      · have z : ∑ l, meet G x i k j l = 0 := sum_eq_zero fun l _ =>
          (meet_cases x i k j l).resolve_right fun e => a (meet_open h e).2.1
        rw [z]
        have n1 : j ≠ i := fun e => a (e ▸ o.1)
        have n2 : j ≠ k := fun e => a (e ▸ o.2.1)
        simp [bit,a,n1,n2]
      by_cases n1 : j = i
      · subst n1
        have := row_same h o
        have kj : ¬ G.Adj k j := fun e => o.2.2.2 e.symm
        simpa [bit,a,o.2.2.1,kj] using this
      by_cases n2 : j = k
      · subst n2
        have t := row_same h o.symm
        simp only [meet_first h] at t
        simpa [bit,a,n1,o.2.2.2] using t
      by_cases c : G.Adj i j
      · have kj : ¬ G.Adj k j := fun e => o.2.2.1 (Diagonal.unique h a o.1 c.symm o.2.1 e.symm)
        have := row_mate h o a c
        simpa [bit,a,n1,n2,c,kj] using this
      by_cases d : G.Adj k j
      · have t := row_mate h o.symm a d
        simp only [meet_first h] at t
        simpa [bit,a,n1,n2,c,d] using t
      have := row_two h o a n1 n2
      simpa [bit,a,n1,n2,c,d] using this
    refine t.trans (le_of_eq ?_)
    simp only [sum_sub_distrib,← mul_sum,bit_neighbors h,bit_common h o.1,bit_common h o.2.1,
      sum_ite_eq',mem_univ,ite_true]
    rw [bit,ite_eq_left o]
    norm_num
  have t := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun k (_ : k ∈ univ) => r i k
  simp only [← mul_sum,open_total h] at t
  exact t

lemma collapse (f : V → V → V → V → ℤ) :
    sumFour (fun i k j l => if i = j then f i k j l else 0) = ∑ i, ∑ k, ∑ l, f i k i l := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ => by simp

noncomputable def sameMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  if i = j then meet G x i k j l else 0

noncomputable def mateMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  if G.Adj i j then meet G x i k j l else 0

noncomputable def mixedMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  if i = j then (if G.Adj k l then meet G x i k j l else 0) else 0

noncomputable def bothMark (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  if G.Adj i j ∧ G.Adj k l then meet G x i k j l else 0

lemma apart_point (h : G.IsSRGWith 99 14 1 2) (x i k j l : V) :
    (if isApart G i k j l then meet G x i k j l else 0) = meet G x i k j l -
      (sameMark G x i k j l + sameMark G x k i j l + sameMark G x i k l j + sameMark G x k i l j) -
      (mateMark G x i k j l + mateMark G x k i j l + mateMark G x i k l j + mateMark G x k i l j) +
      (mixedMark G x i k j l + mixedMark G x k i j l + mixedMark G x i k l j + mixedMark G x k i l j) +
      (bothMark G x i k j l + bothMark G x i k l j) := by
  rcases meet_cases (G := G) x i k j l with e|e
  · simp [sameMark,mateMark,mixedMark,bothMark,meet_first h x i k,meet_second h x _ _ j l,e]
  obtain ⟨o,q⟩ := meet_open h e
  simp only [sameMark,mateMark,mixedMark,bothMark,meet_first h x i k,meet_second h x _ _ j l,e,isApart]
  have ne : ¬ (i = j ∧ k = l) := fun t => by
    rw [t.1,t.2] at e
    exact G.irrefl (meet_one.mp e)
  have ne' : ¬ (i = l ∧ k = j) := fun t => by
    rw [t.1,t.2,meet_first h] at e
    exact G.irrefl (meet_one.mp e)
  have u1 : ¬ (G.Adj i j ∧ G.Adj i l) := fun t => q.2.2.1 (mate_unique h o.1 q.1 q.2.1 t.1 t.2)
  have u2 : ¬ (G.Adj k j ∧ G.Adj k l) := fun t => q.2.2.1 (mate_unique h o.2.1 q.1 q.2.1 t.1 t.2)
  have u3 : ¬ (G.Adj i j ∧ G.Adj k j) := fun t =>
    o.2.2.1 (mate_unique h q.1 o.1 o.2.1 t.1.symm t.2.symm)
  have u4 : ¬ (G.Adj i l ∧ G.Adj k l) := fun t =>
    o.2.2.1 (mate_unique h q.2.1 o.1 o.2.1 t.1.symm t.2.symm)
  have o1 := o.2.2.1
  have o2 := o.2.2.2
  have q1 := q.2.2.1
  have q2 := q.2.2.2
  by_cases a : i = j
  · subst a
    have kl : k ≠ l := fun t => ne ⟨rfl,t⟩
    have ki : ¬ G.Adj k i := fun t => o2 t.symm
    by_cases c : G.Adj k l <;> simp [o1.symm,q1,q2,kl,ki,c]
  by_cases b : i = l
  · subst b
    have kj : k ≠ j := fun t => ne' ⟨rfl,t⟩
    have ki : ¬ G.Adj k i := fun t => o2 t.symm
    have ij : ¬ G.Adj i j := fun t => q2 t.symm
    by_cases c : G.Adj k j <;> simp [o1.symm,a,ij,kj,ki,c]
  by_cases c : k = j
  · subst c
    by_cases d : G.Adj i l <;> simp [o1,o2,b,q1,q2,d]
  by_cases d : k = l
  · subst d
    have kj : ¬ G.Adj k j := fun t => q2 t.symm
    by_cases f : G.Adj i j <;> simp [o1,o2,a,c,kj,f]
  by_cases p1 : G.Adj i j <;> by_cases p2 : G.Adj i l <;> by_cases p3 : G.Adj k j <;>
    by_cases p4 : G.Adj k l <;> first
      | exact (u1 ⟨p1,p2⟩).elim
      | exact (u2 ⟨p3,p4⟩).elim
      | exact (u3 ⟨p1,p3⟩).elim
      | exact (u4 ⟨p2,p4⟩).elim
      | simp [a,b,c,d,p1,p2,p3,p4]

theorem apart_count (h : G.IsSRGWith 99 14 1 2) (x : V) :
    apartCount G x ≤ 2688 + 4 * prismCount G x + 2 * pairCount G x := by
  have four (f : V → V → V → V → ℤ) : sumFour (fun i k j l => f i k j l + f k i j l + f i k l j +
      f k i l j) = 4 * sumFour f := by
    rw [four_add,four_add,four_add,four_first f,four_second f,four_first (fun i k j l => f i k l j),
      four_second f]
    ring
  have s : sumFour (sameMark G x) = shareTotal G x := collapse (meet G x)
  have m : sumFour (mixedMark G x) = prismCount G x :=
    collapse fun i k j l => if G.Adj k l then meet G x i k j l else 0
  have b : sumFour (fun i k j l => bothMark G x i k j l + bothMark G x i k l j) = 2 * pairCount G x := by
    rw [four_add,four_second (bothMark G x)]
    change pairCount G x + pairCount G x = _
    ring
  have e : apartCount G x = sumFour (meet G x) - 4 * shareTotal G x - 4 * mateTotal G x +
      4 * prismCount G x + 2 * pairCount G x := by
    unfold apartCount
    simp only [apart_point h]
    rw [four_add,four_add,four_sub,four_sub,four,four,four,s,m,b]
    rfl
  rw [e,share_count h]
  linarith [all_count h x,mate_count h x]

lemma shared_point (h : G.IsSRGWith 99 14 1 2) (x i k j l b : V) :
    (if isOutside i k j l b then meet G x i k j l *
      (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) ≤
      (if isOutside i k j l b ∧ isDistinct i k j l then meet G x i k j l *
        (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) +
      18 * ((if i = j then shareLoad G x i k l b else 0) + (if k = j then shareLoad G x k i l b else 0) +
        (if i = l then shareLoad G x i k j b else 0) + if k = l then shareLoad G x k i j b else 0) := by
  have n (p : Prop) [Decidable p] (i k l : V) : 0 ≤ if p then shareLoad G x i k l b else 0 := by
    split_ifs
    · exact share_nonneg _ _ _ _ _
    exact le_rfl
  have n1 := n (i = j) i k l
  have n2 := n (k = j) k i l
  have n3 := n (i = l) i k j
  have n4 := n (k = l) k i j
  by_cases d : isDistinct i k j l
  · simp only [d,and_true]
    linarith
  have dz : ¬ (isOutside i k j l b ∧ isDistinct i k j l) := fun t => d t.2
  rw [ite_eq_right dz,zero_add]
  by_cases c : isOutside i k j l b
  swap
  · rw [ite_eq_right c]
    linarith
  rw [ite_eq_left c]
  rcases meet_cases (G := G) x i k j l with e|e
  · rw [e,zero_mul]
    linarith
  have main {i k l : V} (e : meet G x i k i l = 1) (c1 : b ≠ i) (c2 : b ≠ k) (c3 : b ≠ l) :
      9 * (readings G x i k i l b * (readings G x i k i l b - 1)) ≤ 18 * shareLoad G x i k l b := by
    rw [share_readings h e c2 c3,shareLoad,ite_eq_left ⟨c1,c2,c3⟩,e]
    rcases meet_cases (G := G) x i k l b with u|u <;> rcases meet_cases (G := G) x i l k b with v|v <;>
      rw [u,v] <;> norm_num
  have g : i = j ∨ i = l ∨ k = j ∨ k = l := by
    by_contra t
    push Not at t
    exact d t
  obtain ⟨c1,c2,c3,c4⟩ := c
  rw [e,one_mul]
  rcases g with rfl|rfl|rfl|rfl
  · have t := main e c1 c2 c4
    rw [ite_eq_left rfl] at n1 ⊢
    linarith
  · have t := main (by rwa [meet_second h]) c1 c2 c3
    rw [readings_second h] at t
    rw [ite_eq_left (rfl : i = i)] at n3 ⊢
    linarith
  · have t := main (by rwa [meet_first h]) c2 c1 c4
    rw [readings_first h] at t
    rw [ite_eq_left (rfl : k = k)] at n2 ⊢
    linarith
  · have t := main (i := k) (k := i) (l := j) (by rwa [meet_first h,meet_second h]) c2 c1 c3
    rw [readings_first h,readings_second h] at t
    rw [ite_eq_left (rfl : k = k)] at n4 ⊢
    linarith

theorem vertex_tally (h : G.IsSRGWith 99 14 1 2) (x : V) :
    sumFive (fun i k j l b => if isOutside i k j l b then meet G x i k j l *
      (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) ≤
        225792 + 336 * prismCount G x + 168 * pairCount G x + 72 * mateShare G x := by
  refine (five_mono (shared_point h x)).trans ?_
  let F (i k j l b : V) : ℤ := if i = j then shareLoad G x i k l b else 0
  have f : sumFive F = ∑ i, ∑ k, ∑ l, ∑ b, shareLoad G x i k l b := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => by simp [F]
  have g : sumFive (fun i k j l b => F i k j l b + F k i j l b + F i k l j b + F k i l j b) =
      4 * sumFive F := by
    rw [five_add,five_add,five_add,five_first F,five_second F,five_first (fun i k j l b => F i k l j b),
      five_second F]
    ring
  rw [five_add,five_scale]
  change _ + 18 * sumFive (fun i k j l b => F i k j l b + F k i j l b + F i k l j b + F k i l j b) ≤ _
  rw [g,f]
  linarith [apart_bound h x,apart_count h x,share_bound h x,waste_nonneg (G := G) x]

end Conway99.Correspondence
