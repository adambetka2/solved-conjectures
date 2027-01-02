module

public import Conway99.CornerSums

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x i k j l b : V}

def sumFour (f : V → V → V → V → ℤ) : ℤ := ∑ i, ∑ k, ∑ j, ∑ l, f i k j l

section Sums

omit [DecidableEq V]
variable (f g : V → V → V → V → ℤ)

lemma four_first : sumFour (fun i k j l => f k i j l) = sumFour f := by
  unfold sumFour
  exact sum_comm

lemma four_second : sumFour (fun i k j l => f i k l j) = sumFour f :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma four_swap : sumFour (fun i k j l => f j l i k) = sumFour f := by
  unfold sumFour
  calc ∑ i, ∑ k, ∑ j, ∑ l, f j l i k = ∑ i, ∑ j, ∑ k, ∑ l, f j l i k :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, f j l i k := sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, f j l i k := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ k, f j l i k := sum_congr rfl fun _ _ => sum_comm

lemma four_add : sumFour (fun i k j l => f i k j l + g i k j l) = sumFour f + sumFour g := by
  simp only [sumFour,sum_add_distrib]

lemma four_sub : sumFour (fun i k j l => f i k j l - g i k j l) = sumFour f - sumFour g := by
  simp only [sumFour,sum_sub_distrib]

lemma four_scale (c : ℤ) : sumFour (fun i k j l => c * f i k j l) = c * sumFour f := by
  simp only [sumFour,mul_sum]

variable {f g} in
lemma four_mono (p : ∀ i k j l, f i k j l ≤ g i k j l) : sumFour f ≤ sumFour g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => p _ _ _ _

end Sums

lemma credit_add {a b : ℤ} (p : 0 ≤ a) (q : 0 ≤ b) (r : a + b ≤ 4) :
    credit a + credit b ≤ credit (a + b) := by
  have t : credit (a + b) - credit a - credit b = 3 * (a * b) * (4 - (a + b)) := by
    unfold credit; ring
  have u := mul_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 3) (mul_nonneg p q)) (sub_nonneg.mpr r)
  linarith

omit [Fintype V] in
lemma credit_sum (S : Finset V) (f : V → ℤ) (n : ∀ b, 0 ≤ f b) (c : ∑ b ∈ S, f b ≤ 4) :
    ∑ b ∈ S, credit (f b) ≤ credit (∑ b ∈ S, f b) := by
  induction S using Finset.induction_on with
  | empty => simp [credit]
  | insert b S m t =>
    rw [sum_insert m] at c ⊢
    rw [sum_insert m]
    have p := sum_nonneg (s := S) fun b _ => n b
    exact (add_le_add_right (t (by linarith [n b])) _).trans (credit_add (n b) p c)

noncomputable def waste (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l : V) : ℤ :=
  meet G x i k j i + meet G x i k j k + meet G x i k l i + meet G x i k l k +
    (meet G x j l i j + meet G x j l i l + meet G x j l k j + meet G x j l k l)

lemma row_out (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (a : isApart G i k j l) :
    ∑ b, (if isOutside i k j l b then meet G x i k j b else 0) + meet G x i k j i +
      meet G x i k j k ≤ 1 := by
  obtain ⟨o,q⟩ := meet_open h e
  have r := row_two h o q.1 a.1.1.symm a.1.2.2.1.symm
  have s : ∑ b, ((if isOutside i k j l b then meet G x i k j b else 0) +
      (if b = i then meet G x i k j i else 0) + (if b = k then meet G x i k j k else 0) +
      (if b = l then meet G x i k j l else 0)) ≤ ∑ b, meet G x i k j b := by
    refine sum_le_sum fun b _ => ?_
    have nn := meet_nonneg (G := G) x i k j b
    by_cases b1 : b = i
    · subst b1
      simp [isOutside,o.2.2.1,a.1.2.1]
    by_cases b2 : b = k
    · subst b2
      simp [isOutside,b1,a.1.2.2.2]
    by_cases b3 : b = l
    · subst b3
      simp [isOutside,b1,b2]
    simp only [b1,b2,b3,ite_false,add_zero]
    split_ifs <;> omega
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,e] at s
  linarith

lemma credit_apart (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (a : isApart G i k j l) :
    ∑ b, (if isOutside i k j l b then credit (readings G x i k j l b) else 0) ≤
      84 - 18 * waste G x i k j l := by
  have f (p q r s : V) : 0 ≤ meet G x p q r s := meet_nonneg x p q r s
  have r1 := row_out h e a
  have r2 := row_out h (x := x) (i := i) (k := k) (j := l) (l := j) (by rwa [meet_second h])
    ⟨⟨a.1.2.1,a.1.1,a.1.2.2.2,a.1.2.2.1⟩,a.2.2.1,a.2.1,a.2.2.2.2,a.2.2.2.1⟩
  have r3 := row_out h (x := x) (i := j) (k := l) (j := i) (l := k) (by rwa [meet_swap]) a.swap
  have r4 := row_out h (x := x) (i := j) (k := l) (j := k) (l := i)
    (by rwa [meet_swap,meet_first h]) a.first.swap
  have c2 (b : V) : isOutside i k l j b ↔ isOutside i k j l b := by unfold isOutside; tauto
  have c3 (b : V) : isOutside j l i k b ↔ isOutside i k j l b := by unfold isOutside; tauto
  have c4 (b : V) : isOutside j l k i b ↔ isOutside i k j l b := by unfold isOutside; tauto
  simp only [c2,c3,c4] at r2 r3 r4
  let g (b : V) : ℤ := if isOutside i k j l b then readings G x i k j l b else 0
  have gn (b : V) : 0 ≤ g b := by
    simp only [g]
    split
    · unfold readings
      linarith [f i k j b,f i k l b,f j l i b,f j l k b]
    exact le_rfl
  have gs : ∑ b, g b + waste G x i k j l ≤ 4 := by
    have t : ∑ b, g b = ∑ b, (if isOutside i k j l b then meet G x i k j b else 0) +
        ∑ b, (if isOutside i k j l b then meet G x i k l b else 0) +
        ∑ b, (if isOutside i k j l b then meet G x j l i b else 0) +
        ∑ b, (if isOutside i k j l b then meet G x j l k b else 0) := by
      rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [g]
      split <;> simp [readings]
    rw [t]
    unfold waste
    linarith
  have wn : 0 ≤ waste G x i k j l := by
    unfold waste
    linarith [f i k j i,f i k j k,f i k l i,f i k l k,f j l i j,f j l i l,f j l k j,f j l k l]
  have z : ∑ b, (if isOutside i k j l b then credit (readings G x i k j l b) else 0) =
      ∑ b, credit (g b) := by
    refine sum_congr rfl fun b _ => ?_
    simp only [g]
    split
    · rfl
    simp [credit]
  rw [z]
  have p := sum_nonneg (s := univ) fun b _ => gn b
  refine (credit_sum univ g gn (by linarith)).trans ?_
  generalize ∑ b, g b = u at *
  generalize waste G x i k j l = w at *
  have : w ≤ 4 := by linarith
  have : u ≤ 4 := by linarith
  interval_cases u <;> interval_cases w <;> first | (norm_num [credit]; done) | (exfalso; omega)

noncomputable def apartCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  sumFour fun i k j l => if isApart G i k j l then meet G x i k j l else 0

noncomputable def wasteCount (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℤ :=
  sumFour fun i k j l => if isApart G i k j l then meet G x i k j l * meet G x i k j i else 0

lemma waste_total (h : G.IsSRGWith 99 14 1 2) (x : V) : sumFour (fun i k j l =>
    if isApart G i k j l then meet G x i k j l * waste G x i k j l else 0) = 8 * wasteCount G x := by
  let F (i k j l : V) : ℤ := if isApart G i k j l then meet G x i k j l * meet G x i k j i else 0
  have a1 (i k j l : V) : isApart G k i j l ↔ isApart G i k j l := ⟨isApart.first,isApart.first⟩
  have a3 (i k j l : V) : isApart G j l i k ↔ isApart G i k j l := ⟨isApart.swap,isApart.swap⟩
  have a2 (i k j l : V) : isApart G i k l j ↔ isApart G i k j l := by
    rw [← a3,a1,a3]
  have e (i k j l : V) : (if isApart G i k j l then meet G x i k j l * waste G x i k j l else 0) =
      F i k j l + F k i j l + F i k l j + F k i l j + (F j l i k + F l j i k + F j l k i + F l j k i) := by
    simp only [F,a1,a2,a3]
    split_ifs
    · rw [meet_first h x i k,meet_second h x i k j l,meet_first h x i k l j,meet_second h x i k j l,
        meet_swap,meet_first h x j l i k,meet_swap,meet_second h x j l i k,meet_swap,
        meet_first h x j l k i,meet_second h x j l i k,meet_swap,waste,
        meet_first h x i k,meet_first h x i k,meet_first h x j l,meet_first h x j l]
      ring
    norm_num
  simp only [e]
  rw [four_add,four_add,four_add,four_add,four_add,four_add,four_add,four_first F,four_second F,
    four_first (fun i k j l => F i k l j),four_second F,four_swap F,
    four_swap (fun i k j l => F k i j l),four_first F,
    four_swap (fun i k j l => F i k l j),four_second F,
    four_swap (fun i k j l => F k i l j),four_first (fun i k j l => F i k l j),four_second F]
  change _ = 8 * sumFour F
  ring

lemma apart_bound (h : G.IsSRGWith 99 14 1 2) (x : V) :
    sumFive (fun i k j l b => if isOutside i k j l b ∧ isDistinct i k j l then
      meet G x i k j l * (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) ≤
        84 * apartCount G x - 144 * wasteCount G x := by
  refine (tally_apart h x).trans ?_
  have t : 84 * apartCount G x - 144 * wasteCount G x = sumFour fun i k j l =>
      84 * (if isApart G i k j l then meet G x i k j l else 0) -
        18 * (if isApart G i k j l then meet G x i k j l * waste G x i k j l else 0) := by
    rw [four_sub,four_scale,four_scale,waste_total h,apartCount]
    ring
  rw [t]
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  by_cases a : isApart G i k j l
  swap
  · simp [a]
  rcases meet_cases (G := G) x i k j l with e|e
  · simp [e]
  have c := credit_apart h e a
  simp only [a,true_and,e,one_mul,ite_true]
  linarith

end Conway99.Correspondence
