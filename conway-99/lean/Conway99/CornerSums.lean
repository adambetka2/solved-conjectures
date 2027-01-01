module

public import Conway99.CornerRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Petersen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x i k j l b : V}

def sumFive (f : V → V → V → V → V → ℤ) : ℤ := ∑ i, ∑ k, ∑ j, ∑ l, ∑ b, f i k j l b

section Sums

omit [DecidableEq V]
variable (f g : V → V → V → V → V → ℤ)

lemma five_first : sumFive (fun i k j l b => f k i j l b) = sumFive f := by
  unfold sumFive
  exact sum_comm

lemma five_second : sumFive (fun i k j l b => f i k l j b) = sumFive f :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

lemma five_swap : sumFive (fun i k j l b => f j l i k b) = sumFive f := by
  unfold sumFive
  calc ∑ i, ∑ k, ∑ j, ∑ l, ∑ b, f j l i k b = ∑ i, ∑ j, ∑ k, ∑ l, ∑ b, f j l i k b :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ i, ∑ k, ∑ l, ∑ b, f j l i k b := sum_comm
    _ = ∑ j, ∑ i, ∑ l, ∑ k, ∑ b, f j l i k b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ j, ∑ l, ∑ i, ∑ k, ∑ b, f j l i k b := sum_congr rfl fun _ _ => sum_comm

lemma five_cycle : sumFive (fun i k j l b => f i k l b j) = sumFive f := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  calc ∑ j, ∑ l, ∑ b, f i k l b j = ∑ l, ∑ j, ∑ b, f i k l b j := sum_comm
    _ = ∑ l, ∑ b, ∑ j, f i k l b j := sum_congr rfl fun _ _ => sum_comm

lemma five_add : sumFive (fun i k j l b => f i k j l b + g i k j l b) = sumFive f + sumFive g := by
  simp only [sumFive,sum_add_distrib]

lemma five_scale (c : ℤ) : sumFive (fun i k j l b => c * f i k j l b) = c * sumFive f := by
  simp only [sumFive,mul_sum]

variable {f g} in
lemma five_mono (p : ∀ i k j l b, f i k j l b ≤ g i k j l b) : sumFive f ≤ sumFive g :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => p _ _ _ _ _

end Sums

def isApart (G : _root_.SimpleGraph V) (i k j l : V) : Prop :=
  (i ≠ j ∧ i ≠ l ∧ k ≠ j ∧ k ≠ l) ∧ ¬ G.Adj i j ∧ ¬ G.Adj i l ∧ ¬ G.Adj k j ∧ ¬ G.Adj k l

instance (i k j l : V) : Decidable (isApart G i k j l) := by unfold isApart; infer_instance

def isOutside (i k j l b : V) : Prop := b ≠ i ∧ b ≠ k ∧ b ≠ j ∧ b ≠ l

instance (i k j l b : V) : Decidable (isOutside i k j l b) := by unfold isOutside; infer_instance

def isFree (G : _root_.SimpleGraph V) (i k j l b : V) : Prop :=
  isOutside i k j l b ∧ ¬ G.Adj i b ∧ ¬ G.Adj k b ∧ ¬ G.Adj j b ∧ ¬ G.Adj l b

instance (i k j l b : V) : Decidable (isFree G i k j l b) := by unfold isFree; infer_instance

lemma row_other {i k j l b : V} (e : ∑ c, meet G x i k j c ≤ 1)
    (o : meet G x i k j l = 1) (n : b ≠ l) : meet G x i k j b = 0 := by
  have t := add_le_sum (f := meet G x i k j) (fun c _ => meet_nonneg x i k j c) (mem_univ b)
    (mem_univ l) n
  have := meet_nonneg (G := G) x i k j b
  omega

lemma mate_blocks (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (a : G.Adj i j) :
    (∀ b, b ≠ l → meet G x i k j b = 0) ∧ ∀ b, b ≠ k → meet G x j l i b = 0 := by
  obtain ⟨o,q⟩ := meet_open h e
  refine ⟨fun b n => row_other (row_mate h o q.1 a) e n,fun b n => ?_⟩
  exact row_other (row_mate h q o.1 a.symm) (by rwa [meet_swap]) n

lemma frame_five (h : G.IsSRGWith 99 14 1 2) (x : V) :
    sumFive (fun i k j l b => if isApart G i k j l ∧ isFree G i k j l b then
      meet G x i k j l * penalty (readings G x i k j l b) else 0) ≤ 0 := by
  refine le_trans (le_of_eq ?_) (frame_sum h x)
  rw [sum_filter]
  let e : (V × V × V × V × V) ≃ (Fin 5 → V) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2]
      invFun := fun p => (p 0,p 1,p 2,p 3,p 4)
      left_inv := fun t => rfl
      right_inv := fun p => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type,sumFive]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun b _ => ?_
  change _ = if isFrame G x ![i,k,j,l,b] then
    meet G x i k j l * penalty (readings G x i k j l b) else 0
  by_cases f : isFrame G x ![i,k,j,l,b]
  · rw [ite_eq_left f,ite_eq_left]
    have n := f.2
    have g (s t : Fin 5) (m : s ≠ t) := n s t m
    exact ⟨⟨⟨(g 0 2 (by decide)).1,(g 0 3 (by decide)).1,(g 1 2 (by decide)).1,(g 1 3 (by decide)).1⟩,
      (g 0 2 (by decide)).2,(g 0 3 (by decide)).2,(g 1 2 (by decide)).2,(g 1 3 (by decide)).2⟩,
      ⟨(g 4 0 (by decide)).1,(g 4 1 (by decide)).1,(g 4 2 (by decide)).1,(g 4 3 (by decide)).1⟩,
      (g 0 4 (by decide)).2,(g 1 4 (by decide)).2,(g 2 4 (by decide)).2,(g 3 4 (by decide)).2⟩
  rw [ite_eq_right f]
  split_ifs with c
  swap
  · rfl
  rcases meet_cases (G := G) x i k j l with m|m
  · rw [m,zero_mul]
  obtain ⟨o,q⟩ := meet_open h m
  have nb : ¬ G.Adj x b := by
    intro a
    apply f
    obtain ⟨⟨⟨a1,a2,a3,a4⟩,a5,a6,a7,a8⟩,⟨b1,b2,b3,b4⟩,b5,b6,b7,b8⟩ := c
    have o1 := o.2.2.1
    have o2 := o.2.2.2
    have q1 := q.2.2.1
    have q2 := q.2.2.2
    constructor
    · intro s
      fin_cases s
      · exact o.1
      · exact o.2.1
      · exact q.1
      · exact q.2.1
      · exact a
    · intro s t n
      fin_cases s <;> fin_cases t <;> first
        | exact (n rfl).elim
        | (refine ⟨?_,?_⟩ <;> first
            | assumption
            | (apply Ne.symm; assumption)
            | (intro z; exact absurd z.symm (by assumption)))
  have z (i k c : V) : meet G x i k c b = 0 := meet_closed h fun o => nb o.2.1
  simp [readings,z,penalty]

lemma readings_first (h : G.IsSRGWith 99 14 1 2) (x i k j l b : V) :
    readings G x k i j l b = readings G x i k j l b := by
  simp only [readings,meet_first h x i k]
  ring

lemma readings_second (h : G.IsSRGWith 99 14 1 2) (x i k j l b : V) :
    readings G x i k l j b = readings G x i k j l b := by
  simp only [readings,meet_first h x j l]
  ring

lemma readings_swap (x i k j l b : V) : readings G x j l i k b = readings G x i k j l b := by
  simp only [readings]
  ring

lemma mate_unique (h : G.IsSRGWith 99 14 1 2) (a : G.Adj x i) (e : G.Adj x j) (f : G.Adj x l)
    (c : G.Adj i j) (d : G.Adj i l) : j = l := Diagonal.unique h a e c f d

def credit (r : ℤ) : ℤ := -r ^ 3 + 6 * r ^ 2 + 13 * r

noncomputable def pairLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  if isOutside i k j l b ∧ k ≠ l ∧ G.Adj i j then
    meet G x i k j l * (meet G x i k l b * meet G x j l k b) else 0

noncomputable def mateLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  if isApart G i k j l ∧ isOutside i k j l b ∧ G.Adj i b then
    meet G x i k j l * (if 1 ≤ readings G x i k j l b then 1 else 0) else 0

lemma pair_mate (h : G.IsSRGWith 99 14 1 2) (x i k j l b : V) :
    pairLoad G x i k j l b ≤ mateLoad G x i k l b j := by
  have n : 0 ≤ mateLoad G x i k l b j := by
    unfold mateLoad
    split_ifs <;> simp [meet_nonneg]
  unfold pairLoad
  split_ifs with c
  swap
  · exact n
  obtain ⟨⟨b1,b2,b3,b4⟩,kl,a⟩ := c
  rcases meet_cases (G := G) x i k j l with m|m
  · rw [m,zero_mul]; exact n
  rcases meet_cases (G := G) x i k l b with p|p
  · rw [p,zero_mul,mul_zero]; exact n
  rcases meet_cases (G := G) x j l k b with q|q
  · rw [q,mul_zero,mul_zero]; exact n
  obtain ⟨o,u⟩ := meet_open h m
  have v := (meet_open h p).2
  have w := (meet_open h q).2
  have s : isApart G i k l b := by
    refine ⟨⟨?_,b1.symm,kl,b2.symm⟩,?_,?_,?_,w.2.2.2⟩
    · rintro rfl; exact u.2.2.2 a.symm
    · exact fun e => u.2.2.1 (mate_unique h o.1 u.1 u.2.1 a e)
    · exact fun e => b3 (mate_unique h o.1 v.2.1 u.1 e a)
    · intro e
      have t := (mate_blocks h (i := k) (k := i) (j := l) (l := j)
        (by rwa [meet_first h,meet_second h]) e).1 b b3
      rw [meet_first h,p] at t
      exact one_ne_zero t
  have t : isOutside i k l b j :=
    ⟨a.ne.symm,fun e => o.2.2.2 (e ▸ a),u.2.2.1,b3.symm⟩
  have r : 1 ≤ readings G x i k l b j := by
    unfold readings
    rw [meet_second h x i k j l,m]
    have := meet_nonneg (G := G) x i k b j
    have := meet_nonneg (G := G) x l b i j
    have := meet_nonneg (G := G) x l b k j
    omega
  rw [mateLoad,ite_eq_left ⟨s,t,a⟩,p,m,q,ite_eq_left r]
  norm_num

lemma mate_readings (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (a : G.Adj i b) :
    0 ≤ readings G x i k j l b ∧ readings G x i k j l b ≤ 2 := by
  obtain ⟨p,q⟩ := meet_open h e
  have z : meet G x j l i b = 0 := meet_closed h fun t => t.2.2.2 a
  have i1 := meet_nonneg (G := G) x i k j b
  have i2 := meet_nonneg (G := G) x i k l b
  have i3 := meet_nonneg (G := G) x j l k b
  have j3 : meet G x j l k b ≤ 1 := by rcases meet_cases (G := G) x j l k b with t|t <;> omega
  refine ⟨by unfold readings; omega,?_⟩
  by_cases xb : G.Adj x b
  · have t := row_mate h p xb a
    have u := add_le_sum (f := meet G x i k b) (s := univ) (fun c _ => meet_nonneg x i k b c)
      (mem_univ j) (mem_univ l) q.2.2.1
    rw [meet_second h x i k j b,meet_second h x i k l b] at u
    unfold readings
    omega
  have y (c d s : V) : meet G x c d s b = 0 := meet_closed h fun t => xb t.2.1
  simp [readings,y]

def isDistinct (i k j l : V) : Prop := i ≠ j ∧ i ≠ l ∧ k ≠ j ∧ k ≠ l

instance (i k j l : V) : Decidable (isDistinct i k j l) := by unfold isDistinct; infer_instance

lemma mate_value (e : meet G x i k j l = 1) (c : isApart G i k j l)
    (d : isOutside i k j l b) (a : G.Adj i b) :
    mateLoad G x i k j l b = if 1 ≤ readings G x i k j l b then 1 else 0 := by
  rw [mateLoad,ite_eq_left ⟨c,d,a⟩,e,one_mul]

lemma tally_mate (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (c : isApart G i k j l)
    (d : isOutside i k j l b) (a : G.Adj i b) :
    9 * (readings G x i k j l b * (readings G x i k j l b - 1)) ≤
      credit (readings G x i k j l b) - 18 * mateLoad G x i k j l b := by
  rw [mate_value e c d a]
  obtain ⟨r,s⟩ := mate_readings h e a
  generalize readings G x i k j l b = q at *
  interval_cases q <;> norm_num [credit]

lemma tally_pair (h : G.IsSRGWith 99 14 1 2) (e : meet G x i k j l = 1) (c : isDistinct i k j l)
    (d : isOutside i k j l b) (a : G.Adj i j) :
    9 * (readings G x i k j l b * (readings G x i k j l b - 1)) ≤ 18 * pairLoad G x i k j l b := by
  obtain ⟨p,q⟩ := mate_blocks h e a
  rw [pairLoad,ite_eq_left ⟨d,c.2.2.2,a⟩,e,readings,p b d.2.2.2,q b d.2.1]
  rcases meet_cases (G := G) x i k l b with t|t <;> rcases meet_cases (G := G) x j l k b with u|u <;>
    rw [t,u] <;> norm_num

lemma pair_nonneg (x i k j l b : V) : 0 ≤ pairLoad G x i k j l b := by
  unfold pairLoad
  split_ifs
  · exact mul_nonneg (meet_nonneg _ _ _ _ _) (mul_nonneg (meet_nonneg _ _ _ _ _) (meet_nonneg _ _ _ _ _))
  exact le_rfl

noncomputable def pairLoads (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  pairLoad G x i k j l b + pairLoad G x k i j l b + pairLoad G x i k l j b + pairLoad G x k i l j b

noncomputable def mateLoads (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x i k j l b : V) : ℤ :=
  mateLoad G x i k j l b + mateLoad G x k i j l b + mateLoad G x j l i k b + mateLoad G x l j i k b

lemma mate_zero (n : ¬ G.Adj i b) : mateLoad G x i k j l b = 0 := by
  rw [mateLoad,ite_eq_right fun t => n t.2.2]

lemma load_zero (n : ¬ G.Adj i j) : pairLoad G x i k j l b = 0 := by
  rw [pairLoad,ite_eq_right fun t => n t.2.2]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isApart.first (t : isApart G i k j l) : isApart G k i j l :=
  ⟨⟨t.1.2.2.1,t.1.2.2.2,t.1.1,t.1.2.1⟩,t.2.2.2.1,t.2.2.2.2,t.2.1,t.2.2.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma isApart.swap (t : isApart G i k j l) : isApart G j l i k :=
  ⟨⟨t.1.1.symm,t.1.2.2.1.symm,t.1.2.1.symm,t.1.2.2.2.symm⟩,fun a => t.2.1 a.symm,
    fun a => t.2.2.2.1 a.symm,fun a => t.2.2.1 a.symm,fun a => t.2.2.2.2 a.symm⟩

omit [Fintype V] [DecidableEq V] in
lemma isOutside.first (t : isOutside i k j l b) : isOutside k i j l b := ⟨t.2.1,t.1,t.2.2⟩

omit [Fintype V] [DecidableEq V] in
lemma isOutside.swap (t : isOutside i k j l b) : isOutside j l i k b := ⟨t.2.2.1,t.2.2.2,t.1,t.2.1⟩

lemma mates_zero (n : ¬ (isApart G i k j l ∧ isOutside i k j l b)) : mateLoads G x i k j l b = 0 := by
  rw [mateLoads,mateLoad,ite_eq_right fun t => n ⟨t.1,t.2.1⟩,mateLoad,
    ite_eq_right fun t => n ⟨t.1.first,t.2.1.first⟩,mateLoad,
    ite_eq_right fun t => n ⟨t.1.swap,t.2.1.swap⟩,mateLoad,
    ite_eq_right fun t => n ⟨t.1.first.swap,t.2.1.first.swap⟩]
  norm_num

lemma tally_point (h : G.IsSRGWith 99 14 1 2) (x i k j l b : V) :
    (if isOutside i k j l b ∧ isDistinct i k j l then
      meet G x i k j l * (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) ≤
      (if isApart G i k j l ∧ isFree G i k j l b then
        meet G x i k j l * penalty (readings G x i k j l b) else 0) +
      (if isApart G i k j l ∧ isOutside i k j l b then
        meet G x i k j l * credit (readings G x i k j l b) else 0) +
      18 * pairLoads G x i k j l b - 18 * mateLoads G x i k j l b := by
  have pn1 := pair_nonneg (G := G) x i k j l b
  have pn2 := pair_nonneg (G := G) x k i j l b
  have pn3 := pair_nonneg (G := G) x i k l j b
  have pn4 := pair_nonneg (G := G) x k i l j b
  rcases meet_cases (G := G) x i k j l with m|m
  · have e1 : pairLoads G x i k j l b = 0 := by
      simp [pairLoads,pairLoad,meet_first h x i k,meet_second h x _ _ j l,m]
    have e2 : mateLoads G x i k j l b = 0 := by
      simp [mateLoads,mateLoad,meet_first h x i k,meet_first h x j l,meet_swap,m]
    rw [e1,e2,m]
    simp
  obtain ⟨o,q⟩ := meet_open h m
  by_cases c : isOutside i k j l b ∧ isDistinct i k j l
  swap
  · have n : ¬ (isApart G i k j l ∧ isOutside i k j l b) := fun t => c ⟨t.2,t.1.1⟩
    have n' : ¬ (isApart G i k j l ∧ isFree G i k j l b) := fun t => n ⟨t.1,t.2.1⟩
    rw [ite_eq_right c,ite_eq_right n,ite_eq_right n',mates_zero n]
    unfold pairLoads
    linarith
  obtain ⟨d,e⟩ := c
  rw [ite_eq_left ⟨d,e⟩,m,one_mul,one_mul,one_mul]
  have m1 : meet G x k i j l = 1 := by rw [meet_first h,m]
  have m2 : meet G x i k l j = 1 := by rw [meet_second h,m]
  have m3 : meet G x k i l j = 1 := by rw [meet_second h,m1]
  have m4 : meet G x j l i k = 1 := by rw [meet_swap,m]
  have m5 : meet G x l j i k = 1 := by rw [meet_first h,m4]
  by_cases a : isApart G i k j l
  · have e1 : pairLoads G x i k j l b = 0 := by
      rw [pairLoads,load_zero a.2.1,load_zero a.2.2.2.1,load_zero a.2.2.1,load_zero a.2.2.2.2]
      norm_num
    rw [ite_eq_left (show isApart G i k j l ∧ isOutside i k j l b from ⟨a,d⟩),e1]
    by_cases f : isFree G i k j l b
    · rw [ite_eq_left (show isApart G i k j l ∧ isFree G i k j l b from ⟨a,f⟩),
        mateLoads,mate_zero f.2.1,mate_zero f.2.2.1,mate_zero f.2.2.2.1,mate_zero f.2.2.2.2]
      unfold penalty credit
      apply le_of_eq
      ring
    rw [ite_eq_right fun t => f t.2]
    have g : G.Adj i b ∨ G.Adj k b ∨ G.Adj j b ∨ G.Adj l b := by
      by_contra n
      push Not at n
      exact f ⟨d,n.1,n.2.1,n.2.2.1,n.2.2.2⟩
    by_cases xb : G.Adj x b
    swap
    · have y (c d s : V) : meet G x c d s b = 0 := meet_closed h fun t => xb t.2.1
      have r (c d s t : V) : readings G x c d s t b = 0 := by simp [readings,y]
      simp [mateLoads,mateLoad,r,credit]
    have u {s t : V} (p : G.Adj x s) (r : G.Adj x t) (n : s ≠ t) (w : G.Adj s b) : ¬ G.Adj t b :=
      fun z => n (Diagonal.unique h xb p w.symm r z.symm)
    rcases g with g|g|g|g
    · have t := tally_mate h m a d g
      rw [mateLoads,mate_zero (u o.1 o.2.1 o.2.2.1 g),mate_zero (u o.1 q.1 e.1 g),
        mate_zero (u o.1 q.2.1 e.2.1 g)]
      linarith
    · have t := tally_mate h m1 a.first d.first g
      rw [readings_first h] at t
      rw [mateLoads,mate_zero (u o.2.1 o.1 o.2.2.1.symm g),mate_zero (u o.2.1 q.1 e.2.2.1 g),
        mate_zero (u o.2.1 q.2.1 e.2.2.2 g)]
      linarith
    · have t := tally_mate h m4 a.swap d.swap g
      rw [readings_swap] at t
      rw [mateLoads,mate_zero (u q.1 o.1 e.1.symm g),mate_zero (u q.1 o.2.1 e.2.2.1.symm g),
        mate_zero (u q.1 q.2.1 q.2.2.1 g)]
      linarith
    · have t := tally_mate h m5 a.swap.first d.swap.first g
      rw [readings_first h,readings_swap] at t
      rw [mateLoads,mate_zero (u q.2.1 o.1 e.2.1.symm g),mate_zero (u q.2.1 o.2.1 e.2.2.2.symm g),
        mate_zero (u q.2.1 q.1 q.2.2.1.symm g)]
      linarith
  rw [ite_eq_right fun t => a t.1,ite_eq_right fun t => a t.1,mates_zero fun t => a t.1]
  have g : G.Adj i j ∨ G.Adj i l ∨ G.Adj k j ∨ G.Adj k l := by
    by_contra n
    push Not at n
    exact a ⟨e,n⟩
  unfold pairLoads
  rcases g with g|g|g|g
  · linarith [tally_pair h m e d g]
  · have t := tally_pair h m2 ⟨e.2.1,e.1,e.2.2.2,e.2.2.1⟩ ⟨d.1,d.2.1,d.2.2.2,d.2.2.1⟩ g
    rw [readings_second h] at t
    linarith
  · have t := tally_pair h m1 ⟨e.2.2.1,e.2.2.2,e.1,e.2.1⟩ d.first g
    rw [readings_first h] at t
    linarith
  · have t := tally_pair h m3 ⟨e.2.2.2,e.2.2.1,e.2.1,e.1⟩ ⟨d.2.1,d.1,d.2.2.2,d.2.2.1⟩ g
    rw [readings_second h,readings_first h] at t
    linarith

theorem tally_apart (h : G.IsSRGWith 99 14 1 2) (x : V) :
    sumFive (fun i k j l b => if isOutside i k j l b ∧ isDistinct i k j l then
      meet G x i k j l * (9 * (readings G x i k j l b * (readings G x i k j l b - 1))) else 0) ≤
    sumFive (fun i k j l b => if isApart G i k j l ∧ isOutside i k j l b then
      meet G x i k j l * credit (readings G x i k j l b) else 0) := by
  refine (five_mono (tally_point h x)).trans ?_
  have p : sumFive (pairLoads G x) = 4 * sumFive (pairLoad G x) := by
    unfold pairLoads
    rw [five_add,five_add,five_add,five_first (pairLoad G x),five_second (pairLoad G x),
      five_first (fun i k j l b => pairLoad G x i k l j b),five_second (pairLoad G x)]
    ring
  have q : sumFive (mateLoads G x) = 4 * sumFive (mateLoad G x) := by
    unfold mateLoads
    rw [five_add,five_add,five_add,five_first (mateLoad G x),five_swap (mateLoad G x),
      five_swap (fun i k j l b => mateLoad G x k i j l b),five_first (mateLoad G x)]
    ring
  have r : sumFive (pairLoad G x) ≤ sumFive (mateLoad G x) := by
    rw [← five_cycle (mateLoad G x)]
    exact five_mono (pair_mate h x)
  have s (f g u v : V → V → V → V → V → ℤ) : sumFive (fun i k j l b =>
      f i k j l b + g i k j l b + 18 * u i k j l b - 18 * v i k j l b) =
      sumFive f + sumFive g + 18 * sumFive u - 18 * sumFive v := by
    simp only [sumFive,sum_add_distrib,sum_sub_distrib,mul_sum]
  rw [s,p,q]
  linarith [frame_five h x]

end Conway99.Correspondence
