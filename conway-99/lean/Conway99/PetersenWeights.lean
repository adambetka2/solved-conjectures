module

public import Conway99.DenseSets

@[expose] public section
set_option autoImplicit false

namespace Conway99.Petersen

open Finset

def near : Fin 10 → Fin 3 → Fin 10 :=
  ![![7,8,9],![5,6,9],![4,6,8],![4,5,7],![2,3,9],![1,3,8],![1,2,7],![0,3,6],![0,2,5],![0,1,4]]

def pairSum (f : Fin 10 → Fin 10 → ℤ) : ℤ := ∑ i, ∑ s, f i (near i s)

def penalty (m : ℤ) : ℤ := m ^ 3 + 3 * m ^ 2 - 22 * m

lemma sum_ten (f : Fin 10 → ℤ) : ∑ i, f i =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc,univ_eq_empty,sum_empty,zero_add]
  rfl

lemma pair_expand (f : Fin 10 → Fin 10 → ℤ) : pairSum f =
    (f 0 7 + f 0 8 + f 0 9) + (f 1 5 + f 1 6 + f 1 9) + (f 2 4 + f 2 6 + f 2 8) +
    (f 3 4 + f 3 5 + f 3 7) + (f 4 2 + f 4 3 + f 4 9) + (f 5 1 + f 5 3 + f 5 8) +
    (f 6 1 + f 6 2 + f 6 7) + (f 7 0 + f 7 3 + f 7 6) + (f 8 0 + f 8 2 + f 8 5) +
    (f 9 0 + f 9 1 + f 9 4) := by
  unfold pairSum
  rw [sum_ten]
  simp only [Fin.sum_univ_three]
  rfl

lemma pair_add (f g : Fin 10 → Fin 10 → ℤ) :
    pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  simp [pairSum,sum_add_distrib]

lemma pair_sub (f g : Fin 10 → Fin 10 → ℤ) :
    pairSum (fun i j => f i j - g i j) = pairSum f - pairSum g := by
  simp [pairSum,sum_sub_distrib]

lemma pair_scale (c : ℤ) (f : Fin 10 → Fin 10 → ℤ) :
    pairSum (fun i j => c * f i j) = c * pairSum f := by
  simp [pairSum,mul_sum]

lemma pair_mono {f g : Fin 10 → Fin 10 → ℤ} (p : ∀ i s, f i (near i s) ≤ g i (near i s)) :
    pairSum f ≤ pairSum g := sum_le_sum fun i _ => sum_le_sum fun s _ => p i s

lemma pair_left (f : Fin 10 → ℤ) : pairSum (fun i _ => f i) = 3 * ∑ i, f i := by
  simp [pairSum,mul_sum]

lemma pair_swap (f : Fin 10 → Fin 10 → ℤ) : pairSum (fun i j => f j i) = pairSum f := by
  rw [pair_expand,pair_expand]
  ring

lemma pair_right (f : Fin 10 → ℤ) : pairSum (fun _ j => f j) = 3 * ∑ i, f i := by
  rw [← pair_left f]
  exact pair_swap fun i _ => f i

lemma pair_even (f : Fin 10 → Fin 10 → ℤ) (s : ∀ i j, f i j = f j i) : ∃ k, pairSum f = 2 * k := by
  refine ⟨f 0 7 + f 0 8 + f 0 9 + f 1 5 + f 1 6 + f 1 9 + f 2 4 + f 2 6 + f 2 8 + f 3 4 + f 3 5 +
    f 3 7 + f 4 9 + f 5 8 + f 6 7,?_⟩
  rw [pair_expand]
  linarith [s 0 7,s 0 8,s 0 9,s 1 5,s 1 6,s 1 9,s 2 4,s 2 6,s 2 8,s 3 4,s 3 5,s 3 7,s 4 9,s 5 8,s 6 7]

lemma pair_square (y : Fin 10 → ℤ) :
    ∑ i, (5 * y i - 5 * ∑ s, y (near i s) + ∑ j, y j) ^ 2 =
      15 * (5 * ∑ i, y i ^ 2 - 5 * pairSum (fun i j => y i * y j) + (∑ i, y i) ^ 2) := by
  rw [pair_expand,sum_ten,sum_ten,sum_ten]
  simp only [Fin.sum_univ_three]
  change (5 * y 0 - 5 * (y 7 + y 8 + y 9) + _) ^ 2 + (5 * y 1 - 5 * (y 5 + y 6 + y 9) + _) ^ 2 +
    (5 * y 2 - 5 * (y 4 + y 6 + y 8) + _) ^ 2 + (5 * y 3 - 5 * (y 4 + y 5 + y 7) + _) ^ 2 +
    (5 * y 4 - 5 * (y 2 + y 3 + y 9) + _) ^ 2 + (5 * y 5 - 5 * (y 1 + y 3 + y 8) + _) ^ 2 +
    (5 * y 6 - 5 * (y 1 + y 2 + y 7) + _) ^ 2 + (5 * y 7 - 5 * (y 0 + y 3 + y 6) + _) ^ 2 +
    (5 * y 8 - 5 * (y 0 + y 2 + y 5) + _) ^ 2 + (5 * y 9 - 5 * (y 0 + y 1 + y 4) + _) ^ 2 = _
  ring

lemma near_back : ∀ i s, ∃ t, near (near i s) t = i := by decide

def mark (c : ℤ) (d : Fin 10 → ℤ) (i : Fin 10) : ℤ := if d i = c then 1 else 0

section Weights

variable {b : Fin 10 → Fin 10 → ℤ}

def degree (b : Fin 10 → Fin 10 → ℤ) (i : Fin 10) : ℤ := ∑ s, b i (near i s)

lemma degree_bounds (z : ∀ i j, b i j = 0 ∨ b i j = 1) (i : Fin 10) :
    0 ≤ degree b i ∧ degree b i ≤ 3 ∧ (∀ s, degree b i = 3 → b i (near i s) = 1) ∧
      ∀ s, b i (near i s) = 1 → 1 ≤ degree b i := by
  have x := z i (near i 0)
  have y := z i (near i 1)
  have w := z i (near i 2)
  simp only [degree,Fin.sum_univ_three]
  refine ⟨by omega,by omega,fun s e => ?_,fun s e => ?_⟩
  · match s with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  · match s with
    | 0 => omega
    | 1 => omega
    | 2 => omega

lemma pair_facts (s : ∀ i j, b i j = b j i) (z : ∀ i j, b i j = 0 ∨ b i j = 1) (i : Fin 10)
    (t : Fin 3) : 0 ≤ degree b i ∧ degree b i ≤ 3 ∧ 0 ≤ degree b (near i t) ∧
      degree b (near i t) ≤ 3 ∧ (degree b i = 3 → b i (near i t) = 1) ∧
      (degree b (near i t) = 3 → b i (near i t) = 1) ∧ (b i (near i t) = 1 → 1 ≤ degree b i) ∧
      (b i (near i t) = 1 → 1 ≤ degree b (near i t)) := by
  obtain ⟨r,e⟩ := near_back i t
  have x := degree_bounds z i
  have y := degree_bounds z (near i t)
  have u := y.2.2.1 r
  have v := y.2.2.2 r
  rw [e,s] at u v
  exact ⟨x.1,x.2.1,y.1,y.2.1,x.2.2.1 t,u,x.2.2.2 t,v⟩

lemma point_first {x y c : ℤ} (i : 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 ∧ (x = 3 → c = 1) ∧
    (y = 3 → c = 1) ∧ (c = 1 → 1 ≤ x) ∧ (c = 1 → 1 ≤ y)) (z : c = 0 ∨ c = 1) :
    c * penalty (x + y - 2) ≤ 48 * ((if x = 3 then 1 else 0) * if y = 3 then 1 else 0) -
      12 * (if x = 3 then 1 else 0) - 12 * (if y = 3 then 1 else 0) := by
  obtain ⟨a,b,d,e,f,g,j,k⟩ := i
  rcases z with rfl|rfl
  · rw [ite_eq_right (by omega : ¬ x = 3),ite_eq_right (by omega : ¬ y = 3)]
    norm_num
  have m := j rfl
  have n := k rfl
  interval_cases x <;> interval_cases y <;> norm_num [penalty]

lemma point_second {x y c : ℤ} (i : 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 ∧ (x = 3 → c = 1) ∧
    (y = 3 → c = 1) ∧ (c = 1 → 1 ≤ x) ∧ (c = 1 → 1 ≤ y)) (z : c = 0 ∨ c = 1) :
    c * penalty (x + y - 2) ≤ 48 * ((if x = 3 then 1 else 0) * if y = 3 then 1 else 0) -
      12 * (if x = 3 then 1 else 0) - 12 * (if y = 3 then 1 else 0) -
      12 * ((if x = 3 then 1 else 0) * if y = 1 then 1 else 0) -
      12 * ((if x = 1 then 1 else 0) * if y = 3 then 1 else 0) := by
  obtain ⟨a,b,d,e,f,g,j,k⟩ := i
  rcases z with rfl|rfl
  · rw [ite_eq_right (by omega : ¬ x = 3),ite_eq_right (by omega : ¬ y = 3)]
    norm_num
  have m := j rfl
  have n := k rfl
  interval_cases x <;> interval_cases y <;> norm_num [penalty]

lemma point_third {x y c : ℤ} (i : 0 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 3 ∧ (x = 3 → c = 1) ∧
    (y = 3 → c = 1) ∧ (c = 1 → 1 ≤ x) ∧ (c = 1 → 1 ≤ y)) (z : c = 0 ∨ c = 1)
    (w : c = 1 → x ≠ 3 → y ≠ 3 → x = 2 ∧ y = 2) :
    c * penalty (x + y - 2) ≤ 48 * ((if x = 3 then 1 else 0) * if y = 3 then 1 else 0) -
      12 * (if x = 3 then 1 else 0) - 12 * (if y = 3 then 1 else 0) -
      12 * ((if x = 3 then 1 else 0) * if y = 1 then 1 else 0) -
      12 * ((if x = 1 then 1 else 0) * if y = 3 then 1 else 0) -
      24 * (c * ((1 - if x = 3 then 1 else 0) * (1 - if y = 3 then 1 else 0))) := by
  obtain ⟨a,b,d,e,f,g,j,k⟩ := i
  rcases z with rfl|rfl
  · rw [ite_eq_right (by omega : ¬ x = 3),ite_eq_right (by omega : ¬ y = 3)]
    norm_num
  have m := j rfl
  have n := k rfl
  have l := w rfl
  interval_cases x <;> interval_cases y <;> first | (norm_num [penalty]; done) | (exfalso; omega)

lemma mark_square (y : Fin 10 → ℤ) (o : ∀ i, y i = 0 ∨ y i = 1) : ∑ i, y i ^ 2 = ∑ i, y i :=
  sum_congr rfl fun i _ => by rcases o i with e|e <;> rw [e] <;> norm_num

lemma pair_ceiling (y : Fin 10 → ℤ) (o : ∀ i, y i = 0 ∨ y i = 1) :
    5 * pairSum (fun i j => y i * y j) ≤ 5 * ∑ i, y i + (∑ i, y i) ^ 2 := by
  have t := pair_square y
  have n : 0 ≤ ∑ i, (5 * y i - 5 * ∑ s, y (near i s) + ∑ j, y j) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [t,mark_square y o] at n
  linarith

lemma pair_equality (y : Fin 10 → ℤ) (o : ∀ i, y i = 0 ∨ y i = 1)
    (e : 5 * pairSum (fun i j => y i * y j) = 5 * ∑ i, y i + (∑ i, y i) ^ 2) (i : Fin 10) :
    5 * y i - 5 * ∑ s, y (near i s) + ∑ j, y j = 0 := by
  have t := pair_square y
  rw [mark_square y o,show 5 * ∑ i, y i - 5 * pairSum (fun i j => y i * y j) + (∑ i, y i) ^ 2 = 0 by
    linarith,mul_zero] at t
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp t i (mem_univ i))

theorem petersen_weights (s : ∀ i j, b i j = b j i) (z : ∀ i j, b i j = 0 ∨ b i j = 1)
    (e : ∑ i, (degree b i ^ 2 + 2 * degree b i) ≤ 108) :
    pairSum (fun i j => b i j * penalty (degree b i + degree b j - 2)) ≤ 0 := by
  let d := degree b
  let T := mark 3 d
  let D := mark 1 d
  let W := mark 2 d
  let u (i : Fin 10) : ℤ := 1 - T i
  have tz (i : Fin 10) : T i = 0 ∨ T i = 1 := by
    change (if d i = 3 then (1 : ℤ) else 0) = 0 ∨ (if d i = 3 then (1 : ℤ) else 0) = 1
    split <;> simp
  have uo (i : Fin 10) : u i = 0 ∨ u i = 1 := by
    have := tz i
    change 1 - T i = 0 ∨ 1 - T i = 1
    omega
  obtain ⟨k,ke⟩ := pair_even (fun i j => T i * T j) fun i j => mul_comm _ _
  have kc := pair_ceiling T tz
  have tn : 0 ≤ ∑ i, T i := sum_nonneg fun i _ => by have := tz i; omega
  have us : ∑ i, u i = 10 - ∑ i, T i := by simp [u]
  have uc := pair_ceiling u uo
  have ue : pairSum (fun i j => u i * u j) = 30 - 6 * ∑ i, T i + pairSum (fun i j => T i * T j) := by
    have r : (fun i j => u i * u j) = fun i j => ((1 - T i) - T j) + T i * T j := by
      funext i j; simp only [u]; ring
    rw [r,pair_add,pair_sub,pair_left,pair_right]
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
    norm_num
    ring
  have f := pair_facts s z
  by_cases few : ∑ i, T i ≤ 4
  · have t := pair_mono (f := fun i j => b i j * penalty (d i + d j - 2))
      (g := fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j)
      fun i r => point_first (f i r) (z i (near i r))
    have v : pairSum (fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j) =
        48 * pairSum (fun i j => T i * T j) - 72 * ∑ i, T i := by
      rw [pair_sub,pair_sub,pair_scale,pair_left (fun i => 12 * T i),pair_right (fun i => 12 * T i),
        ← mul_sum]
      ring
    rw [v] at t
    refine t.trans ?_
    rw [ke] at kc ⊢
    generalize ∑ i, T i = n at *
    interval_cases n <;> omega
  have m1 (i : Fin 10) (r : Fin 3) : 1 - b i (near i r) ≤ u i * u (near i r) := by
    have v := f i r
    have w := z i (near i r)
    change _ ≤ (1 - if d i = 3 then 1 else 0) * (1 - if d (near i r) = 3 then 1 else 0)
    by_cases x : d i = 3
    · have := v.2.2.2.2.1 x; simp [x,this]
    by_cases y : d (near i r) = 3
    · have := v.2.2.2.2.2.1 y; simp [y,this]
    rw [ite_eq_right x,ite_eq_right y]
    omega
  have m2 : pairSum (fun i j => 1 - b i j) ≤ pairSum (fun i j => u i * u j) :=
    pair_mono m1
  have m3 : pairSum (fun i j => 1 - b i j) = 30 - ∑ i, d i := by
    rw [pair_sub,pair_left (fun _ => 1)]
    simp [pairSum,d,degree]
  obtain ⟨l,le⟩ := pair_even (fun i j => 1 - b i j) fun i j => by rw [s i j]
  have ld : ∑ i, (15 - 5 * (3 - d i) - 2 * u i) ≤ 108 := by
    refine (sum_le_sum fun i _ => ?_).trans e
    have v := degree_bounds z i
    change 15 - 5 * (3 - degree b i) - 2 * (1 - if degree b i = 3 then 1 else 0) ≤ _
    obtain ⟨x,y,_,_⟩ := v
    interval_cases degree b i <;> norm_num
  have ls : ∑ i, (15 - 5 * (3 - d i) - 2 * u i) = 5 * ∑ i, d i - 2 * ∑ i, u i := by
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [ls] at ld
  have five : ∑ i, T i = 5 := by
    by_contra n
    have g : 6 ≤ ∑ i, T i := by omega
    rw [ue] at uc
    have r : ∑ i, T i ≤ 10 := by
      have := sum_nonneg (s := univ) fun i _ => show 0 ≤ u i by have := uo i; omega
      omega
    rw [us] at uc ld
    rw [ue] at m2
    rw [m3] at m2 le
    clear n
    generalize ∑ i, T i = c at *
    generalize ∑ i, d i = q at *
    interval_cases c <;> omega
  rw [five] at us ue kc
  rw [us] at uc ld
  rw [m3] at m2 le
  have ds : ∑ i, d i = 3 * ∑ i, T i + 2 * ∑ i, W i + ∑ i, D i := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have v := degree_bounds z i
    change degree b i = 3 * (if degree b i = 3 then 1 else 0) + 2 * (if degree b i = 2 then 1 else 0)
      + if degree b i = 1 then 1 else 0
    obtain ⟨x,y,_,_⟩ := v
    interval_cases degree b i <;> norm_num
  rw [five] at ds
  have dd : pairSum (fun i j => b i j * D j) = ∑ i, D i := by
    rw [← pair_swap]
    have r (i : Fin 10) : ∑ t, b (near i t) i * D i = D i := by
      rw [← sum_mul,show ∑ t, b (near i t) i = d i from sum_congr rfl fun t _ => s _ _]
      change d i * (if d i = 1 then 1 else 0) = if d i = 1 then 1 else 0
      split <;> simp_all
    exact sum_congr rfl fun i _ => r i
  have wn : 0 ≤ ∑ i, W i := sum_nonneg fun i _ => by
    change (0 : ℤ) ≤ if d i = 2 then 1 else 0
    split <;> norm_num
  have dn : 0 ≤ ∑ i, D i := sum_nonneg fun i _ => by
    change (0 : ℤ) ≤ if d i = 1 then 1 else 0
    split <;> norm_num
  have sp : pairSum (fun i j => D i * T j) = pairSum fun i j => T i * D j := by
    rw [← pair_swap]
    exact congrArg pairSum (funext fun i => funext fun j => mul_comm _ _)
  rw [ke] at kc ue
  have kk : k = 4 ∨ k = 5 := by omega
  rcases kk with rfl|rfl
  · have t := pair_mono (f := fun i j => b i j * penalty (d i + d j - 2))
      (g := fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j - 12 * (T i * D j) - 12 * (D i * T j))
      fun i r => point_second (f i r) (z i (near i r))
    have v : pairSum (fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j - 12 * (T i * D j) -
        12 * (D i * T j)) = 48 * pairSum (fun i j => T i * T j) - 72 * ∑ i, T i -
          24 * pairSum (fun i j => T i * D j) := by
      rw [pair_sub,pair_sub,pair_sub,pair_sub,pair_scale,pair_left (fun i => 12 * T i),
        pair_right (fun i => 12 * T i),pair_scale,pair_scale,sp,← mul_sum]
      ring
    have a := pair_mono (f := fun i j => b i j * D j)
      (g := fun i j => T i * D j + (u i * u j - (1 - b i j))) fun i r => by
        have x := m1 i r
        have y := z i (near i r)
        have w := tz i
        have g : D (near i r) = 0 ∨ D (near i r) = 1 := by
          change (if _ then (1 : ℤ) else 0) = 0 ∨ (if _ then (1 : ℤ) else 0) = 1
          split <;> simp
        have q : D (near i r) = 1 → u (near i r) = 1 := by
          change (if d (near i r) = 1 then (1 : ℤ) else 0) = 1 → 1 - (if d (near i r) = 3 then 1 else 0) = 1
          intro p
          have : d (near i r) = 1 := by by_contra n; simp [n] at p
          simp [this]
        rcases g with g|g
        · rw [g]; simp only [mul_zero,zero_add]; linarith
        rw [g,q g]
        change _ ≤ T i * 1 + ((1 - T i) * 1 - _)
        linarith
    rw [pair_add,pair_sub,dd,m3,ue] at a
    rw [v,ke,five] at t
    refine t.trans ?_
    omega
  have eq := pair_equality u uo (by rw [ue,us]; norm_num)
  rw [us] at eq
  have ex (i : Fin 10) (r : Fin 3) (p : b i (near i r) = 1) (x : d i ≠ 3) (y : d (near i r) ≠ 3) :
      d i = 2 := by
    have g := eq i
    have ui : u i = 1 := by change 1 - (if d i = 3 then 1 else 0) = 1; simp [x]
    have w (t : Fin 3) := m1 i t
    have n (t : Fin 3) := z i (near i t)
    have o (t : Fin 3) := uo (near i t)
    have ur : u (near i r) = 1 := by change 1 - (if d (near i r) = 3 then 1 else 0) = 1; simp [y]
    have bd := degree_bounds z i
    have dv : d i = b i (near i 0) + b i (near i 1) + b i (near i 2) := by
      change degree b i = _
      rw [degree,Fin.sum_univ_three]
    rw [ui,Fin.sum_univ_three] at g
    have w0 := w 0
    have w1 := w 1
    have w2 := w 2
    rw [ui,one_mul] at w0 w1 w2
    have := bd.2.1
    have n0 := n 0
    have n1 := n 1
    have n2 := n 2
    have o0 := o 0
    have o1 := o 1
    have o2 := o 2
    change d i ≤ 3 at this
    match r with
    | 0 => omega
    | 1 => omega
    | 2 => omega
  have back (i : Fin 10) (r : Fin 3) (p : b i (near i r) = 1) (x : d i ≠ 3) (y : d (near i r) ≠ 3) :
      d (near i r) = 2 := by
    obtain ⟨t,q⟩ := near_back i r
    exact ex (near i r) t (by rw [q,s]; exact p) y (by rw [q]; exact x)
  have t := pair_mono (f := fun i j => b i j * penalty (d i + d j - 2))
    (g := fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j - 12 * (T i * D j) - 12 * (D i * T j) -
      24 * (b i j * (u i * u j)))
    fun i r => point_third (f i r) (z i (near i r)) fun p x y => ⟨ex i r p x y,back i r p x y⟩
  have v : pairSum (fun i j => 48 * (T i * T j) - 12 * T i - 12 * T j - 12 * (T i * D j) -
      12 * (D i * T j) - 24 * (b i j * (u i * u j))) = 48 * pairSum (fun i j => T i * T j) -
        72 * ∑ i, T i - 24 * pairSum (fun i j => T i * D j) -
          24 * pairSum (fun i j => b i j * (u i * u j)) := by
    rw [pair_sub,pair_sub,pair_sub,pair_sub,pair_sub,pair_scale,pair_left (fun i => 12 * T i),
      pair_right (fun i => 12 * T i),pair_scale,pair_scale,pair_scale,sp,← mul_sum]
    ring
  have bu : pairSum (fun i j => u i * u j - (1 - b i j)) ≤ pairSum fun i j => b i j * (u i * u j) :=
    pair_mono fun i r => by
      have x := m1 i r
      rcases z i (near i r) with y|y <;> rw [y] at x ⊢
      · have := uo i
        have := uo (near i r)
        have : u i * u (near i r) ≤ 1 := by
          rcases uo i with p|p <;> rcases uo (near i r) with q|q <;> rw [p,q] <;> norm_num
        linarith
      linarith
  have a := pair_mono (f := fun i j => b i j * D j) (g := fun i j => T i * D j) fun i r => by
    change _ * (if d (near i r) = 1 then 1 else 0) ≤ (if d i = 3 then 1 else 0) * (if d (near i r) = 1 then 1 else 0)
    by_cases p : d (near i r) = 1
    · rw [ite_eq_left p,mul_one,mul_one]
      by_cases q : d i = 3
      · rw [ite_eq_left q]; have := z i (near i r); omega
      rw [ite_eq_right q]
      rcases z i (near i r) with y|y
      · exact y.le
      have := back i r y q (by omega)
      omega
    rw [ite_eq_right p]
    simp
  have cover : 10 = ∑ i, T i + ∑ i, W i + ∑ i, D i := by
    rw [← sum_add_distrib,← sum_add_distrib]
    have : (10 : ℤ) = ∑ _i : Fin 10, 1 := by simp
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    have bd := degree_bounds z i
    have pos : 1 ≤ d i := by
      by_contra n
      have g := eq i
      have ui : u i = 1 := by
        change 1 - (if d i = 3 then 1 else 0) = 1
        rw [ite_eq_right (by omega)]; norm_num
      rw [ui,Fin.sum_univ_three] at g
      have w0 := m1 i 0
      have w1 := m1 i 1
      have w2 := m1 i 2
      rw [ui,one_mul] at w0 w1 w2
      have dv : d i = b i (near i 0) + b i (near i 1) + b i (near i 2) := by
        change degree b i = _
        rw [degree,Fin.sum_univ_three]
      have n0 := z i (near i 0)
      have n1 := z i (near i 1)
      have n2 := z i (near i 2)
      omega
    have le3 : d i ≤ 3 := bd.2.1
    change 1 = (if d i = 3 then 1 else 0) + (if d i = 2 then 1 else 0) + if d i = 1 then 1 else 0
    generalize d i = q at *
    interval_cases q <;> norm_num
  rw [five] at cover
  rw [pair_sub,m3,ue] at bu
  rw [dd] at a
  rw [v,ke,five] at t
  refine t.trans ?_
  omega

end Weights

end Conway99.Petersen
