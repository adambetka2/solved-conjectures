module

public import Conway99.SixSearch

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SixSearch

open Finset

theorem uadd_eq (c v : ℕ) : uadd c v = if c < 2 then v else 0 := by
  simp [uadd, isU, Bool.cond_eq_ite]

theorem xadd_eq (c v : ℕ) : xadd c v = if 2 ≤ c ∧ c < 6 then v else 0 := by
  simp [xadd, isX, Bool.cond_eq_ite]

theorem tq_eq (a b : ℕ) :
    tq a b = (if a = b then 24 else 12) - (if a < 2 ∧ b < 2 then 6 else 0) -
      (if (2 ≤ a ∧ a < 6) ∧ (2 ≤ b ∧ b < 6) then 3 else 0) := by
  simp [tq, isU, isX, Bool.cond_eq_ite]

theorem tq_le (a b : ℕ) : tq a b ≤ 24 := by
  unfold tq
  rcases Bool.eq_false_or_eq_true (Nat.beq a b) with h | h <;> rw [h] <;> simp <;> omega

theorem lsum_append (l l' : List ℕ) : lsum (l ++ l') = lsum l + lsum l' := by
  induction l with
  | nil => simp [lsum]
  | cons x xs ih => simp [lsum, ih, add_assoc]

theorem sq_append (l l' : List ℕ) : sq (l ++ l') = sq l + sq l' := by
  induction l with
  | nil => simp [sq]
  | cons x xs ih => simp [sq, ih, add_assoc]

theorem nth_nil (i : ℕ) : nth [] i = 0 := by
  cases i <;> rfl

theorem nth_append_right (l : List ℕ) (v : ℕ) : nth (l ++ [v]) l.length = v := by
  induction l with
  | nil => rfl
  | cons x xs ih => simpa [nth] using ih

theorem nth_append_left (l l' : List ℕ) (i : ℕ) (h : i < l.length) :
    nth (l ++ l') i = nth l i := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, nth]
      exact ih i (by simpa using h)

theorem nth_of_le (l : List ℕ) (i : ℕ) (h : l.length ≤ i) : nth l i = 0 := by
  induction l generalizing i with
  | nil => exact nth_nil i
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [nth]
      exact ih i (by simpa using h)

theorem dot_snoc (l : List ℕ) (v : ℕ) (r : List ℕ) :
    dot (l ++ [v]) r = dot l r + v * nth r l.length := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp [dot, nth]
    | cons y ys => simp [dot, nth]
  | cons x xs ih =>
    cases r with
    | nil => simp [dot, nth]
    | cons y ys => simp [dot, nth, ih, add_assoc]

theorem usum_snoc (l : List ℕ) (v : ℕ) : usum (l ++ [v]) = usum l + uadd l.length v := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [usum, lsum, uadd_eq]

theorem xsum_snoc (l : List ℕ) (v : ℕ) : xsum (l ++ [v]) = xsum l + xadd l.length v := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;>
    simp [xsum, lsum, xadd_eq] <;> omega

theorem headD_drop (l : List ℕ) (k : ℕ) : (l.drop k).headD 0 = nth l k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x xs => rfl
  | succ k ih =>
    cases l with
    | nil => simp [nth_nil]
    | cons x xs =>
      simp only [List.drop_succ_cons, nth]
      exact ih xs

theorem tail_drop (l : List ℕ) (k : ℕ) : (l.drop k).tail = l.drop (k + 1) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x xs => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [List.drop_succ_cons]
      exact ih xs

theorem headD_drop_sufmax (l : List ℕ) (k : ℕ) :
    ((sufmax l).drop k).headD 0 = maxl (l.drop (k + 1)) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x xs => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [sufmax, List.drop_succ_cons]
      exact ih xs

theorem nth_le_maxl (l : List ℕ) (j : ℕ) : nth l j ≤ maxl l := by
  induction l generalizing j with
  | nil => rw [nth_nil]; exact Nat.zero_le _
  | cons x xs ih =>
    cases j with
    | zero => exact le_max_left _ _
    | succ j => exact le_trans (ih j) (le_max_right _ _)

theorem nth_le_maxl_drop (l : List ℕ) (k j : ℕ) (h : k ≤ j) : nth l j ≤ maxl (l.drop k) := by
  induction k generalizing l j with
  | zero => exact nth_le_maxl l j
  | succ k ih =>
    cases l with
    | nil => rw [nth_nil]; exact Nat.zero_le _
    | cons x xs =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.drop_succ_cons, nth]
        exact ih xs j (by omega)

theorem tangent (x q : ℕ) : (2 * q + 1) * x ≤ x * x + q * (q + 1) := by
  rcases Nat.le_total x q with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith [Nat.zero_le (d * d)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases d with _ | d
    · nlinarith
    · nlinarith [Nat.zero_le (d * d)]

def pref (M : ℕ → ℕ → ℕ) (a c : ℕ) : List ℕ := (List.range c).map (M a)

variable {M : ℕ → ℕ → ℕ}

theorem pref_succ (M : ℕ → ℕ → ℕ) (a c : ℕ) : pref M a (c + 1) = pref M a c ++ [M a c] := by
  simp [pref, List.range_succ]

@[simp] theorem pref_length (M : ℕ → ℕ → ℕ) (a c : ℕ) : (pref M a c).length = c := by
  simp [pref]

theorem lsum_pref (M : ℕ → ℕ → ℕ) (a c : ℕ) : lsum (pref M a c) = ∑ j ∈ range c, M a j := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pref_succ, lsum_append, ih, Finset.sum_range_succ]; simp [lsum]

theorem sq_pref (M : ℕ → ℕ → ℕ) (a c : ℕ) :
    sq (pref M a c) = ∑ j ∈ range c, M a j * M a j := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pref_succ, sq_append, ih, Finset.sum_range_succ]; simp [sq]

theorem usum_pref (M : ℕ → ℕ → ℕ) (a c : ℕ) :
    usum (pref M a c) = ∑ j ∈ range c, uadd j (M a j) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pref_succ, usum_snoc, pref_length, ih, Finset.sum_range_succ]

theorem xsum_pref (M : ℕ → ℕ → ℕ) (a c : ℕ) :
    xsum (pref M a c) = ∑ j ∈ range c, xadd j (M a j) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [pref_succ, xsum_snoc, pref_length, ih, Finset.sum_range_succ]

theorem nth_pref (M : ℕ → ℕ → ℕ) (a c j : ℕ) :
    nth (pref M a c) j = if j < c then M a j else 0 := by
  induction c with
  | zero => simp [pref, nth_nil]
  | succ c ih =>
    rw [pref_succ]
    by_cases h : j < c
    · rw [nth_append_left _ _ _ (by rw [pref_length]; exact h), ih]
      simp [h, Nat.lt_succ_of_lt h]
    · by_cases h2 : j = c
      · subst h2
        have h3 := nth_append_right (pref M a j) (M a j)
        rw [pref_length] at h3
        simp [h3]
      · rw [nth_of_le _ _ (by simp; omega)]
        have h4 : ¬ j < c + 1 := by omega
        simp [h4]

theorem dot_pref (M : ℕ → ℕ → ℕ) (a b c : ℕ) (hc : c ≤ 16) :
    dot (pref M a c) (pref M b 16) = ∑ j ∈ range c, M a j * M b j := by
  induction c with
  | zero => simp [pref, dot]
  | succ c ih =>
    rw [pref_succ, dot_snoc, pref_length, ih (by omega), nth_pref, Finset.sum_range_succ]
    have : c < 16 := by omega
    simp [this]

theorem sum_split (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ 16) :
    ∑ j ∈ range k, f j + ∑ j ∈ Ico k 16, f j = ∑ j ∈ range 16, f j := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact Finset.sum_Ico_consecutive f (Nat.zero_le k) hk

theorem sum_le_full (f : ℕ → ℕ) (k : ℕ) (hk : k ≤ 16) :
    ∑ j ∈ range k, f j ≤ ∑ j ∈ range 16, f j := by
  have := sum_split f k hk
  omega

structure Canon (M : ℕ → ℕ → ℕ) : Prop where
  symm : ∀ a b, M a b = M b a
  row : ∀ a, a < 16 → ∑ b ∈ range 16, M a b = tS a
  usum : ∀ a, a < 16 → ∑ b ∈ range 16, uadd b (M a b) = tU a
  xsum : ∀ a, a < 16 → ∑ b ∈ range 16, xadd b (M a b) = tX a
  quad : ∀ a b, a < 16 → b < 16 → ∑ c ∈ range 16, M a c * M b c + M a b = tq a b
  diag : ∀ a, a < 2 → 1 ≤ M a a
  lexX : ∀ a c, a < 2 → 3 ≤ c → c < 6 → (∀ k, k < a → M k (c - 1) = M k c) →
    M a c ≤ M a (c - 1)
  lexO : ∀ a c, a < 6 → 7 ≤ c → c < 16 → (∀ k, k < a → M k (c - 1) = M k c) →
    M a c ≤ M a (c - 1)

theorem Canon.entry_le (h : Canon M) (a j : ℕ) (ha : a < 16) (hj : j < 16) : M a j ≤ 4 := by
  have h1 := h.quad a a ha ha
  have h2 : M a j * M a j ≤ ∑ c ∈ range 16, M a c * M a c :=
    Finset.single_le_sum (f := fun c => M a c * M a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hj)
  have h3 := tq_le a a
  by_contra hcon
  have h5 : 5 ≤ M a j := by omega
  have h6 : 25 ≤ M a j * M a j := Nat.mul_le_mul h5 h5
  omega

def rowsFrom (M : ℕ → ℕ → ℕ) (b n : ℕ) : List (List ℕ) :=
  (List.range' b n).map fun k => pref M k 16

def prevOf (M : ℕ → ℕ → ℕ) (a c : ℕ) : ℕ := if c = 0 then 0 else M a (c - 1)

def pSpec (M : ℕ → ℕ → ℕ) (a c b : ℕ) : ℕ × List ℕ × List ℕ :=
  (tq a b - M b a - dot (pref M a c) (pref M b 16), (pref M b 16).drop c,
    (sufmax (pref M b 16)).drop c)

theorem rowsFrom_succ (M : ℕ → ℕ → ℕ) (b n : ℕ) :
    rowsFrom M b (n + 1) = pref M b 16 :: rowsFrom M (b + 1) n := by
  simp [rowsFrom, List.range'_succ]

theorem rowsFrom_length (M : ℕ → ℕ → ℕ) (b n : ℕ) : (rowsFrom M b n).length = n := by
  simp [rowsFrom]

theorem rowsFrom_concat (M : ℕ → ℕ → ℕ) (n : ℕ) :
    rowsFrom M 0 n ++ [pref M n 16] = rowsFrom M 0 (n + 1) := by
  simp [rowsFrom, List.range'_concat]

theorem col_rowsFrom (h : Canon M) (a c : ℕ) (hc : c < 16) :
    col (rowsFrom M 0 a) c = pref M c a := by
  unfold col rowsFrom
  rw [List.map_map]
  show _ = (List.range a).map (M c)
  rw [List.range_eq_range']
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply]
  rw [nth_pref]
  simp [hc, h.symm c k]

theorem sameCol_rowsFrom (b n c : ℕ) (hc : c < 16)
    (hs : sameCol (rowsFrom M b n) c = true) (k : ℕ) (h1 : b ≤ k) (h2 : k < b + n) :
    M k (c - 1) = M k c := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [rowsFrom_succ] at hs
    simp only [sameCol, Bool.and_eq_true] at hs
    by_cases hk : k = b
    · subst hk
      have h3 := Nat.eq_of_beq_eq_true hs.1
      rw [nth_pref, nth_pref] at h3
      have h4 : c - 1 < 16 := by omega
      simpa [hc, h4] using h3
    · exact ih (b + 1) hs.2 (by omega) (by omega)

theorem pairsInit_rowsFrom (a b n : ℕ) (ha : a < 16) :
    pairsInit a (rowsFrom M b n) b = (List.range' b n).map (pSpec M a 0) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [rowsFrom_succ, List.range'_succ, List.map_cons, pairsInit, ih (b + 1)]
    congr 1
    unfold pSpec
    rw [nth_pref]
    simp [ha, pref, dot]

theorem pairsUpd_map (v : ℕ) (g : ℕ → ℕ × List ℕ × List ℕ) (b n : ℕ) :
    pairsUpd v ((List.range' b n).map g) = (List.range' b n).map fun k =>
      ((g k).1 - v * (g k).2.1.headD 0, (g k).2.1.tail, (g k).2.2.tail) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.map_cons, pairsUpd, ih (b + 1)]

theorem pairsOK_map (v need : ℕ) (g : ℕ → ℕ × List ℕ × List ℕ) (b n : ℕ)
    (h : ∀ k, b ≤ k → k < b + n → v * (g k).2.1.headD 0 ≤ (g k).1 ∧
      (g k).1 - v * (g k).2.1.headD 0 ≤ need * (g k).2.2.headD 0) :
    pairsOK v need ((List.range' b n).map g) = true := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, pairsOK]
    have h1 := h b (le_refl b) (by omega)
    rw [Nat.ble_eq_true_of_le h1.1, Nat.ble_eq_true_of_le h1.2,
      ih (b + 1) fun k hk1 hk2 => h k (by omega) (by omega)]
    rfl

theorem pairsUpd_spec (a c b n : ℕ) :
    pairsUpd (M a c) ((List.range' b n).map (pSpec M a c)) =
      (List.range' b n).map (pSpec M a (c + 1)) := by
  rw [pairsUpd_map]
  refine List.map_congr_left fun k _ => ?_
  unfold pSpec
  simp only
  rw [headD_drop, tail_drop, tail_drop, pref_succ M a c, dot_snoc, pref_length, Nat.sub_add_eq]

theorem pairsOK_spec (h : Canon M) (a c b n : ℕ) (ha : a < 16) (hc : c < 16) (hbn : b + n ≤ a) :
    pairsOK (M a c) (tS a - (lsum (pref M a c) + M a c))
      ((List.range' b n).map (pSpec M a c)) = true := by
  refine pairsOK_map _ _ _ _ _ fun k hk1 hk2 => ?_
  have hk : k < 16 := by omega
  have hq := h.quad a k ha hk
  have hd := dot_pref M a k c (by omega)
  have hsplit := sum_split (fun j => M a j * M k j) (c + 1) (by omega)
  have hrow := h.row a ha
  have hsplit2 := sum_split (fun j => M a j) (c + 1) (by omega)
  have hs := lsum_pref M a c
  rw [Finset.sum_range_succ] at hsplit hsplit2
  have hsym := h.symm k a
  have hnth : nth (pref M k 16) c = M k c := by rw [nth_pref]; simp [hc]
  have htail : ∑ j ∈ Ico (c + 1) 16, M a j * M k j ≤
      (∑ j ∈ Ico (c + 1) 16, M a j) * maxl ((pref M k 16).drop (c + 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    refine Nat.mul_le_mul_left _ ?_
    have h5 := nth_le_maxl_drop (pref M k 16) (c + 1) j hj.1
    rw [nth_pref] at h5
    simpa [hj.2] using h5
  unfold pSpec
  simp only
  rw [headD_drop, headD_drop_sufmax, hnth, hd]
  have hneed : tS a - (lsum (pref M a c) + M a c) = ∑ j ∈ Ico (c + 1) 16, M a j := by
    rw [hs]
    omega
  rw [hneed]
  constructor
  · omega
  · refine le_trans ?_ htail
    omega

theorem colStats_headD (rows : List (List ℕ)) (a f c : ℕ) :
    (colStats rows a (f + 1) c).headD (0, 0, 0, 0, false) =
      (lsum (col rows c), usum (col rows c), xsum (col rows c), sq (col rows c),
        lexActive a c && sameCol rows c) := rfl

theorem colStats_tail (rows : List (List ℕ)) (a f c : ℕ) :
    (colStats rows a (f + 1) c).tail = colStats rows a f (c + 1) := rfl

theorem okF_of (a c s us xs q dg prev : ℕ) (pairs : List (ℕ × List ℕ × List ℕ))
    (cst : ℕ × ℕ × ℕ × ℕ × Bool) (v : ℕ)
    (h1 : s + v ≤ tS a) (h2 : us + uadd c v ≤ tU a) (h3 : xs + xadd c v ≤ tX a)
    (h4 : q + v * v + (bif Nat.beq c a then v else dg) ≤ tq a a)
    (h5 : tS a - (s + v) ≤ 4 * (15 - c))
    (h6 : (2 * ((tS a - (s + v)) / (15 - c)) + 1) * (tS a - (s + v)) + (q + v * v) +
      (bif Nat.beq c a then v else dg) ≤ tq a a + (15 - c) *
        (((tS a - (s + v)) / (15 - c)) * ((tS a - (s + v)) / (15 - c) + 1)))
    (h7 : a < 2 → c = a → 1 ≤ v)
    (h8 : cst.1 + v ≤ tS c) (h9 : cst.2.1 + uadd a v ≤ tU c)
    (h10 : cst.2.2.1 + xadd a v ≤ tX c) (h11 : cst.2.2.2.1 + v * v ≤ tq c c)
    (h12 : cst.2.2.2.2 = true → v ≤ prev)
    (h13 : pairsOK v (tS a - (s + v)) pairs = true) :
    okF a c s us xs q dg prev pairs cst v = true := by
  have e7 : (!(isU a && Nat.beq c a) || Nat.ble 1 v) = true := by
    rcases Bool.eq_false_or_eq_true (isU a && Nat.beq c a) with hb | hb
    · rw [Bool.and_eq_true] at hb
      have ha : a < 2 := by
        have := hb.1
        unfold isU at this
        rwa [Nat.blt_eq] at this
      rw [Nat.ble_eq_true_of_le (h7 ha (Nat.eq_of_beq_eq_true hb.2))]
      simp
    · rw [hb]
      rfl
  have e12 : (!cst.2.2.2.2 || Nat.ble v prev) = true := by
    rcases Bool.eq_false_or_eq_true cst.2.2.2.2 with hb | hb
    · rw [Nat.ble_eq_true_of_le (h12 hb)]
      simp
    · rw [hb]
      rfl
  unfold okF
  rw [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2, Nat.ble_eq_true_of_le h3,
    Nat.ble_eq_true_of_le h4, Nat.ble_eq_true_of_le h5, Nat.ble_eq_true_of_le h6, e7,
    Nat.ble_eq_true_of_le h8, Nat.ble_eq_true_of_le h9, Nat.ble_eq_true_of_le h10,
    Nat.ble_eq_true_of_le h11, e12, h13]
  rfl

theorem dg_step (M : ℕ → ℕ → ℕ) (a c : ℕ) :
    (bif Nat.beq c a then M a c else nth (pref M a c) a) = nth (pref M a (c + 1)) a := by
  rw [nth_pref, nth_pref]
  rcases Bool.eq_false_or_eq_true (Nat.beq c a) with hb | hb
  · have hca : c = a := Nat.eq_of_beq_eq_true hb
    subst hca
    rw [hb]
    simp
  · have hca : c ≠ a := Nat.ne_of_beq_eq_false hb
    rw [hb]
    by_cases h1 : a < c
    · have h2 : a < c + 1 := by omega
      simp [h1, h2]
    · have h2 : ¬ a < c + 1 := by omega
      simp [h1, h2]

theorem okF_true (h : Canon M) (a c : ℕ) (ha : a < 16) (hc : c < 16) :
    okF a c (lsum (pref M a c)) (usum (pref M a c)) (xsum (pref M a c)) (sq (pref M a c))
      (nth (pref M a c) a) (prevOf M a c) ((List.range' 0 a).map (pSpec M a c))
      ((colStats (rowsFrom M 0 a) a (15 - c + 1) c).headD (0, 0, 0, 0, false)) (M a c) = true := by
  have hrow := h.row a ha
  have hq := h.quad a a ha ha
  have hsplit1 := sum_split (fun j => M a j) (c + 1) (by omega)
  have hsplit2 := sum_split (fun j => M a j * M a j) (c + 1) (by omega)
  rw [Finset.sum_range_succ] at hsplit1 hsplit2
  have hs := lsum_pref M a c
  have hsq := sq_pref M a c
  have hdg : (bif Nat.beq c a then M a c else nth (pref M a c) a) ≤ M a a := by
    rw [dg_step, nth_pref]
    split <;> omega
  have hneed : tS a - (lsum (pref M a c) + M a c) = ∑ j ∈ Ico (c + 1) 16, M a j := by
    rw [hs]
    omega
  have hcard : (Ico (c + 1) 16).card = 15 - c := by
    rw [Nat.card_Ico]
    omega
  have htail1 : ∑ j ∈ Ico (c + 1) 16, M a j ≤ 4 * (15 - c) := by
    have h5 := Finset.sum_le_card_nsmul (Ico (c + 1) 16) (fun j => M a j) 4 fun j hj =>
      h.entry_le a j ha (Finset.mem_Ico.mp hj).2
    rw [hcard, smul_eq_mul, mul_comm] at h5
    exact h5
  have htan : ∀ q : ℕ, (2 * q + 1) * ∑ j ∈ Ico (c + 1) 16, M a j ≤
      ∑ j ∈ Ico (c + 1) 16, M a j * M a j + (15 - c) * (q * (q + 1)) := by
    intro q
    rw [Finset.mul_sum]
    have h5 : ∑ j ∈ Ico (c + 1) 16, (2 * q + 1) * M a j ≤
        ∑ j ∈ Ico (c + 1) 16, (M a j * M a j + q * (q + 1)) :=
      Finset.sum_le_sum fun j _ => tangent (M a j) q
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul] at h5
    exact h5
  have hcol := col_rowsFrom h a c hc
  have hrowc := h.row c hc
  have huc := h.usum c hc
  have hxc := h.xsum c hc
  have hqc := h.quad c c hc hc
  have hsym := h.symm c a
  refine okF_of _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs]
    omega
  · have h5 := usum_pref M a (c + 1)
    rw [pref_succ, usum_snoc, pref_length] at h5
    rw [h5, ← h.usum a ha]
    exact sum_le_full _ _ (by omega)
  · have h5 := xsum_pref M a (c + 1)
    rw [pref_succ, xsum_snoc, pref_length] at h5
    rw [h5, ← h.xsum a ha]
    exact sum_le_full _ _ (by omega)
  · rw [hsq]
    omega
  · rw [hneed]
    exact htail1
  · rw [hneed, hsq]
    have h5 := htan ((∑ j ∈ Ico (c + 1) 16, M a j) / (15 - c))
    omega
  · intro ha2 hca
    subst hca
    exact h.diag c ha2
  · rw [colStats_headD]
    simp only
    rw [hcol, ← hsym]
    have h5 := lsum_pref M c (a + 1)
    rw [pref_succ, lsum_append] at h5
    simp only [lsum, add_zero] at h5
    rw [h5, ← hrowc]
    exact sum_le_full _ _ (by omega)
  · rw [colStats_headD]
    simp only
    rw [hcol, ← hsym]
    have h5 := usum_pref M c (a + 1)
    rw [pref_succ, usum_snoc, pref_length] at h5
    rw [h5, ← huc]
    exact sum_le_full _ _ (by omega)
  · rw [colStats_headD]
    simp only
    rw [hcol, ← hsym]
    have h5 := xsum_pref M c (a + 1)
    rw [pref_succ, xsum_snoc, pref_length] at h5
    rw [h5, ← hxc]
    exact sum_le_full _ _ (by omega)
  · rw [colStats_headD]
    simp only
    rw [hcol, ← hsym]
    have h5 := sq_pref M c (a + 1)
    rw [pref_succ, sq_append] at h5
    simp only [sq, add_zero] at h5
    have h6 := sum_le_full (fun j => M c j * M c j) (a + 1) (by omega)
    omega
  · rw [colStats_headD]
    simp only [Bool.and_eq_true]
    rintro ⟨hact, hsame⟩
    have hk := fun k (hk : k < a) =>
      sameCol_rowsFrom (M := M) 0 a c hc hsame k (Nat.zero_le k) (by omega)
    unfold lexActive at hact
    simp only [Bool.or_eq_true, Bool.and_eq_true, isU, Nat.blt_eq, Nat.ble_eq] at hact
    have hc0 : c ≠ 0 := by
      rcases hact with ⟨⟨_, h3⟩, _⟩ | ⟨_, h7⟩ <;> omega
    unfold prevOf
    simp only [hc0, ite_false]
    rcases hact with ⟨⟨ha2, h3⟩, h6⟩ | ⟨ha6, h7⟩
    · exact h.lexX a c ha2 h3 h6 hk
    · exact h.lexO a c ha6 h7 hc hk
  · exact pairsOK_spec h a c 0 a ha hc (by omega)

theorem finalPair_true (h : Canon M) (a b n : ℕ) (ha : a < 16) (hbn : b + n ≤ a) :
    finalPair (pref M a 16) a (rowsFrom M b n) b = true := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [rowsFrom_succ, finalPair, ih (b + 1) (by omega)]
    have hb : b < 16 := by omega
    have hq := h.quad a b ha hb
    have hd := dot_pref M a b 16 (le_refl 16)
    have hn : nth (pref M a 16) b = M a b := by rw [nth_pref]; simp [hb]
    rw [hd, hn, hq]
    simp

theorem finalOK_true (h : Canon M) (a : ℕ) (ha : a < 16) :
    finalOK (rowsFrom M 0 a) a (pref M a 16) = true := by
  unfold finalOK
  have hn : nth (pref M a 16) a = M a a := by rw [nth_pref]; simp [ha]
  rw [lsum_pref, usum_pref, xsum_pref, sq_pref, hn, h.row a ha, h.usum a ha, h.xsum a ha,
    h.quad a a ha ha, finalPair_true h a 0 a ha (by omega)]
  simp

theorem mem_genF (h : Canon M) (a : ℕ) (ha : a < 16) (f c : ℕ) (hfc : f + c = 16) :
    pref M a 16 ∈ genF (rowsFrom M 0 a) a f c (pref M a c) (lsum (pref M a c))
      (usum (pref M a c)) (xsum (pref M a c)) (sq (pref M a c)) (nth (pref M a c) a)
      (prevOf M a c) ((List.range' 0 a).map (pSpec M a c))
      (colStats (rowsFrom M 0 a) a f c) := by
  induction f generalizing c with
  | zero =>
    have hc : c = 16 := by omega
    subst hc
    unfold genF
    rw [finalOK_true h a ha]
    simp
  | succ f ih =>
    have hc : c < 16 := by omega
    have hf : f = 15 - c := by omega
    unfold genF
    rw [List.mem_flatMap]
    refine ⟨M a c, ?_, ?_⟩
    · have := h.entry_le a c ha hc
      interval_cases (M a c) <;> simp
    · have hok := okF_true h a c ha hc
      rw [← hf] at hok
      rw [hok]
      simp only [Bool.cond_true]
      have hstep := ih (c + 1) (by omega)
      rw [pref_succ M a c, lsum_append, usum_snoc, xsum_snoc, sq_append, pref_length,
        ← pairsUpd_spec a c 0 a] at hstep
      simp only [lsum, sq, add_zero] at hstep
      rw [dg_step, colStats_tail]
      have hprev : prevOf M a (c + 1) = M a c := by simp [prevOf]
      rw [hprev] at hstep
      rw [pref_succ M a c]
      exact hstep

theorem mem_preF (h : Canon M) (a : ℕ) (ha : a < 16) (n c : ℕ) (hnc : c + n = a) :
    pref M a 16 ∈ preF (rowsFrom M 0 a) a (rowsFrom M c n) c (pref M a c) (lsum (pref M a c))
      (usum (pref M a c)) (xsum (pref M a c)) (sq (pref M a c)) (nth (pref M a c) a)
      (prevOf M a c) ((List.range' 0 a).map (pSpec M a c))
      (colStats (rowsFrom M 0 a) a (16 - c) c) := by
  induction n generalizing c with
  | zero =>
    have hc : c = a := by omega
    subst hc
    have : rowsFrom M c 0 = [] := rfl
    rw [this]
    unfold preF
    exact mem_genF h c ha (16 - c) c (by omega)
  | succ n ih =>
    have hc : c < 16 := by omega
    have hca : c < a := by omega
    rw [rowsFrom_succ]
    unfold preF
    have hv : nth (pref M c 16) a = M a c := by
      rw [nth_pref]
      simp [ha, h.symm c a]
    rw [hv]
    have hok := okF_true h a c ha hc
    have h16 : 16 - c = 15 - c + 1 := by omega
    rw [h16, hok]
    simp only [Bool.cond_true]
    have hstep := ih (c + 1) (by omega)
    rw [pref_succ M a c, lsum_append, usum_snoc, xsum_snoc, sq_append, pref_length,
      ← pairsUpd_spec a c 0 a] at hstep
    simp only [lsum, sq, add_zero] at hstep
    rw [dg_step, colStats_tail]
    have hprev : prevOf M a (c + 1) = M a c := by simp [prevOf]
    rw [hprev] at hstep
    have h15 : 16 - (c + 1) = 15 - c := by omega
    rw [h15] at hstep
    rw [pref_succ M a c]
    exact hstep

theorem mem_step (h : Canon M) (a : ℕ) (ha : a < 16) :
    pref M a 16 ∈ step (rowsFrom M 0 a) := by
  unfold step
  rw [rowsFrom_length, pairsInit_rowsFrom a 0 a ha]
  have := mem_preF h a ha a 0 (by omega)
  simpa [pref, lsum, usum, xsum, sq, nth_nil, prevOf] using this

theorem dfs_true (h : Canon M) (f a : ℕ) (hfa : f + a = 16) :
    dfs f (rowsFrom M 0 a) = true := by
  induction f generalizing a with
  | zero => rfl
  | succ f ih =>
    unfold dfs
    rw [List.any_eq_true]
    refine ⟨pref M a 16, mem_step h a (by omega), ?_⟩
    rw [rowsFrom_concat]
    exact ih (a + 1) (by omega)

theorem not_canon (hsearch : dfs 16 [] = false) (M : ℕ → ℕ → ℕ) : ¬ Canon M := by
  intro h
  have := dfs_true h 16 0 rfl
  have h0 : rowsFrom M 0 0 = [] := rfl
  rw [h0, hsearch] at this
  exact Bool.false_ne_true this

end SixSearch

end Conway99
