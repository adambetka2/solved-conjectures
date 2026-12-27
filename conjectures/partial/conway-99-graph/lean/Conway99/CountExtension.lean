module

public import Conway99.SubgraphCounts

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def maskOf : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => maskOf n f + (if f n = true then 2 ^ n else 0)

theorem maskOf_lt (n : ℕ) (f : ℕ → Bool) : maskOf n f < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    unfold maskOf
    have h : (if f n = true then 2 ^ n else 0) ≤ 2 ^ n := by
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
    rw [pow_succ]
    omega

theorem testBit_maskOf (n : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (maskOf n f).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero =>
    unfold maskOf
    simp
  | succ n ih =>
    unfold maskOf
    by_cases hf : f n = true
    · rw [ite_eq_left hf, add_comm]
      rcases lt_trichotomy i n with h | h | h
      · rw [Nat.testBit_two_pow_add_gt h, ih]
        simp [h, Nat.lt_succ_of_lt h]
      · subst h
        rw [Nat.testBit_two_pow_add_eq, ih]
        simp [hf]
      · have hlt : 2 ^ n + maskOf n f < 2 ^ i := by
          have h1 := maskOf_lt n f
          have h2 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
          rw [pow_succ] at h2
          omega
        rw [Nat.testBit_lt_two_pow hlt]
        have h3 : ¬ i < n + 1 := by omega
        simp [h3]
    · rw [ite_eq_right hf, add_zero, ih]
      by_cases h : i = n
      · subst h
        simp [hf]
      · have h3 : (i < n) ↔ (i < n + 1) := by omega
        simp [h3]

def bitFun (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (ψ : Fin (n + 1) → V) (i : ℕ) : Bool :=
  if h : i < n then decide (G.Adj (ψ (Fin.castSucc ⟨i, h⟩)) (ψ (Fin.last n))) else false

def tupleMask (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (ψ : Fin (n + 1) → V) : ℕ :=
  maskOf n (bitFun G ψ)

omit [Fintype V] [DecidableEq V] in
theorem testBit_tupleMask (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (ψ : Fin (n + 1) → V)
    (i : Fin n) :
    (tupleMask G ψ).testBit i = decide (G.Adj (ψ i.castSucc) (ψ (Fin.last n))) := by
  unfold tupleMask
  rw [testBit_maskOf]
  unfold bitFun
  rw [dite_eq_left i.2]
  simp

def extTuples (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (L : List ℕ) (S : Finset (Fin n)) :
    Finset (Fin (n + 1) → V) :=
  Finset.univ.filter fun ψ => Fin.init ψ ∈ copies G n L ∧ (∀ i, Fin.init ψ i ≠ ψ (Fin.last n)) ∧
    ∀ s ∈ S, G.Adj (Fin.init ψ s) (ψ (Fin.last n))

theorem mem_extTuples {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {L : List ℕ}
    {S : Finset (Fin n)} {ψ : Fin (n + 1) → V} :
    ψ ∈ extTuples G n L S ↔ Fin.init ψ ∈ copies G n L ∧ (∀ i, Fin.init ψ i ≠ ψ (Fin.last n)) ∧
      ∀ s ∈ S, G.Adj (Fin.init ψ s) (ψ (Fin.last n)) := by
  unfold extTuples
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ψ)

theorem patAdj_append_left {L : List ℕ} {n : ℕ} (hL : L.length = n) (A i j : ℕ) (hj : j < n) :
    patAdj (L ++ [A]) i j = patAdj L i j := by
  unfold patAdj
  rw [List.getD_append _ _ _ _ (by omega)]

theorem patAdj_append_right {L : List ℕ} {n : ℕ} (hL : L.length = n) (A i : ℕ) :
    patAdj (L ++ [A]) i n = A.testBit i := by
  unfold patAdj
  rw [List.getD_append_right _ _ _ _ (by omega), hL, Nat.sub_self]
  rfl

theorem card_extTuples_sigma (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (L : List ℕ)
    (S : Finset (Fin n)) :
    ∑ φ ∈ copies G n L,
        ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ ∀ s ∈ S, G.Adj (φ s) x).card : ℤ) =
      ((extTuples G n L S).card : ℤ) := by
  rw [← Nat.cast_sum, ← Finset.card_sigma]
  congr 1
  refine Finset.card_nbij' (fun p => Fin.snoc (α := fun _ => V) p.1 p.2)
    (fun ψ => ⟨Fin.init ψ, ψ (Fin.last n)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨φ, x⟩ hp
    have hp' := Finset.mem_sigma.mp (Finset.mem_coe.mp hp)
    have hx := (Finset.mem_filter.mp hp'.2).2
    rw [Finset.mem_coe, mem_extTuples]
    simp only [Fin.init_snoc, Fin.snoc_last]
    exact ⟨hp'.1, hx.1, hx.2⟩
  · intro ψ hψ
    have hψ' := mem_extTuples.mp (Finset.mem_coe.mp hψ)
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter]
    exact ⟨hψ'.1, Finset.mem_univ _, hψ'.2.1, hψ'.2.2⟩
  · rintro ⟨φ, x⟩ _
    simp only [Fin.init_snoc, Fin.snoc_last]
  · intro ψ _
    exact Fin.snoc_init_self ψ

theorem fiber_extTuples (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} {L : List ℕ}
    (hL : L.length = n) (S : Finset (Fin n)) {A : ℕ} (hA : A < 2 ^ n)
    (hS : ∀ s ∈ S, A.testBit s = true) :
    (extTuples G n L S).filter (fun ψ => tupleMask G ψ = A) = copies G (n + 1) (L ++ [A]) := by
  ext ψ
  rw [Finset.mem_filter, mem_extTuples, mem_copies, mem_copies]
  constructor
  · rintro ⟨⟨⟨hinj, hadj⟩, hnew, -⟩, hmask⟩
    refine ⟨?_, ?_⟩
    · rw [← Fin.snoc_init_self ψ]
      refine Fin.snoc_injective_of_injective hinj ?_
      rintro ⟨i, hi⟩
      exact hnew i hi
    · intro i j hij
      rcases Nat.lt_or_ge (j : ℕ) n with hj | hj
      · have hi : (i : ℕ) < n := lt_trans (show (i : ℕ) < j from hij) hj
        have e := hadj ⟨i, hi⟩ ⟨j, hj⟩ hij
        rw [patAdj_append_left hL A i j hj]
        exact e
      · have hjn : (j : ℕ) = n := by omega
        have hi : (i : ℕ) < n := by
          have h1 : (i : ℕ) < j := hij
          omega
        have e2 : j = Fin.last n := Fin.ext hjn
        have hb := testBit_tupleMask G ψ ⟨i, hi⟩
        rw [hmask] at hb
        rw [e2, Fin.val_last, patAdj_append_right hL A i, hb, decide_eq_true_eq]
        exact Iff.rfl
  · rintro ⟨hinj, hadj⟩
    have hlast : ∀ i : Fin n, G.Adj (ψ i.castSucc) (ψ (Fin.last n)) ↔ A.testBit i = true := by
      intro i
      have h1 := hadj i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
      rw [Fin.val_last, Fin.val_castSucc, patAdj_append_right hL A i] at h1
      exact h1
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro a b hab
      exact Fin.castSucc_injective n (hinj hab)
    · intro i j hij
      have h1 := hadj i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
      rw [Fin.val_castSucc, Fin.val_castSucc, patAdj_append_left hL A i j j.2] at h1
      exact h1
    · intro i hi
      exact (Fin.castSucc_lt_last i).ne (hinj hi)
    · intro s hs
      exact (hlast s).mpr (hS s hs)
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < n
      · have h1 := testBit_tupleMask G ψ ⟨i, hi⟩
        have h2 := hlast ⟨i, hi⟩
        rw [show ((⟨i, hi⟩ : Fin n) : ℕ) = i from rfl] at h1 h2
        rw [h1, Bool.eq_iff_iff, decide_eq_true_eq]
        exact h2
      · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
        unfold tupleMask
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskOf_lt n _) hle),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hA hle)]

theorem sum_cnt_snoc (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} {L : List ℕ}
    (hL : L.length = n) (S : Finset (Fin n)) :
    ∑ A ∈ (Finset.range (2 ^ n)).filter (fun A => ∀ s ∈ S, A.testBit s = true),
        cnt G (n + 1) (L ++ [A]) =
      ∑ φ ∈ copies G n L,
        ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ ∀ s ∈ S, G.Adj (φ s) x).card : ℤ) := by
  rw [card_extTuples_sigma]
  have hmaps : ((extTuples G n L S : Finset (Fin (n + 1) → V)) : Set (Fin (n + 1) → V)).MapsTo
      (tupleMask G)
      ((Finset.range (2 ^ n)).filter fun A => ∀ s ∈ S, A.testBit s = true) := by
    intro ψ hψ
    have hψ' := mem_extTuples.mp (Finset.mem_coe.mp hψ)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨maskOf_lt n _, fun s hs => ?_⟩
    rw [testBit_tupleMask, decide_eq_true_eq]
    exact hψ'.2.2 s hs
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' := Finset.mem_filter.mp hA
  rw [fiber_extTuples G hL S (Finset.mem_range.mp hA'.1) hA'.2]
  rfl

theorem card_new_filter {n : ℕ} (φ : Fin n → V) (hφ : Function.Injective φ) (Q : V → Prop)
    [DecidablePred Q] :
    ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ Q x).card : ℤ) =
      (Finset.univ.filter Q).card - (Finset.univ.filter fun c : Fin n => Q (φ c)).card := by
  have h : Finset.univ.filter Q = (Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ Q x) ∪
      (Finset.univ.filter fun c : Fin n => Q (φ c)).image φ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hn : ∀ i, φ i ≠ x
      · exact Or.inl ⟨hn, hx⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hn
        have hi' : φ i = x := not_not.mp hi
        subst hi'
        exact Or.inr ⟨i, hx, rfl⟩
    · rintro (⟨_, hx⟩ | ⟨i, hx, rfl⟩)
      · exact hx
      · exact hx
  have hd : Disjoint (Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ Q x)
      ((Finset.univ.filter fun c : Fin n => Q (φ c)).image φ) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
    exact (Finset.mem_filter.mp hx).2.1 i rfl
  rw [h, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ hφ]
  push_cast
  ring

section Identities

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cnt_ext_zero (hG : IsConway99 G) {n : ℕ} {L : List ℕ} (hL : L.length = n) :
    ∑ A ∈ Finset.range (2 ^ n), cnt G (n + 1) (L ++ [A]) = (99 - (n : ℤ)) * cnt G n L := by
  have h := sum_cnt_snoc G hL ∅
  have hfil : (Finset.range (2 ^ n)).filter
      (fun A => ∀ s ∈ (∅ : Finset (Fin n)), A.testBit s = true) = Finset.range (2 ^ n) :=
    Finset.filter_true_of_mem fun A _ s hs => absurd hs (Finset.notMem_empty s)
  rw [hfil] at h
  rw [h]
  have key : ∀ φ ∈ copies G n L,
      ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧
        ∀ s ∈ (∅ : Finset (Fin n)), G.Adj (φ s) x).card : ℤ) = 99 - (n : ℤ) := by
    intro φ hφ
    have e : (Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧
        ∀ s ∈ (∅ : Finset (Fin n)), G.Adj (φ s) x) =
        Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ True := by
      refine Finset.filter_congr fun x _ => ?_
      simp
    rw [e, card_new_filter φ (mem_copies.mp hφ).1 (fun _ => True)]
    simp [hG.1]
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem cnt_ext_one (hG : IsConway99 G) {n : ℕ} {L : List ℕ} (hL : L.length = n) {a : ℕ}
    (ha : a < n) :
    ∑ A ∈ (Finset.range (2 ^ n)).filter (fun A => A.testBit a = true),
        cnt G (n + 1) (L ++ [A]) = (14 - (degCount n L a : ℤ)) * cnt G n L := by
  have h := sum_cnt_snoc G hL {(⟨a, ha⟩ : Fin n)}
  simp only [Finset.mem_singleton, forall_eq] at h
  rw [h]
  have key : ∀ φ ∈ copies G n L,
      ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧ G.Adj (φ ⟨a, ha⟩) x).card : ℤ) =
        14 - (degCount n L a : ℤ) := by
    intro φ hφ
    rw [card_new_filter φ (mem_copies.mp hφ).1 (fun x => G.Adj (φ ⟨a, ha⟩) x)]
    have h1 : (Finset.univ.filter fun x => G.Adj (φ ⟨a, ha⟩) x).card = 14 := hG.2.1 (φ ⟨a, ha⟩)
    have h2 : (Finset.univ.filter fun c : Fin n => G.Adj (φ ⟨a, ha⟩) (φ c)).card =
        degCount n L a := by
      unfold degCount
      rw [card_range_filter]
      congr 1
      refine Finset.filter_congr fun c _ => ?_
      rw [copies_adj_iff hφ, patNb_comm]
    rw [h1, h2]
    rfl
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem cnt_ext_two (hG : IsConway99 G) {n : ℕ} {L : List ℕ} (hL : L.length = n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ∑ A ∈ (Finset.range (2 ^ n)).filter (fun A => A.testBit a = true ∧ A.testBit b = true),
        cnt G (n + 1) (L ++ [A]) =
      ((if patNb L a b = true then 1 else 2 : ℕ) - (commonCount n L a b : ℤ)) * cnt G n L := by
  have hne : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun e => hab (Fin.mk.inj e)
  have h := sum_cnt_snoc G hL {(⟨a, ha⟩ : Fin n), ⟨b, hb⟩}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
  rw [h]
  have key : ∀ φ ∈ copies G n L,
      ((Finset.univ.filter fun x => (∀ i, φ i ≠ x) ∧
        (G.Adj (φ ⟨a, ha⟩) x ∧ G.Adj (φ ⟨b, hb⟩) x)).card : ℤ) =
        (if patNb L a b = true then 1 else 2 : ℕ) - (commonCount n L a b : ℤ) := by
    intro φ hφ
    rw [card_new_filter φ (mem_copies.mp hφ).1
      (fun x => G.Adj (φ ⟨a, ha⟩) x ∧ G.Adj (φ ⟨b, hb⟩) x)]
    have h0 : (Finset.univ.filter fun x => G.Adj (φ ⟨a, ha⟩) x ∧ G.Adj (φ ⟨b, hb⟩) x) =
        G.commonNeighborFinset (φ ⟨a, ha⟩) (φ ⟨b, hb⟩) := by
      ext x
      rw [Finset.mem_filter, SimpleGraph.mem_commonNeighborFinset]
      exact and_iff_right (Finset.mem_univ x)
    have h1 : (Finset.univ.filter fun x => G.Adj (φ ⟨a, ha⟩) x ∧ G.Adj (φ ⟨b, hb⟩) x).card =
        (if patNb L a b = true then 1 else 2 : ℕ) := by
      rw [h0]
      by_cases hadj : patNb L a b = true
      · rw [ite_eq_left hadj]
        exact hG.2.2.1 _ _ ((copies_adj_iff hφ ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj)
      · rw [ite_eq_right hadj]
        refine hG.2.2.2 _ _ (fun e => hne ((mem_copies.mp hφ).1 e)) ?_
        exact fun e => hadj ((copies_adj_iff hφ ⟨a, ha⟩ ⟨b, hb⟩).mp e)
    have h2 : (Finset.univ.filter fun c : Fin n =>
        G.Adj (φ ⟨a, ha⟩) (φ c) ∧ G.Adj (φ ⟨b, hb⟩) (φ c)).card = commonCount n L a b := by
      unfold commonCount
      rw [card_range_filter]
      congr 1
      refine Finset.filter_congr fun c _ => ?_
      rw [copies_adj_iff hφ, copies_adj_iff hφ, patNb_comm L _ c, patNb_comm L _ c]
    rw [h1, h2]
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

end Identities

def extOK (n : ℕ) (L : List ℕ) (pred : ℕ → Bool) (cert : List (ℕ × List ℕ × List ℕ × List ℕ)) :
    Bool :=
  ((List.range (2 ^ n)).filter (fun A => pred A && !bad (n + 1) (L ++ [A])) ==
      cert.map (fun e => e.1)) &&
    cert.all fun e => relabelOK (n + 1) e.2.2.1 e.2.2.2 (L ++ [e.1]) e.2.1

theorem sum_ext_list {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) {n : ℕ}
    {L : List ℕ} {pred : ℕ → Bool} {cert : List (ℕ × List ℕ × List ℕ × List ℕ)}
    (h : extOK n L pred cert = true) :
    ∑ A ∈ (Finset.range (2 ^ n)).filter (fun A => pred A = true), cnt G (n + 1) (L ++ [A]) =
      (cert.map fun e => cnt G (n + 1) e.2.1).sum := by
  unfold extOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hnd : ((List.range (2 ^ n)).filter
      (fun A => pred A && !bad (n + 1) (L ++ [A]))).Nodup := List.Nodup.filter _ List.nodup_range
  have hsub : ((List.range (2 ^ n)).filter
      (fun A => pred A && !bad (n + 1) (L ++ [A]))).toFinset ⊆
      (Finset.range (2 ^ n)).filter (fun A => pred A = true) := by
    intro A hA
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true] at hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hA.1, hA.2.1⟩
  rw [← Finset.sum_subset hsub, List.sum_toFinset _ hnd, h1, List.map_map]
  · refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    exact cnt_relabel G (h2 e he)
  · intro A hA hA'
    rw [Finset.mem_filter, Finset.mem_range] at hA
    apply cnt_bad hG
    by_contra hb
    apply hA'
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨hA.1, hA.2, ?_⟩
    rw [Bool.not_eq_true] at hb
    rw [hb]
    rfl

section Checked

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ext_zero (hG : IsConway99 G) (n : ℕ) (L : List ℕ) (t : ℕ)
    (cert : List (ℕ × List ℕ × List ℕ × List ℕ))
    (h : (decide (L.length = n) && decide (n + t = 99) && extOK n L (fun _ => true) cert) = true) :
    (cert.map fun e => cnt G (n + 1) e.2.1).sum = (t : ℤ) * cnt G n L := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hL, ht⟩, hc⟩ := h
  rw [← sum_ext_list hG hc]
  have e : (Finset.range (2 ^ n)).filter (fun A => (fun _ : ℕ => true) A = true) =
      Finset.range (2 ^ n) := Finset.filter_true_of_mem fun _ _ => rfl
  rw [e, cnt_ext_zero hG hL]
  congr 1
  omega

theorem ext_one (hG : IsConway99 G) (n : ℕ) (L : List ℕ) (a t : ℕ)
    (cert : List (ℕ × List ℕ × List ℕ × List ℕ))
    (h : (decide (L.length = n) && decide (a < n) && decide (degCount n L a + t = 14) &&
      extOK n L (fun A => A.testBit a) cert) = true) :
    (cert.map fun e => cnt G (n + 1) e.2.1).sum = (t : ℤ) * cnt G n L := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL, ha⟩, ht⟩, hc⟩ := h
  rw [← sum_ext_list hG hc, cnt_ext_one hG hL ha]
  congr 1
  omega

theorem ext_two (hG : IsConway99 G) (n : ℕ) (L : List ℕ) (a b t : ℕ)
    (cert : List (ℕ × List ℕ × List ℕ × List ℕ))
    (h : (decide (L.length = n) && decide (a < n) && decide (b < n) && decide (a ≠ b) &&
      decide (commonCount n L a b + t = (if patNb L a b = true then 1 else 2)) &&
      extOK n L (fun A => A.testBit a && A.testBit b) cert) = true) :
    (cert.map fun e => cnt G (n + 1) e.2.1).sum = (t : ℤ) * cnt G n L := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hL, ha⟩, hb⟩, hab⟩, ht⟩, hc⟩ := h
  rw [← sum_ext_list hG hc]
  have e : (Finset.range (2 ^ n)).filter (fun A => (A.testBit a && A.testBit b) = true) =
      (Finset.range (2 ^ n)).filter (fun A => A.testBit a = true ∧ A.testBit b = true) := by
    refine Finset.filter_congr fun A _ => ?_
    rw [Bool.and_eq_true]
  rw [e, cnt_ext_two hG hL ha hb hab]
  congr 1
  omega

end Checked

end Conway99
