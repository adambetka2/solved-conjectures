module

public import Conway99.DihedralSums
public import Conway99.SumSound
public import Conway99.SixSort

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SumSort

variable {R : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ}

theorem SumData.perm {E : ℕ} (h : SumData R T E) (σ : Equiv.Perm (Fin 16)) :
    SumData (fun a b => R (σ a) (σ b)) (fun a => T (σ a)) E where
  symm a b := h.symm _ _
  leE := h.leE
  row a := by
    have h1 := h.row (σ a)
    rw [← Equiv.sum_comp σ (fun b => R (σ a) b)] at h1
    exact h1
  quad a b := by
    have h1 := h.quad (σ a) (σ b)
    rw [← Equiv.sum_comp σ (fun c => R (σ a) c * R (σ b) c)] at h1
    simp only [EmbeddingLike.apply_eq_iff_eq] at h1
    exact h1
  cross a := by
    have h1 := h.cross (σ a)
    rw [← Equiv.sum_comp σ (fun c => R (σ a) c * T c)] at h1
    exact h1
  sumT := by
    have h1 := h.sumT
    rw [← Equiv.sum_comp σ T] at h1
    exact h1
  sqT := by
    have h1 := h.sqT
    rw [← Equiv.sum_comp σ (fun a => T a * T a)] at h1
    exact h1
  diag a := h.diag _

theorem SumData.entry_le {E : ℕ} (h : SumData R T E) (a c : Fin 16) : R a c ≤ 4 := by
  have h1 := h.quad a a
  simp only [↓reduceIte] at h1
  have h2 : R a c * R a c ≤ ∑ c, R a c * R a c :=
    Finset.single_le_sum (f := fun c => R a c * R a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  by_contra hcon
  have h5 : 5 ≤ R a c := by omega
  have h6 : 25 ≤ R a c * R a c := Nat.mul_le_mul h5 h5
  omega

def SumPos (T : Fin 16 → ℕ) : Prop :=
  ∀ i : Fin 16, (T i = 2 ↔ i.val < 1) ∧ (T i = 1 ↔ 1 ≤ i.val ∧ i.val < 6)

def sumKey (T : Fin 16 → ℕ) (a : Fin 16) : ℕ := if T a = 2 then 0 else if T a = 1 then 1 else 2

theorem SumData.positioned (h : SumData R T 0) (hmono : Monotone (sumKey T)) : SumPos T := by
  obtain ⟨z, hTz, -, hT1, -, -⟩ := h.zero_row
  have hsum := h.sumT
  intro i
  have hc1 : (univ.filter fun j => sumKey T j < 1).card = 1 := by
    have hset : (univ.filter fun j => sumKey T j < 1) = {z} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      unfold sumKey
      by_cases hj : j = z
      · simp [hj, hTz]
      · have h1 := hT1 j hj
        have h2 : ¬ T j = 2 := by omega
        simp only [h2, ↓reduceIte, hj, iff_false]
        split_ifs <;> omega
    rw [hset, Finset.card_singleton]
  have hc2 : (univ.filter fun j => sumKey T j < 2).card = 6 := by
    have hterm : ∀ j, (if sumKey T j < 2 then 1 else 0) + (if j = z then 1 else 0) = T j := by
      intro j
      unfold sumKey
      by_cases hj : j = z
      · simp [hj, hTz]
      · have h1 := hT1 j hj
        have h2 : ¬ T j = 2 := by omega
        by_cases h3 : T j = 1
        · simp [h3, hj]
        · have h4 : T j = 0 := by omega
          simp [h4, hj]
    have hs : ∑ j, ((if sumKey T j < 2 then 1 else 0) + (if j = z then 1 else 0)) = ∑ j, T j :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [Finset.sum_add_distrib] at hs
    have hone : ∑ j : Fin 16, (if j = z then 1 else 0) = 1 := by simp
    rw [Finset.card_filter]
    omega
  have p1 := GramSearch.lt_iff_lt_card_of_monotone (sumKey T) hmono 1 i
  have p2 := GramSearch.lt_iff_lt_card_of_monotone (sumKey T) hmono 2 i
  rw [hc1] at p1
  rw [hc2] at p2
  by_cases hi : i = z
  · have hk : sumKey T i = 0 := by
      unfold sumKey
      simp [hi, hTz]
    rw [hk] at p1 p2
    have hTi : T i = 2 := by rw [hi]; exact hTz
    constructor
    · constructor
      · intro _
        omega
      · intro _
        exact hTi
    · constructor
      · intro h1
        omega
      · intro h1
        omega
  · have h1 := hT1 i hi
    by_cases h3 : T i = 1
    · have hk : sumKey T i = 1 := by
        unfold sumKey
        simp [h3]
      rw [hk] at p1 p2
      constructor
      · constructor
        · intro h2
          omega
        · intro h2
          omega
      · constructor
        · intro _
          omega
        · intro _
          exact h3
    · have h4 : T i = 0 := by omega
      have hk : sumKey T i = 2 := by
        unfold sumKey
        simp [h4]
      rw [hk] at p1 p2
      constructor
      · constructor
        · intro h2
          omega
        · intro h2
          omega
      · constructor
        · intro h2
          omega
        · intro h2
          omega

theorem SumData.exists_sortedX (h : SumData R T 0) (hpos : SumPos T) :
    ∃ R' T', SumData R' T' 0 ∧ SumPos T' ∧ SortedX R' := by
  have q1 := pos_of_sort (key2 R) 1 1
    (card_key_lt _ 1 (by norm_num) fun j => (key2_lt R j).1)
  have q2 := pos_of_sort (key2 R) 2 2
    (card_key_lt _ 2 (by norm_num) fun j => (key2_lt R j).2.1)
  have q6 : ∀ i : Fin 16, key2 R (Tuple.sort (key2 R) i) < 100 ↔ i.val < 6 := by
    have hcount : (univ.filter fun j => key2 R j < 100).card = 6 := by
      have h1 : (univ.filter fun j => key2 R j < 100) =
          univ.filter fun j : Fin 16 => j.val < 6 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (key2_lt R j).2.2
      rw [h1]
      exact card_val_lt 6 (by norm_num)
    exact pos_of_sort (key2 R) 100 6 hcount
  have hmono := Tuple.monotone_sort (key2 R)
  have s1 : ∀ i : Fin 16, (Tuple.sort (key2 R) i).val < 1 ↔ i.val < 1 := fun i =>
    (key2_lt R _).1.symm.trans (q1 i)
  have s2 : ∀ i : Fin 16, (Tuple.sort (key2 R) i).val < 2 ↔ i.val < 2 := fun i =>
    (key2_lt R _).2.1.symm.trans (q2 i)
  have s6 : ∀ i : Fin 16, (Tuple.sort (key2 R) i).val < 6 ↔ i.val < 6 := fun i =>
    (key2_lt R _).2.2.symm.trans (q6 i)
  have f0 : Tuple.sort (key2 R) 0 = 0 := by
    have h1 := (key2_lt R (Tuple.sort (key2 R) 0)).1.mp ((q1 0).mpr (by decide))
    exact Fin.ext (by simpa using h1)
  have f1 : Tuple.sort (key2 R) 1 = 1 := by
    have h1 := (s2 1).mpr (by decide)
    have h2 : ¬ (Tuple.sort (key2 R) 1).val < 1 := fun hlt =>
      absurd ((q1 1).mp ((key2_lt R _).1.mpr hlt)) (by decide)
    exact Fin.ext (by
      have : ((1 : Fin 16) : ℕ) = 1 := rfl
      omega)
  refine ⟨_, _, h.perm (Tuple.sort (key2 R)), ?_, ?_⟩
  · intro i
    show (T (Tuple.sort (key2 R) i) = 2 ↔ i.val < 1) ∧
      (T (Tuple.sort (key2 R) i) = 1 ↔ 1 ≤ i.val ∧ i.val < 6)
    have h1 := hpos (Tuple.sort (key2 R) i)
    have h2 := s1 i
    have h3 := s6 i
    constructor
    · exact h1.1.trans h2
    · rw [h1.2]
      omega
  · intro c' c hcc h3 h6
    have hle : c' ≤ c := by
      rw [Fin.le_def]
      omega
    have hm := hmono hle
    simp only [Function.comp_apply] at hm
    have a1 := s2 c
    have a2 := s6 c
    have b1 := s2 c'
    have b2 := s6 c'
    have e1 : key2 R (Tuple.sort (key2 R) c) = 2 + code2 R (Tuple.sort (key2 R) c) :=
      key2_mid R _ (by omega) (by omega)
    have e2 : key2 R (Tuple.sort (key2 R) c') = 2 + code2 R (Tuple.sort (key2 R) c') :=
      key2_mid R _ (by omega) (by omega)
    rw [e1, e2] at hm
    unfold code2 at hm ⊢
    simp only [f0, f1]
    omega

theorem SumData.exists_sortedO (h : SumData R T 0) (hpos : SumPos T) (hX : SortedX R) :
    ∃ R' T', SumData R' T' 0 ∧ SumPos T' ∧ SortedX R' ∧ SortedO R' := by
  have q : ∀ t : ℕ, t ≤ 6 → ∀ i : Fin 16, key3 R (Tuple.sort (key3 R) i) < t ↔ i.val < t :=
    fun t ht => pos_of_sort (key3 R) t t
      (card_key_lt _ t (by omega) fun j => key3_lt R j t ht)
  have hmono := Tuple.monotone_sort (key3 R)
  have s : ∀ t : ℕ, t ≤ 6 → ∀ i : Fin 16, (Tuple.sort (key3 R) i).val < t ↔ i.val < t :=
    fun t ht i => (key3_lt R _ t ht).symm.trans (q t ht i)
  have fix : ∀ i : Fin 16, i.val < 6 → Tuple.sort (key3 R) i = i := by
    intro i hi
    have h1 := (s (i.val + 1) (by omega) i).mpr (by omega)
    have h2 : ¬ (Tuple.sort (key3 R) i).val < i.val := fun hlt =>
      absurd ((s i.val (by omega) i).mp hlt) (by omega)
    exact Fin.ext (by omega)
  have s6 := s 6 (le_refl 6)
  have s1 := s 1 (by norm_num)
  have f0 := fix 0 (by decide)
  have f1 := fix 1 (by decide)
  have f2 := fix 2 (by decide)
  have f3 := fix 3 (by decide)
  have f4 := fix 4 (by decide)
  have f5 := fix 5 (by decide)
  refine ⟨_, _, h.perm (Tuple.sort (key3 R)), ?_, ?_, ?_⟩
  · intro i
    show (T (Tuple.sort (key3 R) i) = 2 ↔ i.val < 1) ∧
      (T (Tuple.sort (key3 R) i) = 1 ↔ 1 ≤ i.val ∧ i.val < 6)
    by_cases hi : i.val < 6
    · rw [fix i hi]
      exact hpos i
    · have h1 := hpos (Tuple.sort (key3 R) i)
      have h2 := s6 i
      have h3 := s1 i
      constructor
      · rw [h1.1]
        omega
      · rw [h1.2]
        omega
  · intro c' c hcc h3 h6
    have hc' : c'.val < 6 := by omega
    have h1 := hX c' c hcc h3 h6
    unfold code2 at h1 ⊢
    simp only [f0, f1, fix c h6, fix c' hc']
    exact h1
  · intro c' c hcc h7
    have hle : c' ≤ c := by
      rw [Fin.le_def]
      omega
    have hm := hmono hle
    simp only [Function.comp_apply] at hm
    have a1 := s6 c
    have b1 := s6 c'
    have e1 : key3 R (Tuple.sort (key3 R) c) = 6 + code6 R (Tuple.sort (key3 R) c) :=
      key3_hi R _ (by omega)
    have e2 : key3 R (Tuple.sort (key3 R) c') = 6 + code6 R (Tuple.sort (key3 R) c') :=
      key3_hi R _ (by omega)
    rw [e1, e2] at hm
    unfold code6 at hm ⊢
    simp only [f0, f1, f2, f3, f4, f5]
    omega

theorem SumData.pos_values (h : SumData R T 0) (hpos : SumPos T) :
    (∀ i : Fin 16, T i = SumSearch.tT i.val) ∧ ∀ c : Fin 16, R 0 c = SumSearch.tU c.val := by
  obtain ⟨z, hTz, hRzz, hT1, hzero, hone⟩ := h.zero_row
  have hz0 : z = 0 := by
    have h1 := ((hpos z).1.mp hTz)
    exact Fin.ext (by
      have : ((0 : Fin 16) : ℕ) = 0 := rfl
      omega)
  rw [hz0] at hTz hRzz hT1 hzero hone
  have hT : ∀ i : Fin 16, T i = SumSearch.tT i.val := by
    intro i
    have p := hpos i
    rw [SumSearch.tT_eq]
    by_cases h1 : i.val < 1
    · simp only [h1, ↓reduceIte]
      exact p.1.mpr h1
    · by_cases h6 : i.val < 6
      · simp only [h1, h6, ↓reduceIte]
        exact p.2.mpr ⟨by omega, h6⟩
      · simp only [h1, h6, ↓reduceIte]
        have hi0 : i ≠ 0 := by
          intro e
          rw [e] at h1
          exact h1 (by decide)
        have hle := hT1 i hi0
        have hn2 : ¬ T i = 1 := fun e => by
          have := p.2.mp e
          omega
        omega
  refine ⟨hT, ?_⟩
  intro c
  have hTc := hT c
  rw [SumSearch.tT_eq] at hTc
  simp only [SumSearch.tU, Bool.cond_eq_ite, Nat.blt_eq]
  by_cases h1 : c.val < 1
  · have hc0 : c = 0 := Fin.ext (by
      have : ((0 : Fin 16) : ℕ) = 0 := rfl
      omega)
    simp only [h1, ↓reduceIte]
    rw [hc0]
    exact hRzz
  · by_cases h6 : c.val < 6
    · simp only [h1, h6, ↓reduceIte] at hTc ⊢
      exact hzero c hTc
    · simp only [h1, h6, ↓reduceIte] at hTc ⊢
      exact hone c hTc

theorem SumData.canon (h : SumData R T 0) (hpos : SumPos T) (hX : SortedX R)
    (hO : SortedO R) : SumSearch.Canon (extM R) := by
  obtain ⟨hT, hR0⟩ := h.pos_values hpos
  have husum : ∀ (a : ℕ) (ha : a < 16),
      ∑ b : Fin 16, SumSearch.uadd b.val (R ⟨a, ha⟩ b) = SumSearch.tU a := by
    intro a ha
    rw [Finset.sum_eq_single (0 : Fin 16)]
    · rw [SumSearch.uadd_eq]
      have h0 : ((0 : Fin 16) : ℕ) < 1 := by decide
      simp only [h0, ↓reduceIte]
      rw [h.symm ⟨a, ha⟩ 0]
      exact hR0 ⟨a, ha⟩
    · intro b _ hb
      rw [SumSearch.uadd_eq]
      have hb1 : ¬ b.val < 1 := by
        intro hlt
        apply hb
        exact Fin.ext (by
          have : ((0 : Fin 16) : ℕ) = 0 := rfl
          omega)
      simp only [hb1, ↓reduceIte]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  refine
    { symm := fun a b => ?_
      row := fun a ha => ?_
      usum := fun a ha => ?_
      xsum := fun a ha => ?_
      quad := fun a b ha hb => ?_
      diag := fun a ha => ?_
      lexX := fun a c ha h3 h6 hk => ?_
      lexO := fun a c ha h7 hc hk => ?_ }
  · by_cases ha : a < 16
    · by_cases hb : b < 16
      · rw [extM_eq R a b ha hb, extM_eq R b a hb ha]
        exact h.symm _ _
      · simp [extM, hb]
    · simp [extM, ha]
  · have h1 := sum_extM R (fun _ x => x) a ha
    rw [h1]
    have h2 := h.row ⟨a, ha⟩
    have h3 := hT ⟨a, ha⟩
    dsimp only at h3
    unfold SumSearch.tS
    omega
  · have h1 := sum_extM R (fun b x => SumSearch.uadd b x) a ha
    rw [h1]
    exact husum a ha
  · have h1 := sum_extM R (fun b x => SumSearch.xadd b x) a ha
    rw [h1]
    have h2 := h.cross ⟨a, ha⟩
    have h3 := hT ⟨a, ha⟩
    dsimp only at h3
    have h4 := husum a ha
    have hterm : ∀ c : Fin 16, R ⟨a, ha⟩ c * T c =
        2 * SumSearch.uadd c.val (R ⟨a, ha⟩ c) + SumSearch.xadd c.val (R ⟨a, ha⟩ c) := by
      intro c
      rw [hT c, SumSearch.tT_eq, SumSearch.uadd_eq, SumSearch.xadd_eq]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, ← Finset.mul_sum,
      h4] at h2
    rw [h3] at h2
    rw [SumSearch.tT_eq] at h2
    simp only [SumSearch.tU, SumSearch.tX, Bool.cond_eq_ite, Nat.blt_eq] at h2 ⊢
    split_ifs at h2 ⊢ <;> omega
  · have h1 : ∑ c ∈ range 16, extM R a c * extM R b c =
        ∑ c : Fin 16, R ⟨a, ha⟩ c * R ⟨b, hb⟩ c := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [extM_eq R a c ha c.isLt, extM_eq R b c hb c.isLt]
    rw [h1, extM_eq R a b ha hb]
    have h2 := h.quad ⟨a, ha⟩ ⟨b, hb⟩
    have ta := hT ⟨a, ha⟩
    have tb := hT ⟨b, hb⟩
    dsimp only at ta tb
    rw [ta, tb] at h2
    rw [SumSearch.tq_eq]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte] at h2 ⊢
      omega
    · have hne : (⟨a, ha⟩ : Fin 16) ≠ ⟨b, hb⟩ := fun e => hab (congrArg Fin.val e)
      simp only [hne, hab, ↓reduceIte] at h2 ⊢
      omega
  · rw [extM_eq R a a ha ha]
    have h1 := h.diag ⟨a, ha⟩
    have h2 := hT ⟨a, ha⟩
    dsimp only at h2
    rw [h2] at h1
    exact h1
  · have hc : c < 16 := by omega
    have hc' : c - 1 < 16 := by omega
    have ha16 : a < 16 := by omega
    have hcode := hX ⟨c - 1, hc'⟩ ⟨c, hc⟩ (by simp; omega) h3 h6
    unfold code2 at hcode
    have e0 := h.entry_le 0 ⟨c, hc⟩
    have e0' := h.entry_le 0 ⟨c - 1, hc'⟩
    have e1 := h.entry_le 1 ⟨c, hc⟩
    have e1' := h.entry_le 1 ⟨c - 1, hc'⟩
    rw [extM_eq R a c ha16 hc, extM_eq R a (c - 1) ha16 hc']
    interval_cases a
    · exact (by omega : R 0 ⟨c, hc⟩ ≤ R 0 ⟨c - 1, hc'⟩)
    · have k0 := hk 0 (by norm_num)
      rw [extM_eq R 0 c (by norm_num) hc, extM_eq R 0 (c - 1) (by norm_num) hc'] at k0
      have k0' : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := k0
      exact (by omega : R 1 ⟨c, hc⟩ ≤ R 1 ⟨c - 1, hc'⟩)
  · have hc' : c - 1 < 16 := by omega
    have ha16 : a < 16 := by omega
    have hcode := hO ⟨c - 1, hc'⟩ ⟨c, hc⟩ (by simp; omega) h7
    unfold code6 at hcode
    have e0 := h.entry_le 0 ⟨c, hc⟩
    have e0' := h.entry_le 0 ⟨c - 1, hc'⟩
    have e1 := h.entry_le 1 ⟨c, hc⟩
    have e1' := h.entry_le 1 ⟨c - 1, hc'⟩
    have e2 := h.entry_le 2 ⟨c, hc⟩
    have e2' := h.entry_le 2 ⟨c - 1, hc'⟩
    have e3 := h.entry_le 3 ⟨c, hc⟩
    have e3' := h.entry_le 3 ⟨c - 1, hc'⟩
    have e4 := h.entry_le 4 ⟨c, hc⟩
    have e4' := h.entry_le 4 ⟨c - 1, hc'⟩
    have e5 := h.entry_le 5 ⟨c, hc⟩
    have e5' := h.entry_le 5 ⟨c - 1, hc'⟩
    have key : ∀ k : ℕ, ∀ hk16 : k < 16, k < a →
        R ⟨k, hk16⟩ ⟨c - 1, hc'⟩ = R ⟨k, hk16⟩ ⟨c, hc⟩ := by
      intro k hk16 hka
      have := hk k hka
      rwa [extM_eq R k (c - 1) hk16 hc', extM_eq R k c hk16 hc] at this
    rw [extM_eq R a c ha16 hc, extM_eq R a (c - 1) ha16 hc']
    interval_cases a
    · exact (by omega : R 0 ⟨c, hc⟩ ≤ R 0 ⟨c - 1, hc'⟩)
    · have k0 : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := key 0 (by norm_num) (by norm_num)
      exact (by omega : R 1 ⟨c, hc⟩ ≤ R 1 ⟨c - 1, hc'⟩)
    · have k0 : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := key 0 (by norm_num) (by norm_num)
      have k1 : R 1 ⟨c - 1, hc'⟩ = R 1 ⟨c, hc⟩ := key 1 (by norm_num) (by norm_num)
      exact (by omega : R 2 ⟨c, hc⟩ ≤ R 2 ⟨c - 1, hc'⟩)
    · have k0 : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := key 0 (by norm_num) (by norm_num)
      have k1 : R 1 ⟨c - 1, hc'⟩ = R 1 ⟨c, hc⟩ := key 1 (by norm_num) (by norm_num)
      have k2 : R 2 ⟨c - 1, hc'⟩ = R 2 ⟨c, hc⟩ := key 2 (by norm_num) (by norm_num)
      exact (by omega : R 3 ⟨c, hc⟩ ≤ R 3 ⟨c - 1, hc'⟩)
    · have k0 : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := key 0 (by norm_num) (by norm_num)
      have k1 : R 1 ⟨c - 1, hc'⟩ = R 1 ⟨c, hc⟩ := key 1 (by norm_num) (by norm_num)
      have k2 : R 2 ⟨c - 1, hc'⟩ = R 2 ⟨c, hc⟩ := key 2 (by norm_num) (by norm_num)
      have k3 : R 3 ⟨c - 1, hc'⟩ = R 3 ⟨c, hc⟩ := key 3 (by norm_num) (by norm_num)
      exact (by omega : R 4 ⟨c, hc⟩ ≤ R 4 ⟨c - 1, hc'⟩)
    · have k0 : R 0 ⟨c - 1, hc'⟩ = R 0 ⟨c, hc⟩ := key 0 (by norm_num) (by norm_num)
      have k1 : R 1 ⟨c - 1, hc'⟩ = R 1 ⟨c, hc⟩ := key 1 (by norm_num) (by norm_num)
      have k2 : R 2 ⟨c - 1, hc'⟩ = R 2 ⟨c, hc⟩ := key 2 (by norm_num) (by norm_num)
      have k3 : R 3 ⟨c - 1, hc'⟩ = R 3 ⟨c, hc⟩ := key 3 (by norm_num) (by norm_num)
      have k4 : R 4 ⟨c - 1, hc'⟩ = R 4 ⟨c, hc⟩ := key 4 (by norm_num) (by norm_num)
      exact (by omega : R 5 ⟨c, hc⟩ ≤ R 5 ⟨c - 1, hc'⟩)

theorem SumData.exists_canon (h : SumData R T 0) : ∃ M : ℕ → ℕ → ℕ, SumSearch.Canon M := by
  have h1 := h.perm (Tuple.sort (sumKey T))
  have hp1 : SumPos (fun a => T (Tuple.sort (sumKey T) a)) :=
    h1.positioned (Tuple.monotone_sort (sumKey T))
  obtain ⟨R2, T2, h2, hp2, hx2⟩ := h1.exists_sortedX hp1
  obtain ⟨R3, T3, h3, hp3, hx3, ho3⟩ := h2.exists_sortedO hp2 hx2
  exact ⟨extM R3, h3.canon hp3 hx3 ho3⟩

end SumSort

end Conway99
