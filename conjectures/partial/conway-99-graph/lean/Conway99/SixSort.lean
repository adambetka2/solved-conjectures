module

public import Conway99.SixOrbits
public import Conway99.SixSound
public import Conway99.GramSort

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SixSort

variable {R : Fin 16 → Fin 16 → ℕ} {B C : Fin 16 → ℕ}

theorem SixData.perm (h : SixData R B C) (σ : Equiv.Perm (Fin 16)) :
    SixData (fun a b => R (σ a) (σ b)) (fun a => B (σ a)) (fun a => C (σ a)) where
  symm a b := h.symm _ _
  leB a := h.leB _
  leC a := h.leC _
  disj a := h.disj _
  row a := by
    have h1 := h.row (σ a)
    rw [← Equiv.sum_comp σ (fun b => R (σ a) b)] at h1
    exact h1
  quad a b := by
    have h1 := h.quad (σ a) (σ b)
    rw [← Equiv.sum_comp σ (fun c => R (σ a) c * R (σ b) c)] at h1
    simp only [EmbeddingLike.apply_eq_iff_eq] at h1
    exact h1
  crossC a := by
    have h1 := h.crossC (σ a)
    rw [← Equiv.sum_comp σ (fun c => R (σ a) c * C c)] at h1
    exact h1
  crossB a := by
    have h1 := h.crossB (σ a)
    rw [← Equiv.sum_comp σ (fun c => R (σ a) c * B c)] at h1
    exact h1
  colC := by
    rw [Equiv.sum_comp σ C]
    exact h.colC
  colB := by
    rw [Equiv.sum_comp σ B]
    exact h.colB
  diag a := h.diag _

theorem SixData.entry_le (h : SixData R B C) (a c : Fin 16) : R a c ≤ 4 := by
  have h1 := h.quad a a
  simp only [↓reduceIte] at h1
  have h2 : R a c * R a c ≤ ∑ c, R a c * R a c :=
    Finset.single_le_sum (f := fun c => R a c * R a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  by_contra hcon
  have h5 : 5 ≤ R a c := by omega
  have h6 : 25 ≤ R a c * R a c := Nat.mul_le_mul h5 h5
  omega

def Positioned (B C : Fin 16 → ℕ) : Prop :=
  ∀ i : Fin 16, (C i = 1 ↔ i.val < 2) ∧ (B i = 1 ↔ 2 ≤ i.val ∧ i.val < 6)

def key1 (B C : Fin 16 → ℕ) (a : Fin 16) : ℕ := if C a = 1 then 0 else if B a = 1 then 1 else 2

theorem SixData.positioned (h : SixData R B C) (hmono : Monotone (key1 B C)) : Positioned B C := by
  intro i
  have hc1 : (univ.filter fun j => key1 B C j < 1).card = 2 := by
    rw [Finset.card_filter, ← h.colC]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := h.leC j
    unfold key1
    by_cases hC : C j = 1
    · simp [hC]
    · have hC0 : C j = 0 := by omega
      by_cases hB : B j = 1 <;> simp [hB, hC0]
  have hc2 : (univ.filter fun j => key1 B C j < 2).card = 6 := by
    have hsum : ∑ j, (C j + B j) = 6 := by rw [Finset.sum_add_distrib, h.colC, h.colB]
    rw [Finset.card_filter, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := h.leC j
    have h2 := h.leB j
    have h3 := h.disj j
    unfold key1
    by_cases hC : C j = 1
    · have hB0 : B j = 0 := by
        rw [hC, mul_one] at h3
        exact h3
      simp [hC, hB0]
    · have hC0 : C j = 0 := by omega
      by_cases hB : B j = 1
      · simp [hB, hC0]
      · have hB0 : B j = 0 := by omega
        simp [hC0, hB0]
  have p1 := GramSearch.lt_iff_lt_card_of_monotone (key1 B C) hmono 1 i
  have p2 := GramSearch.lt_iff_lt_card_of_monotone (key1 B C) hmono 2 i
  rw [hc1] at p1
  rw [hc2] at p2
  have h1 := h.leC i
  have h2 := h.leB i
  have h3 := h.disj i
  unfold key1 at p1 p2
  by_cases hC : C i = 1
  · have hB0 : B i = 0 := by
      rw [hC, mul_one] at h3
      exact h3
    simp only [hC, ↓reduceIte] at p1 p2
    omega
  · have hC0 : C i = 0 := by omega
    by_cases hB : B i = 1
    · simp only [hC, hB, ↓reduceIte] at p1 p2
      omega
    · have hB0 : B i = 0 := by omega
      simp only [hC, hB, ↓reduceIte] at p1 p2
      omega

theorem card_filter_comp (σ : Equiv.Perm (Fin 16)) (p : Fin 16 → Prop) [DecidablePred p] :
    (univ.filter fun j => p (σ j)).card = (univ.filter p).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ fun j => if p j then 1 else 0

theorem pos_of_sort (key : Fin 16 → ℕ) (t m : ℕ)
    (hcount : (univ.filter fun j => key j < t).card = m) (i : Fin 16) :
    key (Tuple.sort key i) < t ↔ i.val < m := by
  have h1 := GramSearch.lt_iff_lt_card_of_monotone (key ∘ Tuple.sort key)
    (Tuple.monotone_sort key) t i
  have h2 := card_filter_comp (Tuple.sort key) (fun j => key j < t)
  simp only [Function.comp_apply] at h1
  rw [h2, hcount] at h1
  exact h1

theorem card_val_lt (t : ℕ) (ht : t ≤ 16) : (univ.filter fun j : Fin 16 => j.val < t).card = t := by
  interval_cases t <;> decide

theorem card_key_lt (key : Fin 16 → ℕ) (t : ℕ) (ht : t ≤ 16)
    (hkey : ∀ j : Fin 16, key j < t ↔ j.val < t) :
    (univ.filter fun j => key j < t).card = t := by
  have h1 : (univ.filter fun j => key j < t) = univ.filter fun j : Fin 16 => j.val < t := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hkey j
  rw [h1]
  exact card_val_lt t ht

def code2 (R : Fin 16 → Fin 16 → ℕ) (i : Fin 16) : ℕ := (4 - R 0 i) * 5 + (4 - R 1 i)

def key2 (R : Fin 16 → Fin 16 → ℕ) (i : Fin 16) : ℕ :=
  if i.val < 2 then i.val else if i.val < 6 then 2 + code2 R i else 100 + i.val

def SortedX (R : Fin 16 → Fin 16 → ℕ) : Prop :=
  ∀ c' c : Fin 16, c'.val + 1 = c.val → 3 ≤ c.val → c.val < 6 → code2 R c' ≤ code2 R c

theorem key2_lt (R : Fin 16 → Fin 16 → ℕ) (j : Fin 16) :
    (key2 R j < 1 ↔ j.val < 1) ∧ (key2 R j < 2 ↔ j.val < 2) ∧ (key2 R j < 100 ↔ j.val < 6) := by
  unfold key2 code2
  split_ifs <;> omega

theorem key2_mid (R : Fin 16 → Fin 16 → ℕ) (j : Fin 16) (h1 : ¬ j.val < 2) (h2 : j.val < 6) :
    key2 R j = 2 + code2 R j := by
  unfold key2
  simp [h1, h2]

theorem SixData.exists_sortedX (h : SixData R B C) (hpos : Positioned B C) :
    ∃ R' B' C', SixData R' B' C' ∧ Positioned B' C' ∧ SortedX R' := by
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
  refine ⟨_, _, _, h.perm (Tuple.sort (key2 R)), ?_, ?_⟩
  · intro i
    show (C (Tuple.sort (key2 R) i) = 1 ↔ i.val < 2) ∧
      (B (Tuple.sort (key2 R) i) = 1 ↔ 2 ≤ i.val ∧ i.val < 6)
    have h1 := hpos (Tuple.sort (key2 R) i)
    have h2 := s2 i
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

def code6 (R : Fin 16 → Fin 16 → ℕ) (i : Fin 16) : ℕ :=
  (4 - R 0 i) * 3125 + (4 - R 1 i) * 625 + (4 - R 2 i) * 125 + (4 - R 3 i) * 25 +
    (4 - R 4 i) * 5 + (4 - R 5 i)

def key3 (R : Fin 16 → Fin 16 → ℕ) (i : Fin 16) : ℕ :=
  if i.val < 6 then i.val else 6 + code6 R i

def SortedO (R : Fin 16 → Fin 16 → ℕ) : Prop :=
  ∀ c' c : Fin 16, c'.val + 1 = c.val → 7 ≤ c.val → code6 R c' ≤ code6 R c

theorem key3_lt (R : Fin 16 → Fin 16 → ℕ) (j : Fin 16) (t : ℕ) (ht : t ≤ 6) :
    key3 R j < t ↔ j.val < t := by
  unfold key3
  split_ifs <;> omega

theorem key3_hi (R : Fin 16 → Fin 16 → ℕ) (j : Fin 16) (h1 : ¬ j.val < 6) :
    key3 R j = 6 + code6 R j := by
  unfold key3
  simp [h1]

theorem SixData.exists_sortedO (h : SixData R B C) (hpos : Positioned B C) (hX : SortedX R) :
    ∃ R' B' C', SixData R' B' C' ∧ Positioned B' C' ∧ SortedX R' ∧ SortedO R' := by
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
  have f0 := fix 0 (by decide)
  have f1 := fix 1 (by decide)
  have f2 := fix 2 (by decide)
  have f3 := fix 3 (by decide)
  have f4 := fix 4 (by decide)
  have f5 := fix 5 (by decide)
  refine ⟨_, _, _, h.perm (Tuple.sort (key3 R)), ?_, ?_, ?_⟩
  · intro i
    show (C (Tuple.sort (key3 R) i) = 1 ↔ i.val < 2) ∧
      (B (Tuple.sort (key3 R) i) = 1 ↔ 2 ≤ i.val ∧ i.val < 6)
    by_cases hi : i.val < 6
    · rw [fix i hi]
      exact hpos i
    · have h1 := hpos (Tuple.sort (key3 R) i)
      have h2 := s6 i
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

def extM (R : Fin 16 → Fin 16 → ℕ) (a b : ℕ) : ℕ :=
  if h : a < 16 ∧ b < 16 then R ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem extM_eq (R : Fin 16 → Fin 16 → ℕ) (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    extM R a b = R ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [extM, ha, hb]

theorem sum_extM (R : Fin 16 → Fin 16 → ℕ) (g : ℕ → ℕ → ℕ) (a : ℕ) (ha : a < 16) :
    ∑ b ∈ range 16, g b (extM R a b) = ∑ b : Fin 16, g b.val (R ⟨a, ha⟩ b) := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [extM_eq R a b ha b.isLt]

theorem SixData.canon (h : SixData R B C) (hpos : Positioned B C) (hX : SortedX R)
    (hO : SortedO R) : SixSearch.Canon (extM R) where
  symm a b := by
    by_cases ha : a < 16
    · by_cases hb : b < 16
      · rw [extM_eq R a b ha hb, extM_eq R b a hb ha]
        exact h.symm _ _
      · simp [extM, hb]
    · simp [extM, ha]
  row a ha := by
    have h1 := sum_extM R (fun _ x => x) a ha
    rw [h1]
    have h2 := h.row ⟨a, ha⟩
    have h3 := hpos ⟨a, ha⟩
    dsimp only at h3
    have h4 := h.leB ⟨a, ha⟩
    have h5 := h.leC ⟨a, ha⟩
    simp only [SixSearch.tS, Bool.cond_eq_ite, Nat.blt_eq] at *
    split_ifs <;> omega
  usum a ha := by
    have h1 := sum_extM R (fun b x => SixSearch.uadd b x) a ha
    rw [h1]
    have h2 := h.crossC ⟨a, ha⟩
    have h3 := hpos ⟨a, ha⟩
    dsimp only at h3
    have h4 := h.leB ⟨a, ha⟩
    have h5 := h.leC ⟨a, ha⟩
    have h6 : ∑ b : Fin 16, SixSearch.uadd b.val (R ⟨a, ha⟩ b) = ∑ c, R ⟨a, ha⟩ c * C c := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := hpos b
      have hb2 := h.leC b
      rw [SixSearch.uadd_eq]
      by_cases hlt : b.val < 2
      · rw [hb.1.mpr hlt]
        simp [hlt]
      · have : C b = 0 := by
          have : ¬ C b = 1 := fun hh => hlt (hb.1.mp hh)
          omega
        simp [hlt, this]
    rw [h6]
    simp only [SixSearch.tU, Bool.cond_eq_ite, Nat.blt_eq] at *
    split_ifs <;> omega
  xsum a ha := by
    have h1 := sum_extM R (fun b x => SixSearch.xadd b x) a ha
    rw [h1]
    have h2 := h.crossB ⟨a, ha⟩
    have h3 := hpos ⟨a, ha⟩
    dsimp only at h3
    have h4 := h.leB ⟨a, ha⟩
    have h5 := h.leC ⟨a, ha⟩
    have h6 : ∑ b : Fin 16, SixSearch.xadd b.val (R ⟨a, ha⟩ b) = ∑ c, R ⟨a, ha⟩ c * B c := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb := hpos b
      have hb2 := h.leB b
      rw [SixSearch.xadd_eq]
      by_cases hlt : 2 ≤ b.val ∧ b.val < 6
      · rw [hb.2.mpr hlt]
        simp [hlt]
      · have : B b = 0 := by
          have : ¬ B b = 1 := fun hh => hlt (hb.2.mp hh)
          omega
        simp [hlt, this]
    rw [h6]
    simp only [SixSearch.tX, Bool.cond_eq_ite, Nat.blt_eq] at *
    split_ifs <;> omega
  quad a b ha hb := by
    have h1 : ∑ c ∈ range 16, extM R a c * extM R b c =
        ∑ c : Fin 16, R ⟨a, ha⟩ c * R ⟨b, hb⟩ c := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [extM_eq R a c ha c.isLt, extM_eq R b c hb c.isLt]
    rw [h1, extM_eq R a b ha hb]
    have h2 := h.quad ⟨a, ha⟩ ⟨b, hb⟩
    have pa := hpos ⟨a, ha⟩
    have pb := hpos ⟨b, hb⟩
    dsimp only at pa pb
    have la := h.leB ⟨a, ha⟩
    have lb := h.leB ⟨b, hb⟩
    have ca := h.leC ⟨a, ha⟩
    have cb := h.leC ⟨b, hb⟩
    have hCC : C ⟨a, ha⟩ * C ⟨b, hb⟩ = if a < 2 ∧ b < 2 then 1 else 0 := by
      by_cases h1 : a < 2
      · by_cases h2 : b < 2
        · rw [pa.1.mpr h1, pb.1.mpr h2]
          simp [h1, h2]
        · have : C ⟨b, hb⟩ = 0 := by
            have : ¬ C ⟨b, hb⟩ = 1 := fun hh => h2 (pb.1.mp hh)
            omega
          simp [h2, this]
      · have : C ⟨a, ha⟩ = 0 := by
          have : ¬ C ⟨a, ha⟩ = 1 := fun hh => h1 (pa.1.mp hh)
          omega
        simp [h1, this]
    have hBB : B ⟨a, ha⟩ * B ⟨b, hb⟩ =
        if (2 ≤ a ∧ a < 6) ∧ (2 ≤ b ∧ b < 6) then 1 else 0 := by
      by_cases h1 : 2 ≤ a ∧ a < 6
      · by_cases h2 : 2 ≤ b ∧ b < 6
        · rw [pa.2.mpr h1, pb.2.mpr h2]
          simp [h1, h2]
        · have : B ⟨b, hb⟩ = 0 := by
            have : ¬ B ⟨b, hb⟩ = 1 := fun hh => h2 (pb.2.mp hh)
            omega
          simp [h2, this]
      · have : B ⟨a, ha⟩ = 0 := by
          have : ¬ B ⟨a, ha⟩ = 1 := fun hh => h1 (pa.2.mp hh)
          omega
        simp [h1, this]
    rw [hCC, hBB] at h2
    rw [SixSearch.tq_eq]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte] at h2 ⊢
      by_cases c1 : a < 2 ∧ a < 2 <;> by_cases c2 : (2 ≤ a ∧ a < 6) ∧ (2 ≤ a ∧ a < 6) <;>
        simp only [c1, c2, and_self, ↓reduceIte] at h2 ⊢ <;> omega
    · have hne : (⟨a, ha⟩ : Fin 16) ≠ ⟨b, hb⟩ := fun e => hab (congrArg Fin.val e)
      simp only [hne, hab, ↓reduceIte] at h2 ⊢
      by_cases c1 : a < 2 ∧ b < 2 <;> by_cases c2 : (2 ≤ a ∧ a < 6) ∧ (2 ≤ b ∧ b < 6) <;>
        simp only [c1, c2, and_self, ↓reduceIte] at h2 ⊢ <;> omega
  diag a ha := by
    have ha16 : a < 16 := by omega
    rw [extM_eq R a a ha16 ha16]
    exact h.diag ⟨a, ha16⟩ ((hpos ⟨a, ha16⟩).1.mpr ha)
  lexX a c ha h3 h6 hk := by
    have hc : c < 16 := by omega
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
  lexO a c ha h7 hc hk := by
    have hc' : c - 1 < 16 := by omega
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
    have key : ∀ k : ℕ, ∀ hk16 : k < 16, k < a → R ⟨k, hk16⟩ ⟨c - 1, hc'⟩ = R ⟨k, hk16⟩ ⟨c, hc⟩ := by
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

theorem SixData.exists_canon (h : SixData R B C) : ∃ M : ℕ → ℕ → ℕ, SixSearch.Canon M := by
  have h1 := h.perm (Tuple.sort (key1 B C))
  have hp1 : Positioned (fun a => B (Tuple.sort (key1 B C) a))
      (fun a => C (Tuple.sort (key1 B C) a)) :=
    h1.positioned (Tuple.monotone_sort (key1 B C))
  obtain ⟨R2, B2, C2, h2, hp2, hx2⟩ := h1.exists_sortedX hp1
  obtain ⟨R3, B3, C3, h3, hp3, hx3, ho3⟩ := h2.exists_sortedO hp2 hx2
  exact ⟨extM R3, h3.canon hp3 hx3 ho3⟩

end SixSort

end Conway99
