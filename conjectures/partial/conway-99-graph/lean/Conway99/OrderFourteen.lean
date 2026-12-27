module

public import Conway99.OrbitChart
public import Conway99.GroupCases

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section FourSets

def fourSet14 (s t : ZMod 14) : Finset (ZMod 14) := {s, -s, t, -t}

set_option maxRecDepth 1000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem four_parity14 (s t : ZMod 14) : s ≠ 0 → s ≠ 7 → t ≠ 0 → t ≠ 7 → t ≠ s → t ≠ -s →
    (∀ j ∈ fourSet14 s t, ((fourSet14 s t).filter fun x => x - j ∈ fourSet14 s t).card ≤ 1) →
    (∀ j : ZMod 14, j ∉ fourSet14 s t → j ≠ 0 →
      ((fourSet14 s t).filter fun x => x - j ∈ fourSet14 s t).card ≤ 2) →
    ((fourSet14 s t).filter fun x => x.val % 2 = 0).card = 2 ∧
      ((fourSet14 s t).filter fun x => x.val % 2 = 1).card = 2 := by
  revert s t
  decide +kernel

set_option maxRecDepth 1000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem card_fourSet14 (s t : ZMod 14) : s ≠ 0 → s ≠ 7 → t ≠ 0 → t ≠ 7 → t ≠ s → t ≠ -s →
    (fourSet14 s t).card = 4 := by
  revert s t
  decide +kernel

theorem neg_ne_self14 : ∀ t : ZMod 14, t ≠ 0 → t ≠ 7 → -t ≠ t := by decide

theorem neg_parity14 : ∀ t : ZMod 14, (-t).val % 2 = t.val % 2 := by decide

theorem even_card_of_neg_closed (T : Finset (ZMod 14)) (hneg : ∀ t ∈ T, -t ∈ T)
    (h0 : (0 : ZMod 14) ∉ T) (h7 : (7 : ZMod 14) ∉ T) : Even T.card := by
  have hsum : ∑ t ∈ T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _ h
      exact neg_ne_self14 t (fun h' => h0 (h' ▸ ht)) (fun h' => h7 (h' ▸ ht)) h
    · intro t ht
      exact hneg t ht
    · intro t _
      exact neg_neg t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem exists_fourSet14 (S : Finset (ZMod 14)) (h0 : (0 : ZMod 14) ∉ S)
    (h7 : (7 : ZMod 14) ∉ S) (hneg : ∀ t ∈ S, -t ∈ S) (hcard : S.card = 4) :
    ∃ s t : ZMod 14, s ≠ 0 ∧ s ≠ 7 ∧ t ≠ 0 ∧ t ≠ 7 ∧ t ≠ s ∧ t ≠ -s ∧ fourSet14 s t = S := by
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  have hs7 : s ≠ 7 := fun h => h7 (h ▸ hs)
  have hs' := hneg s hs
  have hS2 : ((S.erase s).erase (-s)).card = 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hs, hcard]
    exact Finset.mem_erase.mpr ⟨neg_ne_self14 s hs0 hs7, hs'⟩
  obtain ⟨t, ht⟩ : ((S.erase s).erase (-s)).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, Finset.mem_erase] at ht
  obtain ⟨hts', hts, htS⟩ := ht
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
  have ht7 : t ≠ 7 := fun h => h7 (h ▸ htS)
  have ht' := hneg t htS
  have hsub : fourSet14 s t ⊆ S := by
    intro x hx
    simp only [fourSet14, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact ⟨s, t, hs0, hs7, ht0, ht7, hts, hts', Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, card_fourSet14 s t hs0 hs7 ht0 ht7 hts hts'])⟩

theorem parts_mem_of_symmetric (S : Finset (ZMod 14)) (h0 : (0 : ZMod 14) ∉ S)
    (h7 : (7 : ZMod 14) ∉ S) (hneg : ∀ t ∈ S, -t ∈ S) (hcard : S.card ≤ 5)
    (hb1 : ∀ j ∈ S, (S.filter fun x => x - j ∈ S).card ≤ 1)
    (hb2 : ∀ j : ZMod 14, j ∉ S → j ≠ 0 → (S.filter fun x => x - j ∈ S).card ≤ 2) :
    ((S.filter fun x => x.val % 2 = 0).card = 0 ∨ (S.filter fun x => x.val % 2 = 0).card = 2) ∧
    ((S.filter fun x => x.val % 2 = 1).card = 0 ∨ (S.filter fun x => x.val % 2 = 1).card = 2) ∧
    (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 = 1).card = S.card := by
  have hsum : (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 = 1).card =
      S.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun x : ZMod 14 => x.val % 2 = 0)
    have hc : (S.filter fun x : ZMod 14 => ¬ x.val % 2 = 0) =
        S.filter fun x : ZMod 14 => x.val % 2 = 1 := by
      refine Finset.filter_congr fun x _ => ?_
      omega
    rw [hc] at h
    exact h
  have hE : Even (S.filter fun x : ZMod 14 => x.val % 2 = 0).card := by
    refine even_card_of_neg_closed _ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨hneg t ht.1, by rw [neg_parity14]; exact ht.2⟩
    · intro h
      exact h0 (Finset.mem_filter.mp h).1
    · intro h
      exact h7 (Finset.mem_filter.mp h).1
  have hO : Even (S.filter fun x : ZMod 14 => x.val % 2 = 1).card := by
    refine even_card_of_neg_closed _ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨hneg t ht.1, by rw [neg_parity14]; exact ht.2⟩
    · intro h
      exact h0 (Finset.mem_filter.mp h).1
    · intro h
      exact h7 (Finset.mem_filter.mp h).1
  have hSe := even_card_of_neg_closed S hneg h0 h7
  obtain ⟨ke, hke⟩ := hE
  obtain ⟨ko, hko⟩ := hO
  obtain ⟨ks, hks⟩ := hSe
  by_cases h4 : S.card = 4
  · obtain ⟨s, t, hs0, hs7, ht0, ht7, hts, hts', hEq⟩ := exists_fourSet14 S h0 h7 hneg h4
    subst hEq
    obtain ⟨he, ho⟩ := four_parity14 s t hs0 hs7 ht0 ht7 hts hts' hb1 hb2
    exact ⟨Or.inr he, Or.inr ho, hsum⟩
  · refine ⟨?_, ?_, hsum⟩ <;> omega

theorem sum_range_even (T : Finset (ZMod 14)) :
    ∑ k ∈ Finset.range 7, (if ((2 * k : ℕ) : ZMod 14) ∈ T then 1 else 0) =
      (T.filter fun x => x.val % 2 = 0).card := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij (fun k _ => ((2 * k : ℕ) : ZMod 14)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter]
    refine ⟨hk.2, ?_⟩
    rw [ZMod.val_natCast]
    omega
  · intro k₁ h₁ k₂ h₂ h
    have hl₁ := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hl₂ := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have hmod := (ZMod.natCast_eq_natCast_iff' (2 * k₁) (2 * k₂) 14).mp h
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hlt := ZMod.val_lt x
    have hx2 : 2 * (x.val / 2) = x.val := by omega
    refine ⟨x.val / 2, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range, hx2, ZMod.natCast_zmod_val]
      exact ⟨by omega, hx.1⟩
    · rw [hx2, ZMod.natCast_zmod_val]

theorem moments_le_six {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → ℕ)
    (hle : ∀ c ∈ s, h c ≤ 6) :
    s.card = ∑ k ∈ Finset.range 7, (s.filter fun c => h c = k).card ∧
    ∑ c ∈ s, h c = ∑ k ∈ Finset.range 7, k * (s.filter fun c => h c = k).card ∧
    ∑ c ∈ s, h c * h c = ∑ k ∈ Finset.range 7, k * k * (s.filter fun c => h c = k).card := by
  have hmaps : ∀ c ∈ s, h c ∈ Finset.range 7 := fun c hc =>
    Finset.mem_range.mpr (by have := hle c hc; omega)
  refine ⟨Finset.card_eq_sum_card_fiberwise hmaps, ?_, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun c => h c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  · rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun c => h c * h c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ c ∈ s.filter (fun c => h c = k), h c * h c = k * k := by
      intro c hc
      rw [(Finset.mem_filter.mp hc).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]

theorem even_card_symm_pairs (t : Finset (Fin 7)) (P : Fin 7 → Fin 7 → Prop) [DecidableRel P]
    (hP : ∀ a b, P a b → P b a) :
    Even ((t ×ˢ t).filter fun q : Fin 7 × Fin 7 => q.1 ≠ q.2 ∧ P q.1 q.2).card := by
  have hsum : ∑ _q ∈ (t ×ˢ t).filter (fun q : Fin 7 × Fin 7 => q.1 ≠ q.2 ∧ P q.1 q.2),
      (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro q _
      decide
    · intro q hq _ h
      have h1 : q.2 = q.1 := congrArg Prod.fst h
      exact (Finset.mem_filter.mp hq).2.1 h1.symm
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, Ne.symm hq.2.1, hP _ _ hq.2.2⟩
    · intro q _
      rfl
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem card_pairs_eq_sum (t : Finset (Fin 7)) (P : Fin 7 → Fin 7 → Prop) [DecidableRel P] :
    ((t ×ˢ t).filter fun q : Fin 7 × Fin 7 => q.1 ≠ q.2 ∧ P q.1 q.2).card =
      ∑ a ∈ t, ((t.erase a).filter fun c => P a c).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hset : (t.erase a).filter (fun c => P a c) = t.filter fun c => a ≠ c ∧ P a c := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, Ne.symm h1, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨⟨Ne.symm h1, h2⟩, h3⟩
  rw [hset, Finset.card_filter]

theorem no_fourteen_matrix (R : Fin 7 → Fin 7 → ℕ) (N : Fin 7 → Prop) [DecidablePred N]
    (hsym : ∀ a b, R a b = R b a)
    (hN : ∑ a, (if N a then 1 else 0) = 1)
    (hrow : ∀ a, ∑ b, R a b + (if N a then 1 else 0) = 14)
    (hsq : ∀ a, ∑ c, R a c * R a c + R a a + 14 * (if N a then 1 else 0) = 40)
    (hd1 : ∀ a, N a → R a a = 1)
    (hd2 : ∀ a, ¬ N a → R a a = 0 ∨ R a a = 2)
    (hD : ∑ a, R a a = 7) : False := by
  have hcardN : (univ.filter N).card = 1 := by
    rw [Finset.card_filter]
    exact hN
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcardN
  have hNa₀ : N a₀ := by
    have : a₀ ∈ univ.filter N := by rw [ha₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hnotN : ∀ a, a ≠ a₀ → ¬ N a := by
    intro a hne ha
    have : a ∈ univ.filter N := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    rw [ha₀, Finset.mem_singleton] at this
    exact hne this
  have hrow0 := hrow a₀
  have hsq0 := hsq a₀
  simp only [hNa₀, ↓reduceIte] at hrow0 hsq0
  have hd0 := hd1 a₀ hNa₀
  have hs1 : R a₀ a₀ + ∑ b ∈ univ.erase a₀, R a₀ b = ∑ b, R a₀ b :=
    Finset.add_sum_erase univ (fun b => R a₀ b) (Finset.mem_univ a₀)
  have hs2 : R a₀ a₀ * R a₀ a₀ + ∑ b ∈ univ.erase a₀, R a₀ b * R a₀ b =
      ∑ b, R a₀ b * R a₀ b :=
    Finset.add_sum_erase univ (fun b => R a₀ b * R a₀ b) (Finset.mem_univ a₀)
  have hcard6 : (univ.erase a₀ : Finset (Fin 7)).card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hdd0 : R a₀ a₀ * R a₀ a₀ = 1 := by rw [hd0]
  have h1 : ∑ b ∈ univ.erase a₀, R a₀ b * R a₀ b = 24 := by omega
  have h2 : ∑ b ∈ univ.erase a₀, R a₀ b = 12 := by omega
  have hzero : ∑ b ∈ univ.erase a₀, ((R a₀ b : ℤ) - 2) ^ 2 = 0 := by
    have e : ∀ b, ((R a₀ b : ℤ) - 2) ^ 2 =
        ((R a₀ b * R a₀ b : ℕ) : ℤ) - 4 * ((R a₀ b : ℕ) : ℤ) + 4 := by
      intro b
      push_cast
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      ← Nat.cast_sum, Finset.sum_const, hcard6, h1, h2]
    norm_num
  have htwo : ∀ b, b ≠ a₀ → R a₀ b = 2 := by
    intro b hb
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hzero b
      (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
    have h' : (R a₀ b : ℤ) - 2 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      exact this
    omega
  obtain ⟨t, ht⟩ : ∃ t : Finset (Fin 7), t = univ.erase a₀ := ⟨_, rfl⟩
  have hcardt : t.card = 6 := by rw [ht]; exact hcard6
  have hw : ∀ a ∈ t, 2 * (((t.erase a).filter fun c => R a c = 0).card +
      ((t.erase a).filter fun c => R a c = 4).card) = 2 + R a a := by
    intro a hat
    have hane : a ≠ a₀ := by
      rw [ht] at hat
      exact (Finset.mem_erase.mp hat).1
    have hNa := hnotN a hane
    have hra := hrow a
    have hsa := hsq a
    simp only [hNa, ↓reduceIte, add_zero, mul_zero] at hra hsa
    have h2a : R a a₀ = 2 := by
      rw [hsym]
      exact htwo a hane
    have h2a' : R a a₀ * R a a₀ = 4 := by rw [h2a]
    have e1 : R a a₀ + ∑ c ∈ t, R a c = ∑ c, R a c := by
      rw [ht]
      exact Finset.add_sum_erase univ (fun c => R a c) (Finset.mem_univ a₀)
    have e2 : R a a + ∑ c ∈ t.erase a, R a c = ∑ c ∈ t, R a c :=
      Finset.add_sum_erase t (fun c => R a c) hat
    have e3 : R a a₀ * R a a₀ + ∑ c ∈ t, R a c * R a c = ∑ c, R a c * R a c := by
      rw [ht]
      exact Finset.add_sum_erase univ (fun c => R a c * R a c) (Finset.mem_univ a₀)
    have e4 : R a a * R a a + ∑ c ∈ t.erase a, R a c * R a c = ∑ c ∈ t, R a c * R a c :=
      Finset.add_sum_erase t (fun c => R a c * R a c) hat
    have hle6 : ∀ c ∈ t.erase a, R a c ≤ 6 := by
      intro c _
      have : R a c * R a c ≤ ∑ c, R a c * R a c :=
        Finset.single_le_sum (f := fun c => R a c * R a c) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ c)
      nlinarith
    obtain ⟨m0, m1, m2⟩ := moments_le_six (t.erase a) (fun c => R a c) hle6
    have hc5 : (t.erase a).card = 5 := by
      rw [Finset.card_erase_of_mem hat, hcardt]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at m0 m1 m2
    generalize ((t.erase a).filter fun c => R a c = 0).card = n0 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 1).card = n1 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 2).card = n2 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 3).card = n3 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 4).card = n4 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 5).card = n5 at m0 m1 m2 ⊢
    generalize ((t.erase a).filter fun c => R a c = 6).card = n6 at m0 m1 m2 ⊢
    rcases hd2 a hNa with hd | hd
    · have hdd : R a a * R a a = 0 := by rw [hd]
      have b6 : n6 ≤ 1 := by omega
      have b5 : n5 ≤ 1 := by omega
      have b4 : n4 ≤ 2 := by omega
      have b3 : n3 ≤ 4 := by omega
      interval_cases n6 <;> interval_cases n5 <;> interval_cases n4 <;> interval_cases n3 <;>
        omega
    · have hdd : R a a * R a a = 4 := by rw [hd]
      have b6 : n6 ≤ 1 := by omega
      have b5 : n5 ≤ 1 := by omega
      have b4 : n4 ≤ 2 := by omega
      have b3 : n3 ≤ 4 := by omega
      interval_cases n6 <;> interval_cases n5 <;> interval_cases n4 <;> interval_cases n3 <;>
        omega
  have hP0 := even_card_symm_pairs t (fun a c => R a c = 0)
    (fun a b h => by rw [hsym]; exact h)
  have hP4 := even_card_symm_pairs t (fun a c => R a c = 4)
    (fun a b h => by rw [hsym]; exact h)
  rw [card_pairs_eq_sum t (fun a c => R a c = 0)] at hP0
  rw [card_pairs_eq_sum t (fun a c => R a c = 4)] at hP4
  have hsumw : 2 * ∑ a ∈ t, (((t.erase a).filter fun c => R a c = 0).card +
      ((t.erase a).filter fun c => R a c = 4).card) = ∑ a ∈ t, (2 + R a a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hw
  have hDt : R a₀ a₀ + ∑ a ∈ t, R a a = ∑ a, R a a := by
    rw [ht]
    exact Finset.add_sum_erase univ (fun a => R a a) (Finset.mem_univ a₀)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, hcardt, smul_eq_mul]
    at hsumw
  obtain ⟨k0, hk0⟩ := hP0
  obtain ⟨k4, hk4⟩ := hP4
  omega

end FourSets

section OrderFourteen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fixed_of_pow_fourteen {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (ρ : SimpleGraph.Aut G) (hρ : orderOf ρ = 14) (u : V) (hu : ρ u = u) (j : ℕ) (hj0 : 0 < j)
    (hj : j < 14) (v : V) (hv : (ρ ^ j) v = v) : v = u := by
  have hne : ρ ^ j ≠ 1 := pow_ne_one_of_lt_orderOf hj0.ne' (by rw [hρ]; exact hj)
  have hord1 : orderOf (ρ ^ j) ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
  have hdvd : orderOf (ρ ^ j) ∣ 14 := by
    rw [← hρ]
    exact orderOf_pow_dvd j
  have hpos : 0 < orderOf (ρ ^ j) := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hord1
  have hordq : orderOf ((ρ ^ j) ^ (orderOf (ρ ^ j) / q)) = q :=
    orderOf_pow_orderOf_div hpos.ne' hqd
  have hq14 : q ∣ 14 := hqd.trans hdvd
  have hfixu : ((ρ ^ j) ^ (orderOf (ρ ^ j) / q)) u = u := by
    rw [← pow_mul, SimpleGraph.Aut.pow_apply]
    exact Function.iterate_fixed hu _
  have hfixv : ((ρ ^ j) ^ (orderOf (ρ ^ j) / q)) v = v := by
    rw [SimpleGraph.Aut.pow_apply]
    exact Function.iterate_fixed hv _
  have hcard : (fixedFinset ((ρ ^ j) ^ (orderOf (ρ ^ j) / q))).card = 1 := by
    have hq27 : q = 2 ∨ q = 7 := by
      have h1 : q ∣ 2 * 7 := by norm_num; exact hq14
      rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)
    rcases hq27 with rfl | rfl
    · exact (involution_fixed_structure hG _ hordq).1
    · exact (fixed_card_exact_of_prime_order hG _).2.1 hordq
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hum : u ∈ fixedFinset ((ρ ^ j) ^ (orderOf (ρ ^ j) / q)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfixu⟩
  have hvm : v ∈ fixedFinset ((ρ ^ j) ^ (orderOf (ρ ^ j) / q)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hfixv⟩
  rw [hw, Finset.mem_singleton] at hum hvm
  rw [hvm, hum]

theorem exists_fixed_of_order_fourteen {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) (hρ : orderOf ρ = 14) :
    ∃ u : V, ρ u = u ∧ fixedFinset ρ = {u} ∧ (ρ ^ 7) u = u := by
  have h2 : orderOf (ρ ^ 7) = 2 := by
    rw [orderOf_pow' ρ (by norm_num : (7 : ℕ) ≠ 0), hρ]
    decide
  obtain ⟨hfix1, _, _⟩ := involution_fixed_structure hG (ρ ^ 7) h2
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huτ : (ρ ^ 7) u = u := by
    have hm : u ∈ fixedFinset (ρ ^ 7) := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have huρ : ρ u = u := by
    have hm : ρ u ∈ fixedFinset (ρ ^ 7) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← SimpleGraph.Aut.mul_apply, ← pow_succ, pow_succ', SimpleGraph.Aut.mul_apply, huτ]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  refine ⟨u, huρ, ?_, huτ⟩
  ext v
  simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    exact fixed_of_pow_fourteen hG ρ hρ u huρ 1 (by norm_num) (by norm_num) v (by simpa using hv)
  · rintro rfl
    exact huρ

theorem exists_chart_fourteen {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (ρ : SimpleGraph.Aut G) (hρ : orderOf ρ = 14) :
    ∃ (u : V) (C : OrbitChart G 7 14), C.ρ = ρ ∧ ρ u = u ∧ fixedFinset ρ = {u} := by
  obtain ⟨u, hu, hfix, _⟩ := exists_fixed_of_order_fourteen hG ρ hρ
  have hpow : ρ ^ 14 = 1 := by
    rw [← hρ]
    exact pow_orderOf_eq_one ρ
  obtain ⟨n, C, hC⟩ := exists_orbitChart (p := 14) ρ hpow (fun j hj0 hj v hv h => hv (by
    have := fixed_of_pow_fourteen hG ρ hρ u hu j hj0 hj v h
    rw [this]
    exact hu))
  have hcount := C.sum_eq (fun _ => 1)
  rw [hC, hfix] at hcount
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_singleton, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, hG.card_eq] at hcount
  have hn : n = 7 := by omega
  subst hn
  exact ⟨u, C, hC, hu, hfix⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fixNb_eq (C : OrbitChart G 7 14) (u : V) (hfix : fixedFinset C.ρ = {u}) (a : Fin 7) :
    C.fixNb a = if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := by
  unfold OrbitChart.fixNb
  rw [hfix, Finset.filter_singleton]
  split_ifs <;> simp

theorem fixCommon_eq (C : OrbitChart G 7 14) (u : V) (hfix : fixedFinset C.ρ = {u})
    (a b : Fin 7) :
    C.fixCommon a b = if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj (C.Ψ (b, 0)) u then 1 else 0 := by
  unfold OrbitChart.fixCommon
  rw [hfix, Finset.filter_singleton]
  split_ifs <;> simp

theorem sum_nbr_orbits (hG : IsConway99 G) (C : OrbitChart G 7 14) (u : V)
    (hfix : fixedFinset C.ρ = {u}) :
    ∑ a : Fin 7, (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) = 1 := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  have h := hG.degree_eq u
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter, C.sum_eq, hfix, Fintype.sum_prod_type] at h
  simp only [Finset.sum_singleton, G.not_adj_self, ite_false, zero_add] at h
  have hterm : ∀ a : Fin 7, ∑ t : ZMod 14, (if G.Adj u (C.Ψ (a, t)) then 1 else 0) =
      14 * (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) := by
    intro a
    have hc : ∀ t : ZMod 14, (if G.Adj u (C.Ψ (a, t)) then 1 else 0) =
        if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := by
      intro t
      have e : G.Adj u (C.Ψ (a, t)) ↔ G.Adj (C.Ψ (a, 0)) u := by
        rw [G.adj_comm (C.Ψ (a, 0)) u]
        exact C.adj_fixed u hu a t 0
      by_cases h1 : G.Adj (C.Ψ (a, 0)) u <;> simp [h1, e]
    rw [Finset.sum_congr rfl fun t _ => hc t, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum] at h
  omega

theorem moved_involution_eq (hG : IsConway99 G) (τ : SimpleGraph.Aut G) (hτ : orderOf τ = 2)
    (u : V) (hu : τ u = u) : movedToNeighborFinset τ = G.neighborFinset u := by
  obtain ⟨_, hmoved, hflip⟩ := involution_fixed_structure hG τ hτ
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hflip u a hu (G.mem_neighborFinset.mp ha)⟩
  · rw [hmoved]
    have := hG.degree_eq u
    unfold SimpleGraph.degree at this
    omega

theorem seven_mem_S_iff (hG : IsConway99 G) (C : OrbitChart G 7 14) (hρ : orderOf C.ρ = 14)
    (u : V) (hfix : fixedFinset C.ρ = {u}) (a : Fin 7) :
    (7 : ZMod 14) ∈ C.S a a ↔ G.Adj (C.Ψ (a, 0)) u := by
  have h2 : orderOf (C.ρ ^ 7) = 2 := by
    rw [orderOf_pow' C.ρ (by norm_num : (7 : ℕ) ≠ 0), hρ]
    decide
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  have hm := moved_involution_eq hG (C.ρ ^ 7) h2 u (C.pow_fixed u hu 7)
  have hΨ : C.Ψ (a, 7) = (C.ρ ^ 7) (C.Ψ (a, 0)) := by
    rw [C.pow_natCast]
    simp
  rw [C.mem_S, hΨ]
  have h1 : G.Adj (C.Ψ (a, 0)) ((C.ρ ^ 7) (C.Ψ (a, 0))) ↔
      C.Ψ (a, 0) ∈ movedToNeighborFinset (C.ρ ^ 7) := by
    simp [movedToNeighborFinset]
  rw [h1, hm, G.mem_neighborFinset, G.adj_comm]

theorem R_self_of_nbr (hG : IsConway99 G) (C : OrbitChart G 7 14) (hρ : orderOf C.ρ = 14)
    (u : V) (hfix : fixedFinset C.ρ = {u}) (a : Fin 7) (ha : G.Adj (C.Ψ (a, 0)) u) :
    C.R a a = 1 := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, hNdeg1, _⟩ := hloc u
  have h1 := hNdeg1 (C.Ψ (a, 0)) (G.mem_neighborFinset.mpr (G.symm ha))
  have hle : C.R a a ≤ 1 := by
    rw [← h1]
    unfold OrbitChart.R
    refine Finset.card_le_card_of_injOn (fun t => C.Ψ (a, t)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, C.mem_S] at ht
      rw [Finset.mem_coe, Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨(C.adj_fixed u hu a t 0).mpr (G.symm ha), ht⟩
    · intro t₁ _ t₂ _ h
      exact (Prod.mk.inj (C.inj h)).2
  have hge : 1 ≤ C.R a a :=
    Finset.card_pos.mpr ⟨7, (seven_mem_S_iff hG C hρ u hfix a).mpr ha⟩
  omega

theorem parts_of_nonNbr (hG : IsConway99 G) (C : OrbitChart G 7 14) (hρ : orderOf C.ρ = 14)
    (u : V) (hfix : fixedFinset C.ρ = {u}) (a : Fin 7) (ha : ¬ G.Adj (C.Ψ (a, 0)) u) :
    (((C.S a a).filter fun x => x.val % 2 = 0).card = 0 ∨
      ((C.S a a).filter fun x => x.val % 2 = 0).card = 2) ∧
    (((C.S a a).filter fun x => x.val % 2 = 1).card = 0 ∨
      ((C.S a a).filter fun x => x.val % 2 = 1).card = 2) ∧
    ((C.S a a).filter fun x => x.val % 2 = 0).card +
      ((C.S a a).filter fun x => x.val % 2 = 1).card = C.R a a := by
  have h7 : (7 : ZMod 14) ∉ C.S a a := fun h => ha ((seven_mem_S_iff hG C hρ u hfix a).mp h)
  have hq := C.quadratic hG a a
  rw [fixCommon_eq C u hfix] at hq
  simp only [ha, and_self, ite_false, mul_zero, add_zero, ite_true] at hq
  have hle : C.R a a * C.R a a ≤ ∑ c, C.R a c * C.R a c :=
    Finset.single_le_sum (f := fun c => C.R a c * C.R a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have hcard : (C.S a a).card ≤ 5 := by
    change C.R a a ≤ 5
    nlinarith
  refine parts_mem_of_symmetric (C.S a a) (C.zero_notMem_S a) h7
    (fun t ht => (C.mem_S_neg a a t).mp ht) hcard ?_ ?_
  · intro j hj
    have hle := C.card_filter_sub_le a j
    have hadj : G.Adj (C.Ψ (a, 0)) (C.Ψ (a, j)) := (C.mem_S a a j).mp hj
    rw [hG.card_commonNeighborFinset_adj hadj] at hle
    exact hle
  · intro j hj hj0
    have hle := C.card_filter_sub_le a j
    have hnadj : ¬ G.Adj (C.Ψ (a, 0)) (C.Ψ (a, j)) := fun h => hj ((C.mem_S a a j).mpr h)
    have hne : C.Ψ (a, 0) ≠ C.Ψ (a, j) := by
      intro h
      exact hj0 (Prod.mk.inj (C.inj h)).2.symm
    rw [hG.card_commonNeighborFinset_not_adj hne hnadj] at hle
    exact hle

theorem card_fixed_pow_fourteen (hG : IsConway99 G) (ρ : SimpleGraph.Aut G)
    (hρ : orderOf ρ = 14) (u : V) (hu : ρ u = u) (j : ℕ) (hj : j < 14) :
    (fixedFinset (ρ ^ j)).card = if j = 0 then 99 else 1 := by
  by_cases h0 : j = 0
  · subst h0
    have : fixedFinset (ρ ^ 0) = univ := by
      ext v
      simp [fixedFinset]
    rw [this, Finset.card_univ, hG.card_eq]
    rfl
  · simp only [h0, ↓reduceIte]
    have : fixedFinset (ρ ^ j) = {u} := by
      ext v
      simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hv
        exact fixed_of_pow_fourteen hG ρ hρ u hu j (Nat.pos_of_ne_zero h0) hj v hv
      · rintro rfl
        rw [SimpleGraph.Aut.pow_apply]
        exact Function.iterate_fixed hu j
    rw [this, Finset.card_singleton]

theorem trace_fourteen (hG : IsConway99 G) (C : OrbitChart G 7 14) (hρ : orderOf C.ρ = 14)
    (u : V) (hfix : fixedFinset C.ρ = {u}) :
    (∃ m : ℕ, 14 * ∑ a : Fin 7, C.R a a + 448 = 98 * m + 252) ∧
    (∃ m : ℕ, 14 * ∑ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card + 420 =
      49 * m + 126) := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  constructor
  · obtain ⟨m, hm⟩ := cyclic_trace_identity hG C.ρ (n := 14) (by norm_num) C.pow_eq
    refine ⟨m, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    have hfx : ∑ j ∈ Finset.range 14, (fixedFinset (C.ρ ^ j)).card = 112 := by
      rw [Finset.sum_congr rfl fun j hj =>
        card_fixed_pow_fourteen hG C.ρ hρ u hu j (Finset.mem_range.mp hj)]
      decide
    have hmv : ∑ j ∈ Finset.range 14, (movedToNeighborFinset (C.ρ ^ j)).card =
        14 * ∑ a : Fin 7, C.R a a := by
      calc ∑ j ∈ Finset.range 14, (movedToNeighborFinset (C.ρ ^ j)).card
          = ∑ j ∈ Finset.range 14,
              14 * ∑ a : Fin 7, (if (j : ZMod 14) ∈ C.S a a then 1 else 0) :=
            Finset.sum_congr rfl fun j _ => C.card_moved_pow j
        _ = 14 * ∑ j ∈ Finset.range 14,
              ∑ a : Fin 7, (if (j : ZMod 14) ∈ C.S a a then 1 else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = 14 * ∑ a : Fin 7,
              ∑ j ∈ Finset.range 14, (if (j : ZMod 14) ∈ C.S a a then 1 else 0) := by
            rw [Finset.sum_comm]
        _ = 14 * ∑ a : Fin 7, C.R a a := by
            rw [Finset.sum_congr rfl fun a _ => OrbitChart.sum_range_mem (C.S a a)]
            rfl
    rw [hfx, hmv] at hm
    omega
  · have hpow7 : (C.ρ ^ 2) ^ 7 = 1 := by
      rw [← pow_mul]
      exact C.pow_eq
    obtain ⟨m, hm⟩ := cyclic_trace_identity hG (C.ρ ^ 2) (n := 7) (by norm_num) hpow7
    refine ⟨m, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
    have hfx : ∑ k ∈ Finset.range 7, (fixedFinset ((C.ρ ^ 2) ^ k)).card = 105 := by
      have hterm : ∀ k ∈ Finset.range 7, (fixedFinset ((C.ρ ^ 2) ^ k)).card =
          if k = 0 then 99 else 1 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← pow_mul, card_fixed_pow_fourteen hG C.ρ hρ u hu (2 * k) (by omega)]
        by_cases h0 : k = 0
        · simp [h0]
        · have : 2 * k ≠ 0 := by omega
          simp [h0, this]
      rw [Finset.sum_congr rfl hterm]
      decide
    have hmv : ∑ k ∈ Finset.range 7, (movedToNeighborFinset ((C.ρ ^ 2) ^ k)).card =
        14 * ∑ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card := by
      calc ∑ k ∈ Finset.range 7, (movedToNeighborFinset ((C.ρ ^ 2) ^ k)).card
          = ∑ k ∈ Finset.range 7,
              14 * ∑ a : Fin 7, (if ((2 * k : ℕ) : ZMod 14) ∈ C.S a a then 1 else 0) :=
            Finset.sum_congr rfl fun k _ => by
              rw [← pow_mul]
              exact C.card_moved_pow (2 * k)
        _ = 14 * ∑ k ∈ Finset.range 7,
              ∑ a : Fin 7, (if ((2 * k : ℕ) : ZMod 14) ∈ C.S a a then 1 else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = 14 * ∑ a : Fin 7,
              ∑ k ∈ Finset.range 7, (if ((2 * k : ℕ) : ZMod 14) ∈ C.S a a then 1 else 0) := by
            rw [Finset.sum_comm]
        _ = 14 * ∑ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card := by
            rw [Finset.sum_congr rfl fun a _ => sum_range_even (C.S a a)]
    rw [hfx, hmv] at hm
    omega

theorem diag_fourteen (hG : IsConway99 G) (C : OrbitChart G 7 14) (hρ : orderOf C.ρ = 14)
    (u : V) (hfix : fixedFinset C.ρ = {u}) :
    (∀ a, G.Adj (C.Ψ (a, 0)) u → C.R a a = 1) ∧
    (∀ a, ¬ G.Adj (C.Ψ (a, 0)) u → C.R a a = 0 ∨ C.R a a = 2) ∧
    ∑ a : Fin 7, C.R a a = 7 := by
  have hN := sum_nbr_orbits hG C u hfix
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := trace_fourteen hG C hρ u hfix
  have h1 : ∀ a, G.Adj (C.Ψ (a, 0)) u → C.R a a = 1 :=
    fun a ha => R_self_of_nbr hG C hρ u hfix a ha
  have he_nbr : ∀ a, G.Adj (C.Ψ (a, 0)) u →
      ((C.S a a).filter fun x => x.val % 2 = 0).card = 0 := by
    intro a ha
    have hR : (C.S a a).card = 1 := h1 a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hR
    have h7 := (seven_mem_S_iff hG C hρ u hfix a).mpr ha
    rw [hx, Finset.mem_singleton] at h7
    rw [hx, ← h7]
    decide
  have hparts := fun a (ha : ¬ G.Adj (C.Ψ (a, 0)) u) => parts_of_nonNbr hG C hρ u hfix a ha
  have hbound : ∀ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card +
      2 * (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) ≤ 2 := by
    intro a
    by_cases ha : G.Adj (C.Ψ (a, 0)) u
    · rw [he_nbr a ha]
      simp [ha]
    · obtain ⟨he, _, _⟩ := hparts a ha
      simp only [ha, ↓reduceIte]
      rcases he with h | h <;> omega
  have heven : ∀ a : Fin 7, Even ((C.S a a).filter fun x => x.val % 2 = 0).card := by
    intro a
    by_cases ha : G.Adj (C.Ψ (a, 0)) u
    · rw [he_nbr a ha]
      exact Even.zero
    · obtain ⟨he, _, _⟩ := hparts a ha
      rcases he with h | h <;> rw [h] <;> decide
  have hEle := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 7))) => hbound a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hN] at hEle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hEle
  have hEeven : Even (∑ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card) :=
    Finset.even_sum _ fun a _ => heven a
  have hE0 : ∑ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card = 0 := by
    obtain ⟨k, hk⟩ := hEeven
    omega
  have he0 : ∀ a : Fin 7, ((C.S a a).filter fun x => x.val % 2 = 0).card = 0 := fun a =>
    (Finset.sum_eq_zero_iff.mp hE0) a (Finset.mem_univ a)
  have h2 : ∀ a, ¬ G.Adj (C.Ψ (a, 0)) u → C.R a a = 0 ∨ C.R a a = 2 := by
    intro a ha
    obtain ⟨_, ho, hsum⟩ := hparts a ha
    rw [he0 a, zero_add] at hsum
    rw [← hsum]
    exact ho
  refine ⟨h1, h2, ?_⟩
  have hDb : ∀ a : Fin 7, C.R a a + (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) ≤ 2 := by
    intro a
    by_cases ha : G.Adj (C.Ψ (a, 0)) u
    · rw [h1 a ha]
      simp [ha]
    · simp only [ha, ↓reduceIte]
      rcases h2 a ha with h | h <;> omega
  have hDe : ∀ a : Fin 7, Even (C.R a a + (if G.Adj (C.Ψ (a, 0)) u then 1 else 0)) := by
    intro a
    by_cases ha : G.Adj (C.Ψ (a, 0)) u
    · rw [h1 a ha]
      simp [ha]
    · simp only [ha, ↓reduceIte, add_zero]
      rcases h2 a ha with h | h <;> rw [h] <;> decide
  have hDle := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 7))) => hDb a
  rw [Finset.sum_add_distrib, hN] at hDle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hDle
  have hDeven : Even (∑ a : Fin 7, (C.R a a + (if G.Adj (C.Ψ (a, 0)) u then 1 else 0))) :=
    Finset.even_sum _ fun a _ => hDe a
  rw [Finset.sum_add_distrib, hN] at hDeven
  obtain ⟨k, hk⟩ := hDeven
  omega

theorem orderOf_ne_fourteen (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 14 := by
  intro h14
  obtain ⟨u, C, hC, hu, hfix⟩ := exists_chart_fourteen hG ρ h14
  subst hC
  obtain ⟨hd1, hd2, hD⟩ := diag_fourteen hG C h14 u hfix
  refine no_fourteen_matrix (fun a b => C.R a b) (fun a => G.Adj (C.Ψ (a, 0)) u) C.R_comm
    (sum_nbr_orbits hG C u hfix) ?_ ?_ hd1 hd2 hD
  · intro a
    have h := C.sum_R hG a
    rw [fixNb_eq C u hfix] at h
    exact h
  · intro a
    have h := C.quadratic hG a a
    rw [fixCommon_eq C u hfix] at h
    simp only [and_self, ↓reduceIte] at h
    omega

theorem not_fourteen_dvd_card_aut (hG : IsConway99 G) :
    ¬ 14 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨τ, hτ⟩ := exists_prime_orderOf_dvd_card' 2 (dvd_trans (by norm_num) h)
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 7 (dvd_trans (by norm_num) h)
  have hcomm : Commute σ τ := commute_of_order_seven_two hG σ τ hσ hτ
  have hord : orderOf (σ * τ) = 14 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hσ, hτ]; decide), hσ, hτ]
  exact orderOf_ne_fourteen hG _ hord

theorem card_aut_dvd_54_or_21 (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 54 ∨ Nat.card (SimpleGraph.Aut G) ∣ 21 := by
  rcases card_aut_dvd_54_or_42 hG with h | h
  · exact Or.inl h
  · by_cases h7 : 7 ∣ Nat.card (SimpleGraph.Aut G)
    · right
      have h2 : ¬ 2 ∣ Nat.card (SimpleGraph.Aut G) := fun h2 =>
        not_fourteen_dvd_card_aut hG
          (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 7) h2 h7)
      have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) 2 :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)
      have h' : Nat.card (SimpleGraph.Aut G) ∣ 21 * 2 := by
        norm_num
        exact h
      exact hcop.dvd_of_dvd_mul_right h'
    · left
      have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) 7 :=
        Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7)
      have h' : Nat.card (SimpleGraph.Aut G) ∣ 6 * 7 := by
        norm_num
        exact h
      exact (hcop.dvd_of_dvd_mul_right h').trans (by norm_num)

end OrderFourteen

end Conway99
