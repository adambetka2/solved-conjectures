module

public import Conway99.OrbitMatrix
public import Conway99.ShiftForm
public import Conway99.ShiftCounts
public import Conway99.GroupBound
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section FourSets

def fourSet (s t : ZMod 11) : Finset (ZMod 11) := {s, -s, t, -t}

set_option maxRecDepth 1000000 in
theorem no_fourSet (s t : ZMod 11) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (∀ j ∈ fourSet s t, ((fourSet s t).filter fun u => u - j ∈ fourSet s t).card ≤ 1) →
    (∀ j : ZMod 11, j ∉ fourSet s t → j ≠ 0 →
      ((fourSet s t).filter fun u => u - j ∈ fourSet s t).card ≤ 2) → False := by
  revert s t
  decide +kernel

set_option maxRecDepth 1000000 in
theorem card_fourSet (s t : ZMod 11) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (fourSet s t).card = 4 := by
  revert s t
  decide +kernel

theorem neg_ne_self_of_ne_zero : ∀ t : ZMod 11, t ≠ 0 → -t ≠ t := by decide

theorem no_symmetric_four_set (S : Finset (ZMod 11)) (h0 : (0 : ZMod 11) ∉ S)
    (hneg : ∀ t ∈ S, -t ∈ S) (hcard : S.card = 4)
    (h1 : ∀ j ∈ S, (S.filter fun u => u - j ∈ S).card ≤ 1)
    (h2 : ∀ j : ZMod 11, j ∉ S → j ≠ 0 → (S.filter fun u => u - j ∈ S).card ≤ 2) : False := by
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  have hs' := hneg s hs
  have hS2 : ((S.erase s).erase (-s)).card = 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hs, hcard]
    exact Finset.mem_erase.mpr ⟨neg_ne_self_of_ne_zero s hs0, hs'⟩
  obtain ⟨t, ht⟩ : ((S.erase s).erase (-s)).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, Finset.mem_erase] at ht
  obtain ⟨hts', hts, htS⟩ := ht
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
  have ht' := hneg t htS
  have hsub : fourSet s t ⊆ S := by
    intro x hx
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hEq : fourSet s t = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_fourSet s t hs0 ht0 hts hts'])
  subst hEq
  exact no_fourSet s t hs0 ht0 hts hts' h1 h2

end FourSets

section ShiftGraph

variable {H : SimpleGraph (Fin 9 × ZMod 11)} [DecidableRel H.Adj]

theorem shiftCount_self_ne_four (hH : IsConway99 H) (hinv : ShiftInvariant H) (a : Fin 9) :
    shiftCount H a a ≠ 4 := by
  intro h4
  refine no_symmetric_four_set (shiftSet H a a) (zero_notMem_shiftSet a)
    (fun t ht => (mem_shiftSet_neg hinv a a t).mp ht) h4 ?_ ?_
  · intro j hj
    have hle := card_filter_sub_le hinv a j
    have hadj : H.Adj (a, 0) (a, j) := (mem_shiftSet a a j).mp hj
    rw [hH.card_commonNeighborFinset_adj hadj] at hle
    exact hle
  · intro j hj hj0
    have hle := card_filter_sub_le hinv a j
    have hnadj : ¬ H.Adj (a, 0) (a, j) := fun h => hj ((mem_shiftSet a a j).mpr h)
    have hne : ((a, (0 : ZMod 11)) : Fin 9 × ZMod 11) ≠ (a, j) := by
      intro h
      exact hj0 (Prod.mk.inj h).2.symm
    rw [hH.card_commonNeighborFinset_not_adj hne hnadj] at hle
    exact hle

theorem shiftCount_self_mem (hH : IsConway99 H) (hinv : ShiftInvariant H) (a : Fin 9) :
    shiftCount H a a = 0 ∨ shiftCount H a a = 2 := by
  have h1 := shiftCount_self_le hH hinv a
  have h2 := even_shiftCount_self hinv a
  have h3 := shiftCount_self_ne_four hH hinv a
  obtain ⟨k, hk⟩ := h2
  omega

def shiftAut (hinv : ShiftInvariant H) : SimpleGraph.Aut H where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin 9)) (Equiv.addRight (1 : ZMod 11))
  map_rel_iff' := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    exact hinv 1 a b i j

omit [DecidableRel H.Adj] in
theorem shiftAut_apply (hinv : ShiftInvariant H) (a : Fin 9) (i : ZMod 11) :
    shiftAut hinv (a, i) = (a, i + 1) := rfl

omit [DecidableRel H.Adj] in
theorem shiftAut_pow_apply (hinv : ShiftInvariant H) (n : ℕ) (a : Fin 9) (i : ZMod 11) :
    (shiftAut hinv ^ n) (a, i) = (a, i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', SimpleGraph.Aut.mul_apply, ih, shiftAut_apply]
    push_cast
    rw [add_assoc]

omit [DecidableRel H.Adj] in
theorem shiftAut_pow_eleven (hinv : ShiftInvariant H) : shiftAut hinv ^ 11 = 1 := by
  apply SimpleGraph.Iso.ext
  rintro ⟨a, i⟩
  rw [shiftAut_pow_apply, SimpleGraph.Aut.one_apply]
  have h : ((11 : ℕ) : ZMod 11) = 0 := ZMod.natCast_self 11
  rw [h, add_zero]

theorem card_fixed_shiftAut_pow (hH : IsConway99 H) (hinv : ShiftInvariant H) (j : ℕ)
    (hj : j < 11) : (fixedFinset (shiftAut hinv ^ j)).card = if j = 0 then 99 else 0 := by
  by_cases h0 : j = 0
  · subst h0
    have : fixedFinset (shiftAut hinv ^ 0) = univ := by
      ext v
      simp [fixedFinset]
    rw [this, Finset.card_univ, hH.card_eq]
    rfl
  · simp only [h0, ↓reduceIte]
    rw [Finset.card_eq_zero]
    ext ⟨a, i⟩
    simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rw [shiftAut_pow_apply]
    intro h
    have h1 : i + (j : ZMod 11) = i := (Prod.mk.inj h).2
    have h2 : (j : ZMod 11) = 0 := by
      have := congrArg (fun x => x - i) h1
      simpa using this
    have h3 := (ZMod.natCast_eq_zero_iff j 11).mp h2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h3
    omega

theorem card_moved_shiftAut_pow (hinv : ShiftInvariant H) (j : ℕ) :
    (movedToNeighborFinset (shiftAut hinv ^ j)).card =
      11 * ∑ a : Fin 9, (if (j : ZMod 11) ∈ shiftSet H a a then 1 else 0) := by
  unfold movedToNeighborFinset
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∀ i : ZMod 11,
      (if H.Adj (a, i) ((shiftAut hinv ^ j) (a, i)) then 1 else 0) =
        if (j : ZMod 11) ∈ shiftSet H a a then 1 else 0 := by
    intro i
    rw [shiftAut_pow_apply]
    have h := adj_iff_sub_mem hinv a a i (i + j)
    rw [add_sub_cancel_left] at h
    by_cases hm : (j : ZMod 11) ∈ shiftSet H a a
    · simp [hm, h.mpr hm]
    · have hn : ¬ H.Adj (a, i) (a, i + (j : ZMod 11)) := fun hadj => hm (h.mp hadj)
      simp [hm, hn]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]

theorem sum_range_mem (S : Finset (ZMod 11)) :
    ∑ j ∈ Finset.range 11, (if (j : ZMod 11) ∈ S then 1 else 0) = S.card := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij (fun j _ => (j : ZMod 11)) ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j₁ h₁ j₂ h₂ h
    have hl₁ := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hl₂ := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ 11).mp h
    omega
  · intro t ht
    refine ⟨t.val, ?_, ZMod.natCast_zmod_val t⟩
    rw [Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt t, ht⟩

theorem sum_shiftCount_self (hH : IsConway99 H) (hinv : ShiftInvariant H) :
    ∑ a : Fin 9, shiftCount H a a = 10 := by
  obtain ⟨m, hm⟩ := cyclic_trace_identity hH (shiftAut hinv) (n := 11) (by norm_num)
    (shiftAut_pow_eleven hinv)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have hfix : ∑ j ∈ Finset.range 11, (fixedFinset (shiftAut hinv ^ j)).card = 99 := by
    rw [Finset.sum_congr rfl fun j hj =>
      card_fixed_shiftAut_pow hH hinv j (Finset.mem_range.mp hj)]
    simp
  have hmov : ∑ j ∈ Finset.range 11, (movedToNeighborFinset (shiftAut hinv ^ j)).card =
      11 * ∑ a : Fin 9, shiftCount H a a := by
    calc ∑ j ∈ Finset.range 11, (movedToNeighborFinset (shiftAut hinv ^ j)).card
        = ∑ j ∈ Finset.range 11,
            11 * ∑ a : Fin 9, (if (j : ZMod 11) ∈ shiftSet H a a then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => card_moved_shiftAut_pow hinv j
      _ = 11 * ∑ j ∈ Finset.range 11,
            ∑ a : Fin 9, (if (j : ZMod 11) ∈ shiftSet H a a then 1 else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ = 11 * ∑ a : Fin 9,
            ∑ j ∈ Finset.range 11, (if (j : ZMod 11) ∈ shiftSet H a a then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = 11 * ∑ a : Fin 9, shiftCount H a a := by
          rw [Finset.sum_congr rfl fun a _ => sum_range_mem (shiftSet H a a)]
          rfl
  rw [hfix, hmov] at hm
  have hd2 : ∀ a : Fin 9, shiftCount H a a ≤ 2 := by
    intro a
    rcases shiftCount_self_mem hH hinv a with h | h <;> rw [h]
    norm_num
  have hle : ∑ a : Fin 9, shiftCount H a a ≤ 18 :=
    calc ∑ a : Fin 9, shiftCount H a a ≤ ∑ _a : Fin 9, 2 :=
          Finset.sum_le_sum fun a _ => hd2 a
      _ = 18 := by simp
  have heven : Even (∑ a : Fin 9, shiftCount H a a) :=
    Finset.even_sum _ fun a _ => even_shiftCount_self hinv a
  obtain ⟨k, hk⟩ := heven
  generalize (∑ a : Fin 9, shiftCount H a a) = D at hm hle hk ⊢
  omega

theorem card_filter_shiftCount_two (hH : IsConway99 H) (hinv : ShiftInvariant H) :
    (univ.filter fun a : Fin 9 => shiftCount H a a = 2).card = 5 := by
  have h := sum_shiftCount_self hH hinv
  have hterm : ∀ a : Fin 9, shiftCount H a a = if shiftCount H a a = 2 then 2 else 0 := by
    intro a
    rcases shiftCount_self_mem hH hinv a with h0 | h2
    · rw [h0]
      rfl
    · rw [h2]
      rfl
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, smul_eq_mul] at h
  omega

theorem no_shiftInvariant_conway99 (hH : IsConway99 H) (hinv : ShiftInvariant H) : False := by
  classical
  have hq : Fintype.card {a : Fin 9 // shiftCount H a a = 2} = 5 := by
    rw [Fintype.card_subtype]
    exact card_filter_shiftCount_two hH hinv
  have hp : Fintype.card {i : Fin 9 // i = 0 ∨ 5 ≤ (i : ℕ)} = 5 := by
    rw [Fintype.card_subtype]
    decide
  let e₀ : {i : Fin 9 // i = 0 ∨ 5 ≤ (i : ℕ)} ≃ {a : Fin 9 // shiftCount H a a = 2} :=
    Fintype.equivOfCardEq (hp.trans hq.symm)
  let π : Equiv.Perm (Fin 9) := e₀.extendSubtype
  have hπ : ∀ i : Fin 9, shiftCount H (π i) (π i) = if i = 0 ∨ 5 ≤ (i : ℕ) then 2 else 0 := by
    intro i
    by_cases hi : i = 0 ∨ 5 ≤ (i : ℕ)
    · simp only [hi, ↓reduceIte]
      exact e₀.extendSubtype_mem i hi
    · simp only [hi, ↓reduceIte]
      have hne := e₀.extendSubtype_not_mem i hi
      rcases shiftCount_self_mem hH hinv (π i) with h | h
      · exact h
      · exact (hne h).elim
  refine not_isOrbitMatrix (fun i j => shiftCount H (π i) (π j)) ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    exact shiftCount_comm hinv (π i) (π j)
  · intro i
    exact hπ i
  · intro i
    change ∑ j, shiftCount H (π i) (π j) = 14
    rw [← sum_shiftCount hH (π i)]
    exact Equiv.sum_comp π (fun j => shiftCount H (π i) j)
  · intro i j
    change ∑ k, shiftCount H (π i) (π k) * shiftCount H (π j) (π k) +
      shiftCount H (π i) (π j) = _
    have h := shiftCount_quadratic hH hinv (π i) (π j)
    rw [← Equiv.sum_comp π (fun k => shiftCount H (π i) k * shiftCount H (π j) k)] at h
    rw [h]
    simp only [π.injective.eq_iff]

end ShiftGraph

section OrderEleven

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem orderOf_ne_eleven {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ : SimpleGraph.Aut G) : orderOf σ ≠ 11 := by
  intro h11
  have hpow : σ ^ 11 = 1 := by
    rw [← h11]
    exact pow_orderOf_eq_one σ
  have hfree : ∀ j : ℕ, 0 < j → j < 11 → ∀ v, (σ ^ j) v ≠ v := by
    intro j hj0 hj11 v hv
    have hcop : Nat.Coprime (orderOf σ) j := by
      rw [h11]
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
        (fun hd => by have := Nat.le_of_dvd hj0 hd; omega)
    have hord : orderOf (σ ^ j) = 11 := by
      rw [hcop.orderOf_pow, h11]
    have h0 := (fixed_card_exact_of_prime_order hG (σ ^ j)).1 hord
    have hm : v ∈ fixedFinset (σ ^ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hm
    simp at hm
  obtain ⟨n, Ψ, hΨ⟩ := exists_shift_equiv (p := 11) σ hpow hfree
  have hn : n = 9 := by
    have hc := Fintype.card_congr Ψ
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, hG.card_eq] at hc
    omega
  subst hn
  have hH : IsConway99 (G.map Ψ.symm) := hG.iso_congr (G.mapIso Ψ.symm)
  refine no_shiftInvariant_conway99 hH ?_
  intro c a b i j
  change G.Adj (Ψ (a, i + c)) (Ψ (b, j + c)) ↔ G.Adj (Ψ (a, i)) (Ψ (b, j))
  rw [← hΨ a i c, ← hΨ b j c]
  exact (σ ^ c.val).map_rel_iff

theorem prime_dvd_card_aut_mem_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Nat.card (SimpleGraph.Aut G)) :
    p ∈ ({2, 3, 7} : Finset ℕ) := by
  have hmem := prime_dvd_card_aut_mem hG hp hdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    subst h
    have : Finite (SimpleGraph.Aut G) :=
      Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
    have : Fact (Nat.Prime 11) := ⟨hp⟩
    obtain ⟨σ, hord⟩ := exists_prime_orderOf_dvd_card' 11 hdvd
    exact orderOf_ne_eleven hG σ hord

theorem card_aut_dvd_378 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 378 := by
  have h := card_aut_dvd hG
  have h11 : ¬ 11 ∣ Nat.card (SimpleGraph.Aut G) := by
    intro hd
    have hmem := prime_dvd_card_aut_mem_three hG (by decide : Nat.Prime 11) hd
    simp at hmem
  have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) 11 :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h11))
  have h' : Nat.card (SimpleGraph.Aut G) ∣ 378 * 11 := by
    norm_num
    exact h
  exact hcop.dvd_of_dvd_mul_right h'

end OrderEleven

end Conway99
