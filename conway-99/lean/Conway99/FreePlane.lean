module

public import Conway99.PlaneGram
public import Conway99.NineSearch.Cyclic
public import Conway99.PlaneSearch.Zeros3
public import Conway99.PlaneSearch.Zeros2
public import Conway99.PlaneFixed
public import Conway99.ElementOrders

@[expose] public section
set_option autoImplicit false

namespace Conway99

open GramSearch

theorem plane_search (z : ℕ) (h1 : 1 ≤ z) (h4 : z ≤ 4) :
    dfs (PlaneGram.specP z (3 + z)) 11 0 init = false := by
  interval_cases z
  · exact PlaneGram.Zeros1.search
  · exact PlaneGram.Zeros2.search
  · exact PlaneGram.Zeros3.search
  · exact PlaneGram.Zeros4.search

section FreePlane

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exists_fixed_plane (hG : IsConway99 G) (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1)
    (hβ : β ^ 3 = 1) (hcomm : Commute α β) :
    ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ ∃ v, planeAct α β c v = v :=
  PlaneGram.exists_fixed_of_search NineGram.Cyclic.search plane_search hG α β hα hβ hcomm

theorem exists_fixed_of_commute (hG : IsConway99 G) (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1)
    (hβ : β ^ 3 = 1) (hcomm : Commute α β) :
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ (i ≠ 0 ∨ j ≠ 0) ∧ ∃ v, (α ^ i * β ^ j) v = v := by
  obtain ⟨c, hc, v, hv⟩ := exists_fixed_plane hG α β hα hβ hcomm
  refine ⟨c.1.val, c.2.val, ZMod.val_lt c.1, ZMod.val_lt c.2, ?_, v, hv⟩
  by_contra hcon
  push Not at hcon
  exact hc (Prod.ext ((ZMod.val_eq_zero c.1).mp hcon.1) ((ZMod.val_eq_zero c.2).mp hcon.2))

theorem exists_fixed_of_card_nine (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G))
    (hH : Nat.card H = 9) : ∃ h ∈ H, h ≠ 1 ∧ ∃ v, h v = v := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hH' : Nat.card H = 3 ^ 2 := by rw [hH]; norm_num
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; norm_num)
  have hcommH : ∀ x y : H, x * y = y * x :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hH').is_comm.comm
  have hpow : ∀ x : H, (x : SimpleGraph.Aut G) ^ 3 = 1 := by
    intro x
    have h1 := orderOf_mem hG (x : SimpleGraph.Aut G)
    have h2 : orderOf (x : SimpleGraph.Aut G) ∣ 9 := by
      rw [← hH, Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard x
    have h3 : orderOf (x : SimpleGraph.Aut G) ∣ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h | h <;> rw [h] at h2 ⊢ <;> omega
    exact orderOf_dvd_iff_pow_eq_one.mp h3
  have : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card H = 9 := by rw [← Nat.card_eq_fintype_card, hH]
  obtain ⟨a, ha⟩ : ∃ a : H, a ≠ 1 := by
    by_contra hcon
    push Not at hcon
    have hle : Fintype.card H ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => by rw [hcon x, hcon y]
    omega
  obtain ⟨b, hb⟩ : ∃ b : H, b ∉ ({1, a, a⁻¹} : Finset H) := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset H) ⊆ {1, a, a⁻¹} := fun x _ => hcon x
    have h1 := Finset.card_le_card hsub
    have h3 : ({1, a, a⁻¹} : Finset H).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, hcard] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨hb1, hba, hba'⟩ := hb
  have hA1 : (a : SimpleGraph.Aut G) ≠ 1 := fun h => ha (Subtype.ext h)
  have hB1 : (b : SimpleGraph.Aut G) ≠ 1 := fun h => hb1 (Subtype.ext h)
  have hBA : (b : SimpleGraph.Aut G) ≠ (a : SimpleGraph.Aut G) := fun h => hba (Subtype.ext h)
  have hBA' : (b : SimpleGraph.Aut G) ≠ (a : SimpleGraph.Aut G)⁻¹ := fun h => hba' (Subtype.ext h)
  have hA2 : (a : SimpleGraph.Aut G) ^ 2 = (a : SimpleGraph.Aut G)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hpow a
  have hB2 : (b : SimpleGraph.Aut G) ^ 2 = (b : SimpleGraph.Aut G)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hpow b
  obtain ⟨i, j, hi, hj, hij, v, hv⟩ := exists_fixed_of_commute hG (a : SimpleGraph.Aut G)
    (b : SimpleGraph.Aut G) (hpow a) (hpow b)
    (congrArg (fun q : H => (q : SimpleGraph.Aut G)) (hcommH a b))
  refine ⟨(a : SimpleGraph.Aut G) ^ i * (b : SimpleGraph.Aut G) ^ j,
    H.mul_mem (H.pow_mem a.2 i) (H.pow_mem b.2 j), ?_, v, hv⟩
  intro h1
  interval_cases i <;> interval_cases j
  · omega
  · rw [pow_zero, pow_one, one_mul] at h1
    exact hB1 h1
  · rw [pow_zero, one_mul, hB2] at h1
    exact hB1 (inv_eq_one.mp h1)
  · rw [pow_zero, pow_one, mul_one] at h1
    exact hA1 h1
  · rw [pow_one, pow_one] at h1
    exact hBA' (eq_inv_of_mul_eq_one_right h1)
  · rw [pow_one, hB2] at h1
    exact hBA (mul_inv_eq_one.mp h1).symm
  · rw [pow_zero, mul_one, hA2] at h1
    exact hA1 (inv_eq_one.mp h1)
  · rw [pow_one, hA2] at h1
    exact hBA (inv_mul_eq_one.mp h1).symm
  · rw [hA2, hB2] at h1
    have h2 := eq_inv_of_mul_eq_one_right h1
    rw [inv_inv] at h2
    exact hBA' (inv_eq_iff_eq_inv.mp h2)

theorem even_card_of_inv_closed {H : Type*} [Group H] [DecidableEq H] (T : Finset H)
    (hinv : ∀ t ∈ T, t⁻¹ ∈ T) (hne : ∀ t ∈ T, t⁻¹ ≠ t) : Even T.card := by
  have hsum : ∑ _t ∈ T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => t⁻¹) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _
      exact hne t ht
    · intro t ht
      exact hinv t ht
    · intro t _
      exact inv_inv t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem card_free_of_card_nine (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G))
    (hH : Nat.card H = 9) :
    Nat.card {h : H // fixedFinset (h : SimpleGraph.Aut G) = ∅} = 2 := by
  classical
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card H = 9 := by rw [← Nat.card_eq_fintype_card, hH]
  have hpow : ∀ x : H, (x : SimpleGraph.Aut G) ^ 3 = 1 := by
    intro x
    have h1 := orderOf_mem hG (x : SimpleGraph.Aut G)
    have h2 : orderOf (x : SimpleGraph.Aut G) ∣ 9 := by
      rw [← hH, Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard x
    have h3 : orderOf (x : SimpleGraph.Aut G) ∣ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h | h | h <;> rw [h] at h2 ⊢ <;> omega
    exact orderOf_dvd_iff_pow_eq_one.mp h3
  let F : Finset H := Finset.univ.filter fun h : H => fixedFinset (h : SimpleGraph.Aut G) = ∅
  have hF : ∀ h : H, h ∈ F ↔ fixedFinset (h : SimpleGraph.Aut G) = ∅ := fun h => by
    simp [F]
  have h1F : (1 : H) ∉ F := by
    rw [hF]
    intro h
    have hc := congrArg Finset.card h
    rw [Subgroup.coe_one, fixedFinset_one, Finset.card_univ, hG.card_eq] at hc
    simp at hc
  have hval : ∀ h : H, (fixedFinset (h : SimpleGraph.Aut G)).card +
      (if h ∈ F then 3 else 0) = 3 + (if h = 1 then 96 else 0) := by
    intro h
    by_cases h1 : h = 1
    · subst h1
      rw [ite_eq_right h1F, ite_eq_left rfl, Subgroup.coe_one, fixedFinset_one,
        Finset.card_univ, hG.card_eq]
    · by_cases hf : h ∈ F
      · rw [ite_eq_left hf, ite_eq_right h1, (hF h).mp hf, Finset.card_empty]
      · rw [ite_eq_right hf, ite_eq_right h1]
        have h1' : (h : SimpleGraph.Aut G) ≠ 1 := fun e => h1 (Subtype.ext e)
        have hc := card_fixedFinset_of_pow_three hG (h : SimpleGraph.Aut G) (hpow h) h1'
        have hne : (fixedFinset (h : SimpleGraph.Aut G)).card ≠ 0 := fun e =>
          hf ((hF h).mpr (Finset.card_eq_zero.mp e))
        omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset H)) rfl fun h _ => hval h
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter,
    hcard] at hsum
  have : Fintype (Quotient (MulAction.orbitRel H V)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H V
  have hterm : ∀ h : H, Fintype.card (MulAction.fixedBy V h) =
      (fixedFinset (h : SimpleGraph.Aut G)).card := by
    intro h
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {v : V // (h : SimpleGraph.Aut G) v = v} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Finset.sum_congr rfl fun h _ => hterm h, hcard] at hb
  have heven : Even F.card := by
    refine even_card_of_inv_closed F (fun t ht => ?_) (fun t ht hinv => ?_)
    · rw [hF] at ht ⊢
      rw [Subgroup.coe_inv, fixedFinset_inv _ (hpow t)]
      exact ht
    · have ht1 : t ≠ 1 := fun e => h1F (e ▸ ht)
      apply ht1
      have h2 : t * t = 1 := by
        nth_rewrite 1 [← hinv]
        exact inv_mul_cancel t
      have h3 : (t : SimpleGraph.Aut G) ^ 3 = (t : SimpleGraph.Aut G) ^ 2 * t := pow_succ _ 2
      have h2' : (t : SimpleGraph.Aut G) ^ 2 = 1 := by
        rw [pow_two]
        exact congrArg (fun q : H => (q : SimpleGraph.Aut G)) h2
      rw [hpow t, h2', one_mul] at h3
      exact Subtype.ext h3.symm
  have hle : F.card ≤ 8 := by
    have hsub : F ⊆ Finset.univ.erase 1 := fun t ht =>
      Finset.mem_erase.mpr ⟨fun e => h1F (e ▸ ht), Finset.mem_univ t⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard] at this
    exact this
  have hne8 : F.card ≠ 8 := by
    intro h8
    obtain ⟨h, hh, hh1, v, hv⟩ := exists_fixed_of_card_nine hG H hH
    have hsub : F ⊆ Finset.univ.erase 1 := fun t ht =>
      Finset.mem_erase.mpr ⟨fun e => h1F (e ▸ ht), Finset.mem_univ t⟩
    have heq : F = Finset.univ.erase 1 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard, h8]
    have hmem : (⟨h, hh⟩ : H) ∈ F := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun e => hh1 (congrArg Subtype.val e), Finset.mem_univ _⟩
    have hempty := (hF _).mp hmem
    have hvmem : v ∈ fixedFinset h := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hempty] at hvmem
    exact absurd hvmem (Finset.notMem_empty v)
  obtain ⟨r, hr⟩ := heven
  have hF2 : F.card = 2 := by omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact hF2

end FreePlane

end Conway99
