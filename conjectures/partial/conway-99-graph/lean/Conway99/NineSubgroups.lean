module

public import Conway99.PlaneLines
public import Conway99.LineGram
public import Conway99.GroupEighteen
public import Conway99.LineSearch.Triple2Second
public import Conway99.LineSearch.Triple2All

@[expose] public section
set_option autoImplicit false

namespace Conway99

open GramSearch

theorem line_search (τ P : ℕ) (h : LineGram.okPair τ P) :
    dfs (LineGram.specL τ P) 10 0 init = false := by
  unfold LineGram.okPair at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl | rfl | rfl⟩
  · exact LineGram.Triple0None.search
  · exact LineGram.Triple1None.search
  · exact LineGram.Triple1First.search
  · exact LineGram.Triple1Second.search
  · exact LineGram.Triple1Third.search
  · exact LineGram.Triple1All.search
  · exact LineGram.Triple2None.search
  · exact LineGram.Triple2First.search
  · exact LineGram.Triple2Second.search
  · exact LineGram.Triple2Third.search
  · exact LineGram.Triple2All.search

section NineSubgroups

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem LineSetup.orbitData (hG : IsConway99 G) {C : FreeChart G 10 (ZMod 3 × ZMod 3)}
    (h : LineSetup C) :
    LineGram.OrbitData (fun a b => C.R a b) (fun a i => LineSetup.B C a i) where
  symm := C.R_comm
  even := C.even_R_self
  mod := h.trace_mod hG
  le := h.B_le_one hG
  row := h.row hG
  quad := h.quad hG
  cross := h.cross hG
  col := h.colB hG
  pair := h.pairB hG

theorem lineDir_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem lineDir_zero : lineDir 0 = (1, 0) := by decide

theorem lineDir_one : lineDir 1 = (1, 1) := by decide

theorem lineDir_two : lineDir 2 = (1, 2) := by decide

theorem commute_line_false (hG : IsConway99 G) (c d : SimpleGraph.Aut G) (hc : c ^ 3 = 1)
    (hd : d ^ 3 = 1) (hcomm : Commute c d) (hfree : fixedFinset d = ∅)
    (h0 : (fixedFinset c).card = 3) (h1 : (fixedFinset (c * d)).card = 3)
    (h2 : (fixedFinset (c * d ^ 2)).card = 3) : False := by
  obtain ⟨n, C, hC, hrest⟩ := exists_freeChart_plane c d hc hd hcomm
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have e01 : planeAct c d (0, 1) = d := by simp [planeAct, v1, v0]
  have e10 : planeAct c d (1, 0) = c := by simp [planeAct, v1, v0]
  have e11 : planeAct c d (1, 1) = c * d := by simp [planeAct, v1]
  have e12 : planeAct c d (1, 2) = c * d ^ 2 := by simp [planeAct, v1, v2]
  have hS : LineSetup C := by
    refine ⟨fun v => ?_, ?_, fun i => ?_⟩
    · rw [hC]
      exact hrest v
    · rw [hC, e01]
      exact hfree
    · rw [hC]
      rcases lineDir_cases i with rfl | rfl | rfl
      · rw [lineDir_zero, e10]
        exact h0
      · rw [lineDir_one, e11]
        exact h1
      · rw [lineDir_two, e12]
        exact h2
  have hn := hS.card_orbits hG
  subst hn
  exact LineGram.line_false line_search (hS.orbitData hG)

theorem subgroup_nine_false (hG : IsConway99 G) (H : Subgroup (SimpleGraph.Aut G))
    (hH : Nat.card H = 9) : False := by
  classical
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hH' : Nat.card H = 3 ^ 2 := by rw [hH]; norm_num
  have : Fintype H := Fintype.ofFinite H
  have hcard : Fintype.card H = 9 := by rw [← Nat.card_eq_fintype_card, hH]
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
  have hpowH : ∀ x : H, x ^ 3 = 1 := fun x => Subtype.ext (by
    rw [Subgroup.coe_pow]
    exact hpow x)
  obtain ⟨x, y, hxy, huniv⟩ := Nat.card_eq_two_iff.mp (card_free_of_card_nine hG H hH)
  obtain ⟨d, hdfree⟩ := x
  have hd1 : d ≠ 1 := fun e =>
    ne_one_of_fixedFinset_eq_empty hG _ hdfree (by rw [e]; rfl)
  have hall : ∀ z : H, fixedFinset (z : SimpleGraph.Aut G) = ∅ → z = d ∨ z = y.1 := by
    intro z hz
    have hm : (⟨z, hz⟩ : {h : H // fixedFinset (h : SimpleGraph.Aut G) = ∅}) ∈
        ({⟨d, hdfree⟩, y} : Set _) := by
      rw [huniv]
      trivial
    rcases hm with h | h
    · left
      exact congrArg Subtype.val h
    · right
      exact congrArg Subtype.val h
  have hd2 : d ^ 2 = d⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hpowH d
  have hdd : d⁻¹ ≠ d := by
    intro e
    apply hd1
    have h3 := hpowH d
    rw [pow_succ, hd2, e] at h3
    have h4 : d * d = d⁻¹ := by rw [← pow_two, hd2]
    rw [h4, e] at h3
    exact h3
  have hdinv : fixedFinset ((d⁻¹ : H) : SimpleGraph.Aut G) = ∅ := by
    rw [Subgroup.coe_inv, fixedFinset_inv_eq]
    exact hdfree
  have hy : y.1 = d⁻¹ := by
    rcases hall d⁻¹ hdinv with h | h
    · exact absurd h hdd
    · exact h.symm
  obtain ⟨c, hc⟩ : ∃ c : H, c ∉ ({1, d, d⁻¹} : Finset H) := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset H) ⊆ {1, d, d⁻¹} := fun z _ => hcon z
    have h1 := Finset.card_le_card hsub
    have h3 : ({1, d, d⁻¹} : Finset H).card ≤ 3 := Finset.card_le_three
    rw [Finset.card_univ, hcard] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨hc1, hcd, hcd'⟩ := hc
  have hcard3 : ∀ z : H, z ≠ 1 → z ≠ d → z ≠ d⁻¹ →
      (fixedFinset (z : SimpleGraph.Aut G)).card = 3 := by
    intro z hz1 hzd hzd'
    have h3 := card_fixedFinset_of_pow_three hG (z : SimpleGraph.Aut G) (hpow z)
      (fun e => hz1 (Subtype.ext e))
    rcases h3 with h3 | h3
    · rcases hall z (Finset.card_eq_zero.mp h3) with h | h
      · exact absurd h hzd
      · exact absurd (h.trans hy) hzd'
    · exact h3
  refine commute_line_false hG (c : SimpleGraph.Aut G) (d : SimpleGraph.Aut G) (hpow c)
    (hpow d) (congrArg (fun q : H => (q : SimpleGraph.Aut G)) (hcommH c d)) hdfree
    (hcard3 c hc1 hcd hcd') ?_ ?_
  · refine hcard3 (c * d) ?_ ?_ ?_
    · intro e
      exact hcd' (eq_inv_of_mul_eq_one_left e)
    · intro e
      exact hc1 (mul_eq_right.mp e)
    · intro e
      apply hcd
      have h4 : c = d⁻¹ * d⁻¹ := eq_mul_inv_of_mul_eq e
      rw [h4, ← hd2]
      have h5 : d ^ 3 * d = d := by rw [hpowH d, one_mul]
      calc d ^ 2 * d ^ 2 = d ^ 3 * d := by rw [← pow_add, ← pow_succ]
        _ = d := h5
  · have hcoe : (c : SimpleGraph.Aut G) * (d : SimpleGraph.Aut G) ^ 2 =
        ((c * d ^ 2 : H) : SimpleGraph.Aut G) := rfl
    rw [hcoe]
    refine hcard3 (c * d ^ 2) ?_ ?_ ?_
    · intro e
      apply hcd
      have h4 : c = (d ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left e
      rw [h4, hd2, inv_inv]
    · intro e
      apply hcd'
      have h4 : c * d * d = d := by rw [mul_assoc, ← pow_two]; exact e
      have h5 : c * d = 1 := mul_eq_right.mp h4
      exact eq_inv_of_mul_eq_one_left h5
    · intro e
      apply hc1
      rw [hd2] at e
      exact mul_eq_right.mp e

theorem not_nine_dvd_card_aut (hG : IsConway99 G) : ¬ 9 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := 2) (by simpa using h)
  exact subgroup_nine_false hG P (by rw [hP]; norm_num)

theorem divisor_18_dvd_six : ∀ n ∈ Nat.divisors 18, ¬ 9 ∣ n → n ∣ 6 := by decide

theorem card_aut_dvd_six (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 6 :=
  divisor_18_dvd_six _ (Nat.mem_divisors.mpr ⟨card_aut_dvd_18 hG, by norm_num⟩)
    (not_nine_dvd_card_aut hG)

end NineSubgroups

end Conway99
