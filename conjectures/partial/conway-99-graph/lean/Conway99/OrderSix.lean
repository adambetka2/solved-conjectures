module

public import Conway99.NineSubgroups

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section OrderSix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem pow_apply_comm (ρ : SimpleGraph.Aut G) (k : ℕ) (v : V) :
    (ρ ^ k) (ρ v) = ρ ((ρ ^ k) v) := by
  rw [← SimpleGraph.Aut.mul_apply, ← SimpleGraph.Aut.mul_apply, ← pow_succ, ← pow_succ']

omit [DecidableRel G.Adj] in
theorem pow_mul_fixed (ρ : SimpleGraph.Aut G) (k m : ℕ) (v : V) (h : (ρ ^ k) v = v) :
    (ρ ^ (k * m)) v = v := by
  rw [pow_mul]
  exact (mem_filter.mp (fixedFinset_subset_pow (ρ ^ k) m (mem_filter.mpr ⟨mem_univ _, h⟩))).2

theorem order_six_structure (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) (h6 : orderOf ρ = 6) :
    ∃ u x y : V, u ≠ x ∧ u ≠ y ∧ x ≠ y ∧ G.Adj u x ∧ G.Adj u y ∧ G.Adj x y ∧
      ρ u = u ∧ ρ x = y ∧ ρ y = x ∧
      fixedFinset (ρ ^ 3) = {u} ∧ fixedFinset (ρ ^ 2) = {u, x, y} ∧
      ∀ v : V, v ≠ u → v ≠ x → v ≠ y → ∀ k : ℕ, 0 < k → k < 6 → (ρ ^ k) v ≠ v := by
  have h6' : ρ ^ 6 = 1 := by rw [← h6]; exact pow_orderOf_eq_one ρ
  have hτ : orderOf (ρ ^ 3) = 2 := by
    have h := orderOf_pow_of_dvd (x := ρ) (n := 3) (by norm_num) (by rw [h6]; norm_num)
    rw [h, h6]
  have hc : orderOf (ρ ^ 2) = 3 := by
    have h := orderOf_pow_of_dvd (x := ρ) (n := 2) (by norm_num) (by rw [h6]; norm_num)
    rw [h, h6]
  obtain ⟨hfix1, -, -⟩ := involution_fixed_structure hG (ρ ^ 3) hτ
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have hτu : (ρ ^ 3) u = u := by
    have : u ∈ fixedFinset (ρ ^ 3) := by rw [hu]; exact mem_singleton_self u
    exact (mem_filter.mp this).2
  have hτonly : ∀ v : V, (ρ ^ 3) v = v → v = u := by
    intro v hv
    have : v ∈ fixedFinset (ρ ^ 3) := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hu] at this
    exact mem_singleton.mp this
  have hρu : ρ u = u := by
    apply hτonly
    rw [pow_apply_comm, hτu]
  have hc3 : (ρ ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact h6'
  have hc1 : ρ ^ 2 ≠ 1 := by
    intro h
    have h1 := orderOf_eq_one_iff.mpr h
    rw [hc] at h1
    norm_num at h1
  have hcu : (ρ ^ 2) u = u := by
    have := pow_mul_fixed ρ 1 2 u (by rw [pow_one]; exact hρu)
    simpa using this
  have hcu' : u ∈ fixedFinset (ρ ^ 2) := mem_filter.mpr ⟨mem_univ _, hcu⟩
  have hcard3 : (fixedFinset (ρ ^ 2)).card = 3 := by
    have hpos : 0 < (fixedFinset (ρ ^ 2)).card := Finset.card_pos.mpr ⟨u, hcu'⟩
    rcases card_fixedFinset_of_pow_three hG (ρ ^ 2) hc3 hc1 with h0 | h3
    · omega
    · exact h3
  have herase : ((fixedFinset (ρ ^ 2)).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hcu', hcard3]
  obtain ⟨x, y, hxy, hxyset⟩ := Finset.card_eq_two.mp herase
  have hx_mem : x ∈ (fixedFinset (ρ ^ 2)).erase u := by rw [hxyset]; simp
  have hy_mem : y ∈ (fixedFinset (ρ ^ 2)).erase u := by rw [hxyset]; simp
  have hxu : x ≠ u := (Finset.mem_erase.mp hx_mem).1
  have hyu : y ≠ u := (Finset.mem_erase.mp hy_mem).1
  have hcx : (ρ ^ 2) x = x := (mem_filter.mp (Finset.mem_erase.mp hx_mem).2).2
  have hcy : (ρ ^ 2) y = y := (mem_filter.mp (Finset.mem_erase.mp hy_mem).2).2
  have hset : fixedFinset (ρ ^ 2) = {u, x, y} := by
    rw [← Finset.insert_erase hcu', hxyset]
  have hmem3 : ∀ v : V, (ρ ^ 2) v = v → v = u ∨ v = x ∨ v = y := by
    intro v hv
    have : v ∈ fixedFinset (ρ ^ 2) := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hset] at this
    simpa using this
  have hinj := ρ.toEquiv.injective
  have hnofix : ∀ v : V, ρ v = v → v = u := by
    intro v hv
    apply hτonly
    have := pow_mul_fixed ρ 1 3 v (by rw [pow_one]; exact hv)
    simpa using this
  have hρx : ρ x = y := by
    have h2 : (ρ ^ 2) (ρ x) = ρ x := by rw [pow_apply_comm, hcx]
    rcases hmem3 _ h2 with h | h | h
    · exact (hxu (hinj (h.trans hρu.symm))).elim
    · exact (hxu (hnofix x h)).elim
    · exact h
  have hρy : ρ y = x := by
    have h2 : (ρ ^ 2) (ρ y) = ρ y := by rw [pow_apply_comm, hcy]
    rcases hmem3 _ h2 with h | h | h
    · exact (hyu (hinj (h.trans hρu.symm))).elim
    · exact h
    · exact (hyu (hnofix y h)).elim
  have hle : (fixedFinset (ρ ^ 2)).card ≤ 3 := le_of_eq hcard3
  refine ⟨u, x, y, hxu.symm, hyu.symm, hxy,
    adj_of_fixed_of_pow_three hG (ρ ^ 2) hc3 hle hcu hcx hxu.symm,
    adj_of_fixed_of_pow_three hG (ρ ^ 2) hc3 hle hcu hcy hyu.symm,
    adj_of_fixed_of_pow_three hG (ρ ^ 2) hc3 hle hcx hcy hxy,
    hρu, hρx, hρy, hu, hset, ?_⟩
  intro v hvu hvx hvy k hk0 hk6 hfix
  have h8 : ρ ^ 8 = ρ ^ 2 := by
    rw [show 8 = 6 + 2 from rfl, pow_add, h6', one_mul]
  have h15 : ρ ^ 15 = ρ ^ 3 := by
    rw [show 15 = 6 + 6 + 3 from rfl, pow_add, pow_add, h6', one_mul, one_mul]
  have hnot2 : (ρ ^ 2) v ≠ v := by
    intro h
    rcases hmem3 v h with h | h | h
    · exact hvu h
    · exact hvx h
    · exact hvy h
  have hnot3 : (ρ ^ 3) v ≠ v := fun h => hvu (hτonly v h)
  interval_cases k
  · exact hvu (hnofix v (by rw [pow_one] at hfix; exact hfix))
  · exact hnot2 hfix
  · exact hnot3 hfix
  · have := pow_mul_fixed ρ 4 2 v hfix
    rw [show 4 * 2 = 8 from rfl, h8] at this
    exact hnot2 this
  · have := pow_mul_fixed ρ 5 3 v hfix
    rw [show 5 * 3 = 15 from rfl, h15] at this
    exact hnot3 this

end OrderSix

end Conway99
