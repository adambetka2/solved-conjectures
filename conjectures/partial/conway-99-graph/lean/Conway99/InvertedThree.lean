module

public import Conway99.PlaneFixed

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section InvertedThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fixedFinset_eq_empty_of_inverted (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) (hinv : a * c * a⁻¹ = c⁻¹) :
    fixedFinset c = ∅ := by
  by_contra hne
  have hc3 : c ^ 3 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    norm_num at hc
  have ha2 : a ^ 2 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have haa : ∀ v, a (a v) = v := by
    intro v
    have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ v) ha2
    simpa [pow_two] using h2
  have hcard : (fixedFinset c).card = 3 := by
    rcases card_fixedFinset_of_pow_three hG c hc3 hc1 with h0 | h3
    · exact absurd (Finset.card_eq_zero.mp h0) hne
    · exact h3
  have hmap : ∀ v, c v = v → c (a v) = a v := by
    intro v hv
    have h1 : a * c = c⁻¹ * a := by
      have h0 := congrArg (fun τ => τ * a) hinv
      simpa [mul_assoc] using h0
    have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ v) h1
    simp only [SimpleGraph.Aut.mul_apply] at h2
    rw [hv] at h2
    have h4 : c (c⁻¹ (a v)) = a v := by
      rw [← SimpleGraph.Aut.mul_apply, mul_inv_cancel]
      rfl
    rwa [← h2] at h4
  obtain ⟨hfix1, -, -⟩ := involution_fixed_structure hG a ha
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have hau : a u = u := by
    have h0 : u ∈ fixedFinset a := by rw [hu]; exact mem_singleton_self u
    exact (mem_filter.mp h0).2
  have honly : ∀ v, a v = v → v = u := by
    intro v hv
    have h0 : v ∈ fixedFinset a := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hu] at h0
    exact mem_singleton.mp h0
  have hcu : c u = u := by
    obtain ⟨p, q, r, hpq, hpr, hqr, hset⟩ := Finset.card_eq_three.mp hcard
    have hp : c p = p := by
      have h0 : p ∈ fixedFinset c := by rw [hset]; simp
      exact (mem_filter.mp h0).2
    have hq : c q = q := by
      have h0 : q ∈ fixedFinset c := by rw [hset]; simp
      exact (mem_filter.mp h0).2
    have hr : c r = r := by
      have h0 : r ∈ fixedFinset c := by rw [hset]; simp
      exact (mem_filter.mp h0).2
    have hmem : ∀ v, c v = v → v = p ∨ v = q ∨ v = r := by
      intro v hv
      have h0 : v ∈ fixedFinset c := mem_filter.mpr ⟨mem_univ _, hv⟩
      rw [hset] at h0
      simpa using h0
    have hinj := a.toEquiv.injective
    rcases hmem (a p) (hmap p hp) with h | h | h
    · rw [← honly p h]
      exact hp
    · have hq' : a q = p := by rw [← h, haa]
      rcases hmem (a r) (hmap r hr) with h' | h' | h'
      · exact absurd (hinj (h'.trans hq'.symm)) (Ne.symm hqr)
      · exact absurd (hinj (h'.trans h.symm)) (Ne.symm hpr)
      · rw [← honly r h']
        exact hr
    · have hr' : a r = p := by rw [← h, haa]
      rcases hmem (a q) (hmap q hq) with h' | h' | h'
      · exact absurd (hinj (h'.trans hr'.symm)) hqr
      · rw [← honly q h']
        exact hq
      · exact absurd (hinj (h'.trans h.symm)) (Ne.symm hpq)
  have hb : orderOf (c * a * c⁻¹) = 2 := by
    have h0 := MulEquiv.orderOf_eq (MulAut.conj c) a
    rwa [MulAut.conj_apply, ha] at h0
  have hcinv : c⁻¹ u = u := by
    have h4 : c⁻¹ (c u) = u := by
      rw [← SimpleGraph.Aut.mul_apply, inv_mul_cancel]
      rfl
    rwa [hcu] at h4
  have hbu : (c * a * c⁻¹) u = u := by
    rw [SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.mul_apply, hcinv, hau, hcu]
  have heq := eq_of_involutions_fixing hG a (c * a * c⁻¹) ha hb u hau hbu
  have hcomm : a * c = c * a := by
    have h0 := congrArg (fun τ => τ * c) heq
    simpa [mul_assoc] using h0
  have hcc : c = c⁻¹ := by
    rw [← hinv, hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hc2 : c ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [hcc]
    exact mul_inv_cancel c
  have hdvd := orderOf_dvd_of_pow_eq_one hc2
  rw [hc] at hdvd
  norm_num at hdvd

end InvertedThree

end Conway99
