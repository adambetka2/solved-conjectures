module

public import Conway99.PlaneOrbits
public import Conway99.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section PlaneFixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem fixedFinset_sq (h : SimpleGraph.Aut G) (h3 : h ^ 3 = 1) :
    fixedFinset (h ^ 2) = fixedFinset h := by
  refine Finset.Subset.antisymm ?_ (fixedFinset_subset_pow h 2)
  have h4 : (h ^ 2) ^ 2 = h := by
    rw [← pow_mul]
    calc h ^ (2 * 2) = h ^ 3 * h := by rw [← pow_succ]
      _ = h := by rw [h3, one_mul]
  have := fixedFinset_subset_pow (h ^ 2) 2
  rwa [h4] at this

theorem fixedFinset_inv (h : SimpleGraph.Aut G) (h3 : h ^ 3 = 1) :
    fixedFinset h⁻¹ = fixedFinset h := by
  have : h⁻¹ = h ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']
    exact h3
  rw [this, fixedFinset_sq h h3]

@[instance_reducible]
def planeMulAction (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) : MulAction (Multiplicative (ZMod 3 × ZMod 3)) V where
  smul c v := planeAct α β (Multiplicative.toAdd c) v
  one_smul v := by
    change planeAct α β 0 v = v
    rw [planeAct_zero]
    rfl
  mul_smul c d v := by
    change planeAct α β (Multiplicative.toAdd c + Multiplicative.toAdd d) v =
      planeAct α β (Multiplicative.toAdd c) (planeAct α β (Multiplicative.toAdd d) v)
    rw [planeAct_add α β hα hβ hcomm]
    rfl

theorem plane_burnside (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) :
    9 ∣ ∑ c : ZMod 3 × ZMod 3, (fixedFinset (planeAct α β c)).card := by
  classical
  let := planeMulAction α β hα hβ hcomm
  have : Fintype (Quotient (MulAction.orbitRel (Multiplicative (ZMod 3 × ZMod 3)) V)) :=
    Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod 3 × ZMod 3)) V
  have hterm : ∀ c : Multiplicative (ZMod 3 × ZMod 3),
      Fintype.card (MulAction.fixedBy V c) =
        (fixedFinset (planeAct α β (Multiplicative.toAdd c))).card := by
    intro c
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {v : V // planeAct α β (Multiplicative.toAdd c) v = v} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Finset.sum_congr rfl fun c _ => hterm c] at h
  have hsum : ∑ c : Multiplicative (ZMod 3 × ZMod 3),
      (fixedFinset (planeAct α β (Multiplicative.toAdd c))).card =
      ∑ c : ZMod 3 × ZMod 3, (fixedFinset (planeAct α β c)).card :=
    Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl
  rw [hsum] at h
  have hcard : Fintype.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
    rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
  rw [h, hcard]
  exact dvd_mul_left 9 _

theorem sum_plane (f : ZMod 3 × ZMod 3 → ℕ) :
    ∑ c, f c = f (0, 0) + (f (1, 0) + (f (2, 0) + (f (0, 1) + (f (0, 2) +
      (f (1, 1) + (f (2, 2) + (f (1, 2) + f (2, 1)))))))) := by
  have huniv : (univ : Finset (ZMod 3 × ZMod 3)) =
      {(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1), (2, 2), (1, 2), (2, 1)} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

variable [DecidableRel G.Adj]

theorem card_fixedFinset_of_pow_three (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (hg3 : g ^ 3 = 1) (hg1 : g ≠ 1) :
    (fixedFinset g).card = 0 ∨ (fixedFinset g).card = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hord : orderOf g = 3 := orderOf_eq_prime hg3 hg1
  have h1 := card_fixedFinset_le_three hG g hg1
  have h2 := prime_order_dvd_card_sub_fixed (by decide : Nat.Prime 3) g hord
  rw [hG.card_eq] at h2
  omega

theorem ne_one_of_fixedFinset_eq_empty (hG : IsConway99 G) (g : SimpleGraph.Aut G)
    (hg : fixedFinset g = ∅) : g ≠ 1 := by
  rintro rfl
  have h := congrArg Finset.card hg
  rw [fixedFinset_one, Finset.card_univ, hG.card_eq] at h
  simp at h

theorem adj_of_fixed_of_pow_three (hG : IsConway99 G) (g : SimpleGraph.Aut G) (hg3 : g ^ 3 = 1)
    (hcard : (fixedFinset g).card ≤ 3) {x y : V} (hx : g x = x) (hy : g y = y) (hxy : x ≠ y) :
    G.Adj x y := by
  by_contra hnadj
  have hcn := hG.card_commonNeighborFinset_not_adj hxy hnadj
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hcn
  have hmap : ∀ w, w ∈ G.commonNeighborFinset x y → g w ∈ G.commonNeighborFinset x y := by
    intro w hw
    rw [SimpleGraph.mem_commonNeighborFinset] at hw ⊢
    constructor
    · have := g.map_rel_iff.mpr hw.1
      rwa [hx] at this
    · have := g.map_rel_iff.mpr hw.2
      rwa [hy] at this
  have hp : p ∈ G.commonNeighborFinset x y := by rw [hset]; simp
  have hq : q ∈ G.commonNeighborFinset x y := by rw [hset]; simp
  have hp2 := hmap p hp
  have hq2 := hmap q hq
  rw [hset, Finset.mem_insert, Finset.mem_singleton] at hp2 hq2
  have hinj := g.toEquiv.injective
  have hpa : G.Adj x p ∧ G.Adj y p := by
    rw [← SimpleGraph.mem_commonNeighborFinset]
    exact hp
  have hqa : G.Adj x q ∧ G.Adj y q := by
    rw [← SimpleGraph.mem_commonNeighborFinset]
    exact hq
  rcases hp2 with hpp | hpq'
  · have hqq : g q = q := by
      rcases hq2 with hqp | hqq
      · exact (hpq (hinj (hpp.trans hqp.symm))).elim
      · exact hqq
    have hsub : ({x, y, p, q} : Finset V) ⊆ fixedFinset g := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqq⟩
    have hxp : x ≠ p := fun e => G.not_adj_self x (e ▸ hpa.1)
    have hxq : x ≠ q := fun e => G.not_adj_self x (e ▸ hqa.1)
    have hyp : y ≠ p := fun e => G.not_adj_self y (e ▸ hpa.2)
    have hyq : y ≠ q := fun e => G.not_adj_self y (e ▸ hqa.2)
    have h4 : ({x, y, p, q} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hpq]
      · simp [hyp, hyq]
      · simp [hxy, hxp, hxq]
    have := Finset.card_le_card hsub
    rw [h4] at this
    omega
  · have hqp : g q = p := by
      rcases hq2 with hqp | hqq
      · exact hqp
      · exact (hpq (hinj (hpq'.trans hqq.symm))).elim
    have h3 : (g ^ 3) p = q := by
      rw [pow_succ, pow_two, SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.mul_apply, hpq', hqp,
        hpq']
    rw [hg3] at h3
    exact hpq h3

theorem fixed_of_free_commute (hG : IsConway99 G)
    (hplane : ∀ α β : SimpleGraph.Aut G, α ^ 3 = 1 → β ^ 3 = 1 → Commute α β →
      ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ ∃ v, planeAct α β c v = v)
    (z g : SimpleGraph.Aut G) (hz : z ^ 3 = 1) (hg : g ^ 3 = 1) (hcomm : Commute z g)
    (hzfree : fixedFinset z = ∅) (hgz : g ≠ z) (hgz' : g ≠ z⁻¹) :
    (fixedFinset g).Nonempty := by
  by_contra hne
  have hgfree : fixedFinset g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hg1 : g ≠ 1 := ne_one_of_fixedFinset_eq_empty hG g hgfree
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  have v0 : (0 : ZMod 3).val = 0 := rfl
  have e00 : planeAct z g (0, 0) = 1 := planeAct_zero z g
  have e10 : planeAct z g (1, 0) = z := by simp [planeAct, v1, v0]
  have e20 : planeAct z g (2, 0) = z ^ 2 := by simp [planeAct, v2, v0]
  have e01 : planeAct z g (0, 1) = g := by simp [planeAct, v1, v0]
  have e02 : planeAct z g (0, 2) = g ^ 2 := by simp [planeAct, v2, v0]
  have e11 : planeAct z g (1, 1) = z * g := by simp [planeAct, v1]
  have e22 : planeAct z g (2, 2) = (z * g) ^ 2 := by
    simp only [planeAct, v2]
    exact (hcomm.mul_pow 2).symm
  have e12 : planeAct z g (1, 2) = z * g ^ 2 := by simp [planeAct, v1, v2]
  have hg4 : g ^ 4 = g := by
    calc g ^ 4 = g ^ 3 * g := by rw [← pow_succ]
      _ = g := by rw [hg, one_mul]
  have e21 : planeAct z g (2, 1) = (z * g ^ 2) ^ 2 := by
    simp only [planeAct, v2, v1, pow_one]
    rw [(hcomm.pow_right 2).mul_pow 2, ← pow_mul, hg4]
  have h11 : (z * g) ^ 3 = 1 := by rw [hcomm.mul_pow, hz, hg, one_mul]
  have h12 : (z * g ^ 2) ^ 3 = 1 := by
    rw [(hcomm.pow_right 2).mul_pow, hz, one_mul, ← pow_mul]
    calc g ^ (2 * 3) = (g ^ 3) ^ 2 := by rw [← pow_mul]
      _ = 1 := by rw [hg, one_pow]
  have n11 : z * g ≠ 1 := fun h => hgz' (eq_inv_of_mul_eq_one_right h)
  have n12 : z * g ^ 2 ≠ 1 := by
    intro h
    have h1 : g ^ 2 = z⁻¹ := eq_inv_of_mul_eq_one_right h
    have h2 : g = z := by
      have hg2 : g ^ 2 = g⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ]
        exact hg
      rw [hg2] at h1
      exact inv_injective h1
    exact hgz h2
  have c11 := card_fixedFinset_of_pow_three hG (z * g) h11 n11
  have c12 := card_fixedFinset_of_pow_three hG (z * g ^ 2) h12 n12
  have hb := plane_burnside z g hz hg hcomm
  rw [sum_plane, e00, e10, e20, e01, e02, e11, e22, e12, e21, fixedFinset_one,
    fixedFinset_sq z hz, fixedFinset_sq g hg, fixedFinset_sq (z * g) h11,
    fixedFinset_sq (z * g ^ 2) h12, hzfree, hgfree, Finset.card_univ, hG.card_eq,
    Finset.card_empty] at hb
  have z11 : (fixedFinset (z * g)).card = 0 := by omega
  have z12 : (fixedFinset (z * g ^ 2)).card = 0 := by omega
  obtain ⟨c, hc, v, hv⟩ := hplane z g hz hg hcomm
  have hmem : ∀ w : SimpleGraph.Aut G, w v = v → (fixedFinset w).card ≠ 0 := fun w hw =>
    Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hw⟩)
  have hcases : ∀ c : ZMod 3 × ZMod 3, c = (0, 0) ∨ c = (1, 0) ∨ c = (2, 0) ∨ c = (0, 1) ∨
      c = (0, 2) ∨ c = (1, 1) ∨ c = (2, 2) ∨ c = (1, 2) ∨ c = (2, 1) := by decide
  rcases hcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc rfl
  · rw [e10] at hv
    exact hmem z hv (by rw [hzfree, Finset.card_empty])
  · rw [e20] at hv
    exact hmem (z ^ 2) hv (by rw [fixedFinset_sq z hz, hzfree, Finset.card_empty])
  · rw [e01] at hv
    exact hmem g hv (by rw [hgfree, Finset.card_empty])
  · rw [e02] at hv
    exact hmem (g ^ 2) hv (by rw [fixedFinset_sq g hg, hgfree, Finset.card_empty])
  · rw [e11] at hv
    exact hmem (z * g) hv z11
  · rw [e22] at hv
    exact hmem ((z * g) ^ 2) hv (by rw [fixedFinset_sq (z * g) h11, z11])
  · rw [e12] at hv
    exact hmem (z * g ^ 2) hv z12
  · rw [e21] at hv
    exact hmem ((z * g ^ 2) ^ 2) hv (by rw [fixedFinset_sq (z * g ^ 2) h12, z12])

end PlaneFixed

end Conway99
