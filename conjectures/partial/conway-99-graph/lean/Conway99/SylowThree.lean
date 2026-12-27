module

public import Conway99.PlaneFixed
public import Conway99.ElementOrders

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SylowThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pow_three_of_mem (hG : IsConway99 G) (P : Subgroup (SimpleGraph.Aut G))
    (hP : Nat.card P = 27) (p : P) : (p : SimpleGraph.Aut G) ^ 3 = 1 := by
  have h1 := orderOf_mem hG (p : SimpleGraph.Aut G)
  have h2 : orderOf (p : SimpleGraph.Aut G) ∣ 27 := by
    rw [← hP, Subgroup.orderOf_coe]
    exact orderOf_dvd_natCard p
  have h3 : orderOf (p : SimpleGraph.Aut G) ∣ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h | h <;> rw [h] at h2 ⊢ <;> omega
  exact orderOf_dvd_iff_pow_eq_one.mp h3

theorem card_stabilizer_dvd_three (hG : IsConway99 G) (P : Subgroup (SimpleGraph.Aut G))
    (hP : Nat.card P = 27) (v : V) : Nat.card (MulAction.stabilizer P v) ∣ 3 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have h27 : Nat.card (MulAction.stabilizer P v) ∣ 27 := by
    rw [← hP]
    exact Subgroup.card_subgroup_dvd_card _
  have hle : (MulAction.stabilizer P v).map P.subtype ≤
      MulAction.stabilizer (SimpleGraph.Aut G) v := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have h6 : Nat.card (MulAction.stabilizer P v) ∣ 6 := by
    have h := Subgroup.card_dvd_of_le hle
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at h
    exact h.trans (card_stabilizer_dvd_six hG v)
  have h := Nat.dvd_gcd h27 h6
  rwa [show Nat.gcd 27 6 = 3 by decide] at h

theorem fixedFinset_central_eq_empty (hG : IsConway99 G) (P : Subgroup (SimpleGraph.Aut G))
    (hP : Nat.card P = 27) (z : P) (hz1 : z ≠ 1)
    (hcomm : ∀ p : P, Commute (z : SimpleGraph.Aut G) (p : SimpleGraph.Aut G)) :
    fixedFinset (z : SimpleGraph.Aut G) = ∅ := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hx' : (z : SimpleGraph.Aut G) x = x := (Finset.mem_filter.mp hx).2
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
  have : Fintype (MulAction.stabilizer P x) := Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P x
  rw [← Nat.card_eq_fintype_card (α := P), hP,
    ← Nat.card_eq_fintype_card (α := MulAction.stabilizer P x)] at hos
  have hst := Nat.le_of_dvd (by norm_num) (card_stabilizer_dvd_three hG P hP x)
  have hsub : ∀ y ∈ MulAction.orbit P x, y ∈ fixedFinset (z : SimpleGraph.Aut G) := by
    rintro _ ⟨p, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (z : SimpleGraph.Aut G) ((p : SimpleGraph.Aut G) x) = (p : SimpleGraph.Aut G) x
    rw [← SimpleGraph.Aut.mul_apply, (hcomm p).eq, SimpleGraph.Aut.mul_apply, hx']
  have hle : Fintype.card (MulAction.orbit P x) ≤ (fixedFinset (z : SimpleGraph.Aut G)).card := by
    rw [← Fintype.card_coe (fixedFinset (z : SimpleGraph.Aut G))]
    exact Fintype.card_le_of_injective (fun y => ⟨y.1, hsub y.1 y.2⟩)
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  have hz1' : (z : SimpleGraph.Aut G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  have h3 := card_fixedFinset_le_three hG (z : SimpleGraph.Aut G) hz1'
  nlinarith

theorem subgroup_27_false (hG : IsConway99 G)
    (hplane : ∀ α β : SimpleGraph.Aut G, α ^ 3 = 1 → β ^ 3 = 1 → Commute α β →
      ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ ∃ v, planeAct α β c v = v)
    (P : Subgroup (SimpleGraph.Aut G)) (hP : Nat.card P = 27) : False := by
  classical
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hPg : IsPGroup 3 P := IsPGroup.of_card (n := 3) (by rw [hP]; norm_num)
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP]; norm_num)
  have hcen : Nontrivial (Subgroup.center P) := hPg.center_nontrivial
  obtain ⟨⟨z, hzc⟩, hzne⟩ := exists_ne (1 : Subgroup.center P)
  have hz1 : z ≠ 1 := fun h => hzne (Subtype.ext h)
  have hcomm : ∀ p : P, Commute (z : SimpleGraph.Aut G) (p : SimpleGraph.Aut G) := by
    intro p
    have h := Subgroup.mem_center_iff.mp hzc p
    exact (congrArg (fun q : P => (q : SimpleGraph.Aut G)) h).symm
  have hz3 := pow_three_of_mem hG P hP z
  have hzfree := fixedFinset_central_eq_empty hG P hP z hz1 hcomm
  have hz1' : (z : SimpleGraph.Aut G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  have hzinv : z⁻¹ ≠ z := by
    intro h
    have h2 : z * z = 1 := by
      nth_rewrite 1 [← h]
      exact inv_mul_cancel z
    apply hz1'
    have h2' : (z : SimpleGraph.Aut G) ^ 2 = 1 := by
      rw [pow_two]
      exact congrArg (fun q : P => (q : SimpleGraph.Aut G)) h2
    have h3 : (z : SimpleGraph.Aut G) ^ 3 = (z : SimpleGraph.Aut G) ^ 2 * z := pow_succ _ 2
    rw [hz3, h2', one_mul] at h3
    exact h3.symm
  have : Fintype P := Fintype.ofFinite P
  have hval : ∀ p : P, (fixedFinset (p : SimpleGraph.Aut G)).card +
      ((if p = z then 3 else 0) + (if p = z⁻¹ then 3 else 0)) =
        3 + (if p = 1 then 96 else 0) := by
    intro p
    by_cases hp1 : p = 1
    · subst hp1
      have e1 : (1 : P) ≠ z := fun h => hz1 h.symm
      have e2 : (1 : P) ≠ z⁻¹ := fun h => hz1 (inv_eq_one.mp h.symm)
      rw [ite_eq_right e1, ite_eq_right e2, ite_eq_left rfl]
      change (fixedFinset (1 : SimpleGraph.Aut G)).card + (0 + 0) = 3 + 96
      rw [fixedFinset_one, Finset.card_univ, hG.card_eq]
    · by_cases hpz : p = z
      · subst hpz
        rw [ite_eq_left rfl, ite_eq_right (fun h => hzinv h.symm), ite_eq_right hp1, hzfree,
          Finset.card_empty]
      · by_cases hpz' : p = z⁻¹
        · subst hpz'
          rw [ite_eq_right hpz, ite_eq_left rfl, ite_eq_right hp1]
          change (fixedFinset ((z : SimpleGraph.Aut G))⁻¹).card + (0 + 3) = 3 + 0
          rw [fixedFinset_inv _ hz3, hzfree, Finset.card_empty]
        · rw [ite_eq_right hpz, ite_eq_right hpz', ite_eq_right hp1]
          have hp3 := pow_three_of_mem hG P hP p
          have hp1' : (p : SimpleGraph.Aut G) ≠ 1 := fun h => hp1 (Subtype.ext h)
          have hne := fixed_of_free_commute hG hplane (z : SimpleGraph.Aut G)
            (p : SimpleGraph.Aut G) hz3 hp3 (hcomm p) hzfree
            (fun h => hpz (Subtype.ext h)) (fun h => hpz' (Subtype.ext h))
          have hc := card_fixedFinset_of_pow_three hG (p : SimpleGraph.Aut G) hp3 hp1'
          have hpos := Finset.card_pos.mpr hne
          omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset P)) rfl fun p _ => hval p
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [← Nat.card_eq_fintype_card (α := P), hP] at hsum
  have : Fintype (Quotient (MulAction.orbitRel P V)) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group P V
  have hterm : ∀ p : P, Fintype.card (MulAction.fixedBy V p) =
      (fixedFinset (p : SimpleGraph.Aut G)).card := by
    intro p
    rw [← Nat.card_eq_fintype_card]
    change Nat.card {v : V // (p : SimpleGraph.Aut G) v = v} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← Nat.card_eq_fintype_card (α := P), hP] at hb
  omega

end SylowThree

end Conway99
