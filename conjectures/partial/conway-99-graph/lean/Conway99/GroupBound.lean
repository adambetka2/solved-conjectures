module

public import Conway99.GroupOrder
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section GroupBound

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_moved_of_card_nine {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (K : Subgroup (SimpleGraph.Aut G)) (hK : Nat.card K = 9) (v : V) :
    ∃ g ∈ K, g v ≠ v := by
  by_contra hcon
  have hfixv : ∀ g : K, (g : SimpleGraph.Aut G) v = v := by
    intro g
    by_contra h
    exact hcon ⟨g.1, g.2, h⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hK' : Nat.card K = 3 ^ 2 := by rw [hK]; norm_num
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  have hcommK : ∀ x y : K, x * y = y * x :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hK').is_comm.comm
  have hpow9 : ∀ x : K, (x : SimpleGraph.Aut G) ^ 9 = 1 := by
    intro x
    have h := pow_card_eq_one' (x := x)
    rw [hK] at h
    have := congrArg (fun z : K => (z : SimpleGraph.Aut G)) h
    simpa using this
  have hpow3 : ∀ x : K, x ≠ 1 → ∃ y : K, orderOf (y : SimpleGraph.Aut G) = 3 ∧
      ∀ w : V, (x : SimpleGraph.Aut G) w = w → (y : SimpleGraph.Aut G) w = w := by
    intro x hx
    have hdvd : orderOf x ∣ 3 ^ 2 := by
      rw [← hK']
      exact orderOf_dvd_natCard x
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
    rw [← Subgroup.orderOf_coe] at hjeq
    interval_cases j
    · exfalso
      apply hx
      have h1 : orderOf x = 1 := by rw [← Subgroup.orderOf_coe]; simpa using hjeq
      exact orderOf_eq_one_iff.mp h1
    · exact ⟨x, by simpa using hjeq, fun w hw => hw⟩
    · have h9 : orderOf (x : SimpleGraph.Aut G) = 9 := by simpa using hjeq
      refine ⟨x ^ 3, ?_, ?_⟩
      · rw [Subgroup.coe_pow, orderOf_pow' _ (by norm_num : (3 : ℕ) ≠ 0), h9]
        decide
      · intro w hw
        rw [Subgroup.coe_pow, SimpleGraph.Aut.pow_apply]
        exact Function.iterate_fixed hw 3
  have hcardK : 1 < Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, hK]
    norm_num
  obtain ⟨x0, hx0⟩ := Fintype.exists_ne_of_one_lt_card hcardK 1
  obtain ⟨y0, hy0, _⟩ := hpow3 x0 hx0
  have hy0v : (y0 : SimpleGraph.Aut G) v = v := hfixv y0
  have hthree : ∀ y : SimpleGraph.Aut G, orderOf y = 3 → y v = v → (fixedFinset y).card = 3 := by
    intro y hy hyv
    have hmem := fixed_card_of_order_three hG y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have hm : v ∈ fixedFinset y := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyv⟩
      rw [Finset.card_eq_zero] at h
      rw [h] at hm
      simp at hm
    · exact h
  have hcard3 := hthree (y0 : SimpleGraph.Aut G) hy0 hy0v
  have hsplit := card_fixedFinset_split (y0 : SimpleGraph.Aut G) hy0v
  have hmod := card_fixedNeighbors_modEq (by decide : Nat.Prime 3) (y0 : SimpleGraph.Aut G) hy0 hy0v
  have hN : (G.neighborFinset v).card = 14 := hG.degree_eq v
  rw [hN] at hmod
  have hfn : (fixedNeighbors (y0 : SimpleGraph.Aut G) v).card = 2 := by
    have hle : (fixedNeighbors (y0 : SimpleGraph.Aut G) v).card ≤ 2 := by omega
    unfold Nat.ModEq at hmod
    interval_cases h : (fixedNeighbors (y0 : SimpleGraph.Aut G) v).card
    · omega
    · omega
    · rfl
  obtain ⟨a, a', haa', hpair⟩ := Finset.card_eq_two.mp hfn
  have ha : a ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v := by rw [hpair]; simp
  have ha' : a' ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v := by rw [hpair]; simp
  simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha ha'
  have hmap : ∀ (g : K) (c : V), c ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v →
      (g : SimpleGraph.Aut G) c ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v := by
    intro g c hc
    simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hc ⊢
    refine ⟨(adj_fixed_iff (g : SimpleGraph.Aut G) (hfixv g) c).mpr hc.1, ?_⟩
    have hcm := congrArg (fun w : K => (w : SimpleGraph.Aut G) c) (hcommK y0 g)
    simp only [Subgroup.coe_mul, SimpleGraph.Aut.mul_apply] at hcm
    rw [hcm, hc.2]
  have hfix_pair : ∀ (g : K) (c c' : V), c ≠ c' →
      fixedNeighbors (y0 : SimpleGraph.Aut G) v = {c, c'} → (g : SimpleGraph.Aut G) c = c := by
    intro g c c' hcc' hset
    have hc : c ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v := by rw [hset]; simp
    have hc' : c' ∈ fixedNeighbors (y0 : SimpleGraph.Aut G) v := by rw [hset]; simp
    have h1 := hmap g c hc
    have h2 := hmap g c' hc'
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1
    · exact h1
    · exfalso
      have h3 : (g : SimpleGraph.Aut G) c' = c := by
        rcases h2 with h2 | h2
        · exact h2
        · exact (hcc' ((g : SimpleGraph.Aut G).injective (h1.trans h2.symm))).elim
      have hsq : (g : SimpleGraph.Aut G) ((g : SimpleGraph.Aut G) c) = c := by rw [h1, h3]
      have h8 := aut_pow_two_fixed (g : SimpleGraph.Aut G) hsq 4
      have h9 := congrArg (fun τ : SimpleGraph.Aut G => τ c) (hpow9 g)
      simp only [SimpleGraph.Aut.one_apply] at h9
      rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_succ', SimpleGraph.Aut.mul_apply, h8, h1]
        at h9
      exact hcc' h9.symm
  have hga : ∀ g : K, (g : SimpleGraph.Aut G) a = a := fun g => hfix_pair g a a' haa' hpair
  have hga' : ∀ g : K, (g : SimpleGraph.Aut G) a' = a' := by
    intro g
    refine hfix_pair g a' a (Ne.symm haa') ?_
    rw [hpair, Finset.pair_comm]
  have hva : v ≠ a := G.ne_of_adj ha.1
  have hva' : v ≠ a' := G.ne_of_adj ha'.1
  have hfixsub : ∀ g : K, g ≠ 1 → ∀ w : V, (g : SimpleGraph.Aut G) w = w →
      w = v ∨ w = a ∨ w = a' := by
    intro g hg w hw
    obtain ⟨y, hy, hyfix⟩ := hpow3 g hg
    have hy3 := hthree (y : SimpleGraph.Aut G) hy (hfixv y)
    have hsub : ({v, a, a'} : Finset V) ⊆ fixedFinset (y : SimpleGraph.Aut G) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      rcases hz with rfl | rfl | rfl
      · exact hfixv y
      · exact hga y
      · exact hga' y
    have hc3 : ({v, a, a'} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair haa']
      simp [hva, hva']
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hy3, hc3])
    have hwm : w ∈ fixedFinset (y : SimpleGraph.Aut G) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyfix w hw⟩
    rw [← heq] at hwm
    simpa using hwm
  set B := ((G.neighborFinset v).erase a).erase a' with hB
  have hBcard : B.card = 12 := by
    rw [hB, Finset.card_erase_of_mem, Finset.card_erase_of_mem (G.mem_neighborFinset.mpr ha.1), hN]
    exact Finset.mem_erase.mpr ⟨Ne.symm haa', G.mem_neighborFinset.mpr ha'.1⟩
  have horbit : ∀ b ∈ B, Function.Injective (fun g : K => (g : SimpleGraph.Aut G) b) ∧
      ∀ g : K, (g : SimpleGraph.Aut G) b ∈ B := by
    intro b hb
    rw [hB, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hb
    obtain ⟨hba', hba, hvb⟩ := hb
    constructor
    · intro g g' hgg
      by_contra hne
      have hne1 : g'⁻¹ * g ≠ 1 := by
        intro h1
        apply hne
        exact (inv_mul_eq_one.mp h1).symm
      have hgb : (g : SimpleGraph.Aut G) b = (g' : SimpleGraph.Aut G) b := hgg
      have hwb : ((g'⁻¹ * g : K) : SimpleGraph.Aut G) b = b := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, SimpleGraph.Aut.mul_apply, hgb,
          SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply]
      rcases hfixsub (g'⁻¹ * g) hne1 b hwb with h | h | h
      · exact G.ne_of_adj hvb h.symm
      · exact hba h
      · exact hba' h
    · intro g
      rw [hB, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      refine ⟨?_, ?_, (adj_fixed_iff (g : SimpleGraph.Aut G) (hfixv g) b).mpr hvb⟩
      · intro h
        apply hba'
        apply (g : SimpleGraph.Aut G).injective
        rw [h, hga' g]
      · intro h
        apply hba
        apply (g : SimpleGraph.Aut G).injective
        rw [h, hga g]
  have hBpos : 0 < B.card := by rw [hBcard]; norm_num
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hBpos
  set Ob := Finset.univ.image (fun g : K => (g : SimpleGraph.Aut G) b) with hOb
  have hObcard : Ob.card = 9 := by
    rw [hOb, Finset.card_image_of_injective _ (horbit b hb).1, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hK]
  have hObsub : Ob ⊆ B := by
    intro z hz
    rw [hOb, Finset.mem_image] at hz
    obtain ⟨g, _, rfl⟩ := hz
    exact (horbit b hb).2 g
  obtain ⟨c, hcB, hcO⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show Ob.card < B.card by rw [hObcard, hBcard]; norm_num)
  set Oc := Finset.univ.image (fun g : K => (g : SimpleGraph.Aut G) c) with hOc
  have hOccard : Oc.card = 9 := by
    rw [hOc, Finset.card_image_of_injective _ (horbit c hcB).1, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hK]
  have hOcsub : Oc ⊆ B := by
    intro z hz
    rw [hOc, Finset.mem_image] at hz
    obtain ⟨g, _, rfl⟩ := hz
    exact (horbit c hcB).2 g
  have hdisj : Disjoint Ob Oc := by
    rw [Finset.disjoint_left]
    intro z hzb hzc
    rw [hOb, Finset.mem_image] at hzb
    rw [hOc, Finset.mem_image] at hzc
    obtain ⟨g, _, hg⟩ := hzb
    obtain ⟨g', _, hg'⟩ := hzc
    apply hcO
    rw [hOb, Finset.mem_image]
    refine ⟨g'⁻¹ * g, Finset.mem_univ _, ?_⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inv, SimpleGraph.Aut.mul_apply, hg, ← hg',
      SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply]
  have hunion : (Ob ∪ Oc).card ≤ B.card := Finset.card_le_card (Finset.union_subset hObsub hOcsub)
  rw [Finset.card_union_of_disjoint hdisj, hObcard, hOccard, hBcard] at hunion
  omega

theorem not_81_dvd_card_aut {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    ¬ 81 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := 4) (by simpa using h)
  have hstab : ∀ v : V, ¬ 9 ∣ Nat.card (MulAction.stabilizer P v) := by
    intro v h9
    have h9' : 3 ^ 2 ∣ Nat.card (MulAction.stabilizer P v) := h9
    obtain ⟨K, hK⟩ :=
      Sylow.exists_subgroup_card_pow_prime (G := MulAction.stabilizer P v) 3 h9'
    have hK' : Nat.card ((K.map (MulAction.stabilizer P v).subtype).map P.subtype) = 9 := by
      rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _),
        Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
      norm_num
    obtain ⟨g, hg, hgv⟩ := exists_moved_of_card_nine hG _ hK' v
    apply hgv
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hx
    exact MulAction.mem_stabilizer_iff.mp y.2
  have : Fintype P := Fintype.ofFinite P
  have : Fintype (Quotient (MulAction.orbitRel P V)) := Fintype.ofFinite _
  have : ∀ b : V, Fintype (MulAction.stabilizer P b) := fun b => Fintype.ofFinite _
  have hclass := MulAction.card_eq_sum_card_group_div_card_stabilizer P V
  have hterm : ∀ ω : Quotient (MulAction.orbitRel P V),
      27 ∣ Fintype.card P / Fintype.card (MulAction.stabilizer P ω.out) := by
    intro ω
    have hdvd : Nat.card (MulAction.stabilizer P ω.out) ∣ Nat.card P :=
      Subgroup.card_subgroup_dvd_card _
    have hn9 := hstab ω.out
    rw [hP] at hdvd
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdvd
    rw [hjeq] at hn9
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP, hjeq]
    interval_cases j
    · norm_num
    · norm_num
    · exact (hn9 (by norm_num)).elim
    · exact (hn9 (by norm_num)).elim
    · exact (hn9 (by norm_num)).elim
  have h27 : 27 ∣ Fintype.card V := by
    rw [hclass]
    exact Finset.dvd_sum (fun ω _ => hterm ω)
  rw [hG.card_eq] at h27
  omega

theorem card_aut_dvd {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 4158 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpdvd : p ∣ Nat.card (SimpleGraph.Aut G) := dvd_trans (dvd_pow_self p hk.ne') hpk
  have hmem := prime_dvd_card_aut_mem hG hp hpdvd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · have hk1 : k < 2 := by
      by_contra hk2
      exact not_four_dvd_card_aut hG (dvd_trans (pow_dvd_pow 2 (not_lt.mp hk2)) hpk)
    interval_cases k
    norm_num
  · have hk1 : k < 4 := by
      by_contra hk2
      exact not_81_dvd_card_aut hG (dvd_trans (pow_dvd_pow 3 (not_lt.mp hk2)) hpk)
    interval_cases k <;> norm_num
  · have hk1 : k < 2 := by
      by_contra hk2
      exact not_49_dvd_card_aut hG (dvd_trans (pow_dvd_pow 7 (not_lt.mp hk2)) hpk)
    interval_cases k
    norm_num
  · have hk1 : k < 2 := by
      by_contra hk2
      exact not_121_dvd_card_aut hG (dvd_trans (pow_dvd_pow 11 (not_lt.mp hk2)) hpk)
    interval_cases k
    norm_num

end GroupBound

end Conway99
