module

public import Conway99.Automorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section GridPartition

lemma rook_third_point : ∀ p q : Fin 3 × Fin 3, rookGraph3.Adj p q →
    ∃ r, rookGraph3.Adj p r ∧ rookGraph3.Adj q r := by
  decide

lemma rook_two_corners : ∀ p q : Fin 3 × Fin 3, p ≠ q → ¬ rookGraph3.Adj p q →
    ∃ r s, r ≠ s ∧ rookGraph3.Adj p r ∧ rookGraph3.Adj q r ∧ rookGraph3.Adj p s ∧
      rookGraph3.Adj q s := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsInducedGrid (G : SimpleGraph V) (g : Fin 3 × Fin 3 → V) : Prop :=
  Function.Injective g ∧ ∀ p q : Fin 3 × Fin 3, G.Adj (g p) (g q) ↔ rookGraph3.Adj p q

lemma grid_neighbor_unique {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    {g : Fin 3 × Fin 3 → V} (hg : IsInducedGrid G g) {x : V} (hx : ∀ p, g p ≠ x)
    {p q : Fin 3 × Fin 3} (hp : G.Adj x (g p)) (hq : G.Adj x (g q)) : p = q := by
  obtain ⟨hinj, hadj⟩ := hg
  by_contra hpq
  have hxm : x ∈ G.commonNeighborFinset (g p) (g q) := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    exact ⟨G.symm hp, G.symm hq⟩
  by_cases hr : rookGraph3.Adj p q
  · obtain ⟨r, hpr, hqr⟩ := rook_third_point p q hr
    have h1 := hG.card_commonNeighborFinset_adj ((hadj p q).mpr hr)
    have hgr : g r ∈ G.commonNeighborFinset (g p) (g q) := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨(hadj p r).mpr hpr, (hadj q r).mpr hqr⟩
    have h2 : 1 < (G.commonNeighborFinset (g p) (g q)).card :=
      Finset.one_lt_card.mpr ⟨g r, hgr, x, hxm, hx r⟩
    omega
  · obtain ⟨r, s, hrs, hpr, hqr, hps, hqs⟩ := rook_two_corners p q hpq hr
    have hne : g p ≠ g q := fun h => hpq (hinj h)
    have hnadj : ¬ G.Adj (g p) (g q) := fun h => hr ((hadj p q).mp h)
    have h2 := hG.card_commonNeighborFinset_not_adj hne hnadj
    have hgr : g r ∈ G.commonNeighborFinset (g p) (g q) := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨(hadj p r).mpr hpr, (hadj q r).mpr hqr⟩
    have hgs : g s ∈ G.commonNeighborFinset (g p) (g q) := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨(hadj p s).mpr hps, (hadj q s).mpr hqs⟩
    have h3 : 2 < (G.commonNeighborFinset (g p) (g q)).card := by
      rw [Finset.two_lt_card_iff]
      exact ⟨g r, g s, x, hgr, hgs, hxm, fun h => hrs (hinj h), hx r, hx s⟩
    omega

theorem card_filter_adj_eq_one_of_nine {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (R : Finset V) (hRcard : R.card = 9)
    (hin : ∀ r ∈ R, (R.filter (G.Adj r)).card = 4)
    (hle : ∀ y, y ∉ R → (R.filter (G.Adj y)).card ≤ 1) {x : V} (hx : x ∉ R) :
    (R.filter (G.Adj x)).card = 1 := by
  set O := Finset.univ \ R with hO
  have hOcard : O.card = 90 := by
    rw [hO, Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, hG.card_eq,
      hRcard]
  have hle' : ∀ y ∈ O, (R.filter (G.Adj y)).card ≤ 1 := by
    intro y hy
    rw [hO, Finset.mem_sdiff] at hy
    exact hle y hy.2
  have hRnb : ∀ r ∈ R, (O.filter (G.Adj r)).card = 10 := by
    intro r hr
    have hsplit : G.neighborFinset r = R.filter (G.Adj r) ∪ O.filter (G.Adj r) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter, hO,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hy : y ∈ R
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    have hdisj : Disjoint (R.filter (G.Adj r)) (O.filter (G.Adj r)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_filter] at hy1 hy2
      rw [hO, Finset.mem_sdiff] at hy2
      exact hy2.1.2 hy1.1
    have h14 : (G.neighborFinset r).card = 14 := hG.degree_eq r
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hin r hr] at h14
    omega
  have hdouble : ∑ y ∈ O, (R.filter (G.Adj y)).card = ∑ r ∈ R, (O.filter (G.Adj r)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y r]
  have hsum : ∑ y ∈ O, (R.filter (G.Adj y)).card = 90 := by
    rw [hdouble, Finset.sum_congr rfl hRnb, Finset.sum_const, smul_eq_mul, hRcard]
  have hxO : x ∈ O := by
    rw [hO, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ x, hx⟩
  by_contra hne
  have hzero : (R.filter (G.Adj x)).card = 0 := by
    have := hle' x hxO
    omega
  have hrest : ∑ y ∈ O.erase x, (R.filter (G.Adj y)).card ≤ (O.erase x).card * 1 := by
    have h := Finset.sum_le_card_nsmul (O.erase x) (fun y => (R.filter (G.Adj y)).card) 1
      (fun y hy => hle' y (Finset.mem_of_mem_erase hy))
    simpa using h
  have hdecomp := Finset.add_sum_erase O (fun y => (R.filter (G.Adj y)).card) hxO
  rw [Finset.card_erase_of_mem hxO, hOcard] at hrest
  omega

theorem grid_outside_neighbor_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {g : Fin 3 × Fin 3 → V} (hg : IsInducedGrid G g) {x : V}
    (hx : ∀ p, g p ≠ x) :
    ((Finset.univ.image g).filter (G.Adj x)).card = 1 := by
  obtain ⟨hinj, hadj⟩ := hg
  have hRcard : (Finset.univ.image g).card = 9 := by
    rw [Finset.card_image_of_injective _ hinj]
    rfl
  refine card_filter_adj_eq_one_of_nine hG (Finset.univ.image g) hRcard ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨p, _, rfl⟩ := hr
    have hin : (Finset.univ.image g).filter (G.Adj (g p)) =
        (Finset.univ.filter (rookGraph3.Adj p)).image g := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨q, rfl⟩, h⟩
        exact ⟨q, (hadj p q).mp h, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, rfl⟩, (hadj p q).mpr hq⟩
    rw [hin, Finset.card_image_of_injective _ hinj]
    exact rookGraph3_isSRG.degree_eq p
  · intro y hy
    rw [Finset.mem_image] at hy
    have hy' : ∀ p, g p ≠ y := fun p h => hy ⟨p, Finset.mem_univ p, h⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, Finset.mem_image] at ha hb
    obtain ⟨⟨p, _, rfl⟩, hap⟩ := ha
    obtain ⟨⟨q, _, rfl⟩, hbq⟩ := hb
    rw [grid_neighbor_unique hG ⟨hinj, hadj⟩ hy' hap hbq]
  · rw [Finset.mem_image]
    exact fun ⟨p, _, h⟩ => hx p h

end GridPartition

end Conway99
