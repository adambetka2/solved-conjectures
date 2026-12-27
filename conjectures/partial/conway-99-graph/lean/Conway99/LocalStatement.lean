module

public import Conway99.Automorphisms
public import Conway99.MathlibStatement
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section LocalStatement

variable {V : Type*}

def NonEdgesAreDiagonals (G : _root_.SimpleGraph V) : Prop :=
  Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

variable [Fintype V] [DecidableEq V]

lemma SimpleGraph.toMathlib_neighborSet_inter (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :
    G.toMathlib.neighborSet u ∩ G.toMathlib.neighborSet w =
      ((G.commonNeighborFinset u w : Finset V) : Set V) := by
  ext x
  simp [_root_.SimpleGraph.mem_neighborSet]

omit [Fintype V] in
lemma exists_third_of_card_three {s : Finset V} (hs : s.card = 3) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) : ∃ c ∈ s, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hcard : ((s.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hs]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hcmem : c ∈ (s.erase a).erase b := by rw [hc]; simp
  rw [Finset.mem_erase, Finset.mem_erase] at hcmem
  refine ⟨c, hcmem.2.2, hcmem.2.1, hcmem.1, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have : x ∈ (s.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc, Finset.mem_singleton] at this
        exact Or.inr (Or.inr this)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hcmem.2.2

theorem locallyLinear_of_commonNeighbors_adj_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlam : ∀ u w : V, G.Adj u w → (G.commonNeighborFinset u w).card = 1) :
    G.toMathlib.LocallyLinear := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht hst
    rw [_root_.SimpleGraph.mem_cliqueSet_iff] at hs ht
    intro a ha b hb
    by_contra hab
    have has : a ∈ s := ha.1
    have hat : a ∈ t := ha.2
    have hbs : b ∈ s := hb.1
    have hbt : b ∈ t := hb.2
    obtain ⟨c, hcs, hca, hcb, hsc⟩ := exists_third_of_card_three hs.card_eq has hbs hab
    obtain ⟨d, hdt, hda, hdb, htd⟩ := exists_third_of_card_three ht.card_eq hat hbt hab
    have hadj : G.Adj a b := hs.isClique has hbs hab
    have hcmem : c ∈ G.commonNeighborFinset a b := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨hs.isClique has hcs hca.symm, hs.isClique hbs hcs hcb.symm⟩
    have hdmem : d ∈ G.commonNeighborFinset a b := by
      rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨ht.isClique hat hdt hda.symm, ht.isClique hbt hdt hdb.symm⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hlam a b hadj)
    rw [hz, Finset.mem_singleton] at hcmem hdmem
    apply hst
    rw [hsc, htd, hcmem, hdmem]
  · intro x y hxy
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hlam x y hxy)
    have hzmem : z ∈ G.commonNeighborFinset x y := by rw [hz]; simp
    rw [SimpleGraph.mem_commonNeighborFinset] at hzmem
    refine ⟨{x, y, z}, ?_, by simp, by simp⟩
    exact _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hzmem.1, hzmem.2⟩

theorem commonNeighbors_adj_one_of_locallyLinear (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (hH : H.LocallyLinear) (u w : V) (huw : H.Adj u w) :
    ((SimpleGraph.ofMathlib H).commonNeighborFinset u w).card = 1 := by
  obtain ⟨s, hs, hus, hws⟩ := hH.2 huw
  have hne : u ≠ w := huw.ne
  obtain ⟨z, hzs, hzu, hzw, hsz⟩ := exists_third_of_card_three hs.card_eq hus hws hne
  have huz : H.Adj u z := hs.isClique hus hzs hzu.symm
  have hwz : H.Adj w z := hs.isClique hws hzs hzw.symm
  rw [Finset.card_eq_one]
  refine ⟨z, ?_⟩
  ext x
  simp only [SimpleGraph.mem_commonNeighborFinset, SimpleGraph.ofMathlib_adj,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hux, hwx⟩
    by_contra hxz
    have ht : H.IsNClique 3 {u, w, x} :=
      _root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, hux, hwx⟩
    have hst : s ≠ {u, w, x} := by
      intro heq
      have hzmem : z ∈ ({u, w, x} : Finset V) := heq ▸ hzs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with h | h | h
      · exact hzu h
      · exact hzw h
      · exact hxz h.symm
    have hsub := hH.1 (_root_.SimpleGraph.mem_cliqueSet_iff.mpr hs)
      (_root_.SimpleGraph.mem_cliqueSet_iff.mpr ht) hst
    have hu' : u ∈ ((s : Set V) ∩ (({u, w, x} : Finset V) : Set V)) := ⟨hus, by simp⟩
    have hw' : w ∈ ((s : Set V) ∩ (({u, w, x} : Finset V) : Set V)) := ⟨hws, by simp⟩
    exact hne (hsub hu' hw')
  · rintro rfl
    exact ⟨huz, hwz⟩

end LocalStatement

theorem degree_eq_fourteen_of_srg_99_1_2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsStronglyRegular G 99 k 1 2) :
    k = 14 := by
  have hparam := srg_param_eq hG (by omega)
  have hcard : 0 < Fintype.card V := by rw [hG.card_eq]; omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  have hk : k < 99 := by
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj (G.mem_neighborFinset.mp hx)).symm, Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hG.card_eq] at hle
    have hdeg := hG.degree_eq u
    unfold SimpleGraph.degree at hdeg
    omega
  interval_cases k <;> omega

theorem conway99Problem_iff_locallyLinear :
    Conway99Problem ↔
      ∃ H : _root_.SimpleGraph (Fin 99), H.LocallyLinear ∧ NonEdgesAreDiagonals H := by
  classical
  constructor
  · rintro ⟨G, inst, hG⟩
    refine ⟨G.toMathlib, ?_, ?_⟩
    · exact locallyLinear_of_commonNeighbors_adj_one G
        (fun u w huw => hG.card_commonNeighborFinset_adj huw)
    · intro u w hne hnot
      rw [SimpleGraph.toMathlib_neighborSet_inter, Set.ncard_coe_finset]
      exact hG.card_commonNeighborFinset_not_adj hne hnot
  · rintro ⟨H, hLL, hNE⟩
    let G := SimpleGraph.ofMathlib H
    have hlam : ∀ u w : Fin 99, G.Adj u w → (G.commonNeighborFinset u w).card = 1 :=
      fun u w huw => commonNeighbors_adj_one_of_locallyLinear H hLL u w huw
    have hmu : ∀ u w : Fin 99, u ≠ w → ¬ G.Adj u w → (G.commonNeighborFinset u w).card = 2 := by
      intro u w hne hnot
      have h := hNE hne hnot
      have hset : H.neighborSet u ∩ H.neighborSet w =
          ((G.commonNeighborFinset u w : Finset (Fin 99)) : Set (Fin 99)) :=
        SimpleGraph.toMathlib_neighborSet_inter G u w
      rw [hset, Set.ncard_coe_finset] at h
      exact h
    obtain ⟨k, hk⟩ := isStronglyRegular_of_commonNeighbors_const_ge_two G (by omega) hlam hmu
    rw [Fintype.card_fin] at hk
    have hk14 := degree_eq_fourteen_of_srg_99_1_2 hk
    subst hk14
    exact ⟨G, inferInstance, hk⟩

end Conway99
