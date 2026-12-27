module

public import Conway99.SrgSpectral

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section Hanging

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_nonNeighbor_of_two_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {u a b w : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a ≠ b)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hwu : w ≠ u) : w ∈ nonNeighborFinset G u := by
  rw [mem_nonNeighborFinset]
  refine ⟨hwu, fun huw => ?_⟩
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, hNdeg1, _⟩ := hloc u
  have h1 := hNdeg1 w (G.mem_neighborFinset.mpr huw)
  have ha' : a ∈ (G.neighborFinset u).filter (G.Adj w) :=
    Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr ha, hwa⟩
  have hb' : b ∈ (G.neighborFinset u).filter (G.Adj w) :=
    Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr hb, hwb⟩
  have h2 : 1 < ((G.neighborFinset u).filter (G.Adj w)).card :=
    Finset.one_lt_card.mpr ⟨a, ha', b, hb', hab⟩
  omega

def IsNonadjacentNeighborPair (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (s : Finset V) :
    Prop :=
  s.card = 2 ∧ s ⊆ G.neighborFinset u ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ G.Adj a b

theorem commonNeighbors_isNonadjacentNeighborPair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {u w : V} (hw : w ∈ nonNeighborFinset G u) :
    IsNonadjacentNeighborPair G u (G.commonNeighborFinset u w) := by
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, _, _, _, _, hMnonadj, _⟩ := hloc u
  have hw' := (mem_nonNeighborFinset G).mp hw
  refine ⟨hG.card_commonNeighborFinset_not_adj hw'.1.symm hw'.2, Finset.inter_subset_left, ?_⟩
  intro a ha b hb hab
  rw [SimpleGraph.mem_commonNeighborFinset] at ha hb
  exact hMnonadj w hw a (G.mem_neighborFinset.mpr ha.1) b (G.mem_neighborFinset.mpr hb.1)
    ha.2 hb.2 hab

theorem commonNeighbors_injOn_nonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (u : V) {w w' : V} (hw : w ∈ nonNeighborFinset G u)
    (hw' : w' ∈ nonNeighborFinset G u)
    (heq : G.commonNeighborFinset u w = G.commonNeighborFinset u w') : w = w' := by
  by_contra hne
  obtain ⟨hcard, _, hnadj⟩ := commonNeighbors_isNonadjacentNeighborPair hG hw
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ G.commonNeighborFinset u w := by rw [hpair]; simp
  have hb : b ∈ G.commonNeighborFinset u w := by rw [hpair]; simp
  have ha' : a ∈ G.commonNeighborFinset u w' := heq ▸ ha
  have hb' : b ∈ G.commonNeighborFinset u w' := heq ▸ hb
  rw [SimpleGraph.mem_commonNeighborFinset] at ha hb ha' hb'
  have hnab : ¬ G.Adj a b := hnadj a (by rw [hpair]; simp) b (by rw [hpair]; simp) hab
  have hcard2 := hG.card_commonNeighborFinset_not_adj hab hnab
  have hwu := ((mem_nonNeighborFinset G).mp hw).1
  have hwu' := ((mem_nonNeighborFinset G).mp hw').1
  have h3 : 2 < (G.commonNeighborFinset a b).card := by
    rw [Finset.two_lt_card_iff]
    refine ⟨u, w, w', ?_, ?_, ?_, hwu.symm, hwu'.symm, hne⟩
    · rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨G.symm ha.1, G.symm hb.1⟩
    · rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨G.symm ha.2, G.symm hb.2⟩
    · rw [SimpleGraph.mem_commonNeighborFinset]
      exact ⟨G.symm ha'.2, G.symm hb'.2⟩
  omega

theorem exists_nonNeighbor_of_nonadjacentNeighborPair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {u : V} {s : Finset V} (hs : IsNonadjacentNeighborPair G u s) :
    ∃ w ∈ nonNeighborFinset G u, G.commonNeighborFinset u w = s := by
  obtain ⟨hcard, hsub, hnadj⟩ := hs
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have hua : G.Adj u a := G.mem_neighborFinset.mp (hsub (by simp))
  have hub : G.Adj u b := G.mem_neighborFinset.mp (hsub (by simp))
  have hnab : ¬ G.Adj a b := hnadj a (by simp) b (by simp) hab
  have hcard2 := hG.card_commonNeighborFinset_not_adj hab hnab
  have humem : u ∈ G.commonNeighborFinset a b := by
    rw [SimpleGraph.mem_commonNeighborFinset]
    exact ⟨G.symm hua, G.symm hub⟩
  have hcard1 : ((G.commonNeighborFinset a b).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem humem, hcard2]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
  have hwmem : w ∈ (G.commonNeighborFinset a b).erase u := by rw [hw]; simp
  rw [Finset.mem_erase, SimpleGraph.mem_commonNeighborFinset] at hwmem
  obtain ⟨hwu, haw, hbw⟩ := hwmem
  have hwM : w ∈ nonNeighborFinset G u :=
    mem_nonNeighbor_of_two_neighbors hG hua hub hab (G.symm haw) (G.symm hbw) hwu
  refine ⟨w, hwM, ?_⟩
  have hw' := (mem_nonNeighborFinset G).mp hwM
  have hcardw := hG.card_commonNeighborFinset_not_adj hw'.1.symm hw'.2
  have hsubset : ({a, b} : Finset V) ⊆ G.commonNeighborFinset u w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_commonNeighborFinset]
    rcases hx with rfl | rfl
    · exact ⟨hua, G.symm haw⟩
    · exact ⟨hub, G.symm hbw⟩
  exact (Finset.eq_of_subset_of_card_le hsubset (by rw [hcardw, Finset.card_pair hab])).symm

end Hanging

end Conway99
