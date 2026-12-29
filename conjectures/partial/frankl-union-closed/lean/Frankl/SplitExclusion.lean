module

public import Frankl.LogCurvature

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

theorem sups_left (G H D : Finset (Finset α)) : G ⊻ (H ∪ D) = (G ⊻ H) ∪ (G ⊻ D) := by
  ext A
  constructor
  · intro ha
    obtain ⟨B, hb, C, hc, he⟩ := mem_sups.mp ha
    rcases mem_union.mp hc with hh | hd
    · exact mem_union_left _ (mem_sups.mpr ⟨B, hb, C, hh, he⟩)
    · exact mem_union_right _ (mem_sups.mpr ⟨B, hb, C, hd, he⟩)
  · exact fun ha => (union_subset (sups_subset (Subset.rfl : G ⊆ G) (subset_union_left (s₁ := H) (s₂ := D)))
      (sups_subset (Subset.rfl : G ⊆ G) subset_union_right)) ha

theorem Pieces.curvature (h : Pieces D G H) (hd : D ∈ blocks F)
    (hs : H.card < G.card) (hu : G ⊻ H ⊆ H) :
    form F (replace D G H) (replace D G H) < 0 := by
  obtain ⟨-, hg, hgc⟩ := mem_blocks.mp h.left
  obtain ⟨-, hh, hhc⟩ := mem_blocks.mp h.right
  have ha : H ⊻ D = H := by
    rw [← h.cover, sups_left, sups_id hhc, sups_comm H G, union_eq_right.mpr hu]
  have hb : (G ⊻ D).card = G.card + (G ⊻ H).card := by
    rw [← h.cover, sups_left, sups_id hgc]
    exact card_union_of_disjoint (h.disjoint.mono_right hu)
  rw [h.quadratic hd]
  refine mul_neg_of_pos_of_neg (by norm_num) ?_
  unfold kernel
  rw [hb, ha, ← h.add, Nat.cast_add, Nat.cast_add]
  exact log_curvature (Nat.cast_pos.mpr <| card_pos.mpr hh) (Nat.cast_lt.mpr hs)
    (Nat.cast_pos.mpr <| card_pos.mpr <| sups_nonempty.mpr ⟨hg, hh⟩)

theorem Minimum.split_strict (hw : Minimum F w) (hd : D ∈ blocks F) (hp : 0 < w D)
    (h : Pieces D G H) (hs : H.card < G.card) (hu : G ⊻ H ⊆ H) :
    potential F w D < potential F w G + potential F w H := by
  have hh := hw.strict (h.feasible hd hw.cover hp) (h.curvature hd hs hu)
  rwa [h.value hd, sub_pos] at hh

theorem Pieces.reverse (h : Pieces D G H) (hd : D ∈ blocks F) (hw : Represents F w)
    (hg : 0 < w G) (hh : 0 < w H) : Admissible F w (-replace D G H) := by
  have hne : G ≠ H := by
    intro he
    obtain ⟨A, ha⟩ := (mem_blocks.mp h.left).2.1
    exact disjoint_left.mp h.disjoint ha (he ▸ ha)
  refine ⟨min (w G) (w H), lt_min hg hh, fun t ht he => cover_of_loads ?_ ?_ ?_⟩
  · intro E
    have hn : 0 ≤ w E := hw.1.1 _
    have ha : 0 ≤ atom D E := by unfold atom; split <;> norm_num
    change 0 ≤ w E + t * -(atom G E + atom H E - atom D E)
    obtain ⟨hl, hr⟩ := le_min_iff.mp he
    by_cases h' : E = G
    · subst E
      simp only [atom, ite_true, ite_eq_right hne, add_zero] at *
      nlinarith
    by_cases h'' : E = H
    · subst E
      simp only [atom, ite_true, ite_eq_right hne.symm, zero_add] at *
      nlinarith
    simp only [atom, ite_eq_right h', ite_eq_right h'', add_zero] at *
    nlinarith
  · intro E he
    have hl : E ≠ G := fun h' => he (h'.symm ▸ lift_block hd h.left)
    have hr : E ≠ H := fun h' => he (h'.symm ▸ lift_block hd h.right)
    have h' : E ≠ D := fun heq => he (heq.symm ▸ hd)
    simp only [replace, atom, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ite_eq_right hl, ite_eq_right hr, ite_eq_right h', add_zero,
      sub_zero, neg_zero, mul_zero]
    exact hw.1.2 E
  · intro A ha
    rw [smul_neg, ← neg_smul, load_add, load_smul, h.loads hd, hw.2 _ ha]
    ring

theorem Minimum.exclusion (hw : Minimum F w) (hd : D ∈ blocks F) (hp : 0 < w D)
    (h : Pieces D G H) (hs : H.card < G.card) (hu : G ⊻ H ⊆ H) :
    w G = 0 ∨ w H = 0 := by
  by_contra! hn
  have hg := lt_of_le_of_ne (show 0 ≤ w G from hw.cover.1.1 G) hn.1.symm
  have hh := lt_of_le_of_ne (show 0 ≤ w H from hw.cover.1.1 H) hn.2.symm
  have h₁ := hw.first (h.reverse hd hw.cover hg hh)
  have h₂ := hw.strict (h.feasible hd hw.cover hp) (h.curvature hd hs hu)
  rw [← neg_one_smul ℝ (replace D G H), form_smul] at h₁
  linarith

end Mixture

end Frankl
