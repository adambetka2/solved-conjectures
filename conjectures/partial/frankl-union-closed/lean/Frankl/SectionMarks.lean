module

public import Frankl.MarkedRows

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {D E K J : Finset (Finset α)} {p : List α}

theorem shatters_down (h : (𝓓 x D).Shatters A) : D.Shatters A := by
  intro T ht
  by_cases hx : x ∈ A
  · obtain ⟨B, hb, he⟩ := h (insert_subset hx ht)
    have hxb := (mem_inter.mp (he ▸ mem_insert_self _ _ : x ∈ A ∩ B)).2
    have hh : B ∈ D ∧ B.erase x ∈ D := by
      rcases Down.mem_compression.mp hb with hh | hh
      · exact hh
      · rw [insert_eq_of_mem hxb] at hh
        exact (hh.1 hh.2).elim
    by_cases hxt : x ∈ T
    · exact ⟨B, hh.1, he.trans (insert_eq_of_mem hxt)⟩
    exact ⟨B.erase x, hh.2, by rw [inter_erase, he, erase_insert hxt]⟩
  · obtain ⟨B, hb, he⟩ := h ht
    rcases Down.mem_compression.mp hb with hh | hh
    · exact ⟨B, hh.1, he⟩
    refine ⟨insert x B, hh.2, Eq.trans ?_ he⟩
    ext y
    simp only [mem_inter, mem_insert]
    by_cases hy : y = x
    · simp [hy, hx]
    tauto

theorem Squeeze.shatters (hd : Squeeze W D K) (hw : Frankl.ground D ⊆ W) (ha : A ∈ K) :
    D.Shatters A := by
  have hh : K.Shatters A :=
    mem_shatterer.mp (subset_shatterer (hd.strips.lower (hd.ground.trans hw)) ha)
  clear hw ha
  induction hd with
  | start => exact hh
  | step x _ ih => exact ih (shatters_down hh)

theorem reflect_shatters (h : (reflect W D).Shatters A) : D.Shatters A := by
  intro T ht
  obtain ⟨L, hl, he⟩ := h (sdiff_subset (s := A) (t := T))
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hl
  obtain ⟨R, hr, hs⟩ := h.exists_superset
  obtain ⟨C, -, rfl⟩ := mem_image.mp hr
  refine ⟨B, hb, ?_⟩
  ext i
  have hv := (congrArg (fun U : Finset α => i ∈ U) he).to_iff
  simp only [mem_inter, mem_sdiff] at hv ⊢
  have hw : i ∈ A → i ∈ W := fun hi => (mem_sdiff.mp (hs hi)).1
  have hy : i ∈ T → i ∈ A := fun hi => ht hi
  tauto

theorem reflect_sub (F : Finset (Finset α)) (W : Finset α) :
    ground (reflect W F) ⊆ W := by
  intro i hi
  obtain ⟨A, ha, hx⟩ := mem_ground.mp hi
  obtain ⟨B, -, rfl⟩ := mem_image.mp ha
  exact (mem_sdiff.mp hx).1

theorem EqualSections.action (s : EqualSections F G U) (W : Finset α) :
    ∀ A ∈ reflect W U, ∀ B ∈ reflect W G, A ∩ B ∈ reflect W U := by
  intro A ha B hb
  obtain ⟨L, hl, rfl⟩ := mem_image.mp ha
  obtain ⟨M, hm, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨L ∪ M, s.absorb _ hl _ hm, sdiff_union_distrib _ _ _⟩

theorem EqualSections.comparison (s : EqualSections F G U)
    (hi : x ∈ ground F) (hd : Squeeze W (reflect (ground F) G) K)
    (he : Squeeze B (reflect (ground F) U) J) :
    degree G x + (seenRows (reflect (ground F) G) (J \ K) x).card ≤
      degree U x + (seenRows (reflect (ground F) G) (K \ J) x).card := by
  have hc : InfClosed (↑(reflect (ground F) G) : Set (Finset α)) := by
    intro L hl M hm
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hl
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨A ∪ B, s.base ha hb, sdiff_union_distrib _ _ _⟩
  have hg : ∀ A ∈ G, A ⊆ ground F := fun _ h => mem_subset_ground (s.left h)
  have hu : ∀ A ∈ U, A ⊆ ground F := fun _ h => mem_subset_ground (s.right h)
  have hn := (reflect_card hg).trans (s.equal.trans (reflect_card hu).symm)
  have := hd.seen_gap he hc (s.action _) hn x
  have := reflect_degree hg hi
  have := reflect_degree hu hi
  have := s.equal
  omega

theorem seen_reflect (hi : x ∈ W) (ha : A ⊆ W) :
    Seen (reflect W G) x A ↔ ¬ Hits (G.filter fun B => x ∈ B) A := by
  constructor
  · rintro ⟨B, hb, hx, ht⟩ hh
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hb
    have hxl : x ∈ L := by_contra fun h => hx (mem_sdiff.mpr ⟨hi, h⟩)
    obtain ⟨i, hh⟩ := hh _ (mem_filter.mpr ⟨hl, hxl⟩)
    exact (mem_sdiff.mp (ht (mem_inter.mp hh).1)).2 (mem_inter.mp hh).2
  · intro hn
    unfold Hits at hn
    push Not at hn
    obtain ⟨B, hb, he⟩ := hn
    obtain ⟨hb, hx⟩ := mem_filter.mp hb
    refine ⟨W \ B, mem_image_of_mem (fun Y => W \ Y) hb, fun h => (mem_sdiff.mp h).2 hx, ?_⟩
    exact fun i hi => mem_sdiff.mpr ⟨ha hi, fun hh => notMem_empty i (he ▸ mem_inter.mpr ⟨hi, hh⟩)⟩

theorem EqualSections.shattered (s : EqualSections F G U) (hw : ground F ⊆ p.toFinset)
    (ha : A ∈ sweep p (reflect (ground F) G) \ sweep p (reflect (ground F) U)) :
    G.Shatters A ∧ Hits U A := by
  have he := sweep_exposed (s.action _) ha
  have hh := reflect_shatters ((sweep_squeeze _ _).shatters
      ((reflect_sub _ _).trans hw) (mem_sdiff.mp ha).1)
  refine ⟨hh, ?_⟩
  intro R hr
  by_contra hn
  obtain ⟨L, hl, ht⟩ := hh.exists_superset
  apply he
  refine mem_hull.mpr ⟨ground F \ R, mem_image_of_mem (fun Y => ground F \ Y) hr, ?_⟩
  exact fun i hi => mem_sdiff.mpr ⟨mem_subset_ground (s.left hl) (ht hi),
    fun hh => hn ⟨i, mem_inter.mpr ⟨hi, hh⟩⟩⟩

theorem EqualSections.opposite (s : EqualSections F G U) (hw : ground F ⊆ p.toFinset)
    (hi : x ∈ ground G) (hg : degree U x < degree G x) :
    let K := sweep p (reflect (ground F) G)
    let J := sweep p (reflect (ground F) U)
    (∃ A ∈ K \ J, G.Shatters A ∧ Hits U A ∧ ¬ Hits (G.filter fun B => x ∈ B) A) ∧
    (∃ A ∈ J \ K, U.Shatters A ∧ ¬ Hits U A ∧ Hits (G.filter fun B => x ∈ B) A) := by
  let D := reflect (ground F) G
  let E := reflect (ground F) U
  let K := sweep p D
  let J := sweep p E
  have he : K.card = J.card := by
    have hg : ∀ A ∈ G, A ⊆ ground F := fun _ h => mem_subset_ground (s.left h)
    have hu : ∀ A ∈ U, A ⊆ ground F := fun _ h => mem_subset_ground (s.right h)
    exact (sweep_squeeze _ _).card.trans <| (reflect_card hg).trans <|
      s.equal.trans ((reflect_card hu).symm.trans (sweep_squeeze _ _).card.symm)
  have hn : (K \ J).card = (J \ K).card := by
    have h₁ := card_sdiff_add_card_inter K J
    have h₂ := card_sdiff_add_card_inter J K
    rw [inter_comm] at h₂
    omega
  have hif := ground_mono s.left hi
  have hlt : (seenRows D (J \ K) x).card < (seenRows D (K \ J) x).card := by
    have hh := s.comparison hif (sweep_squeeze p _) (sweep_squeeze p _)
    change degree G x + (seenRows D (J \ K) x).card ≤
      degree U x + (seenRows D (K \ J) x).card at hh
    omega
  constructor
  · obtain ⟨A, ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
    obtain ⟨ha, hx⟩ := mem_seenRows.mp ha
    obtain ⟨ht, hh⟩ := s.shattered hw ha
    obtain ⟨R, hr, hR⟩ := ht.exists_superset
    exact ⟨A, ha, ht, hh, (seen_reflect hif (hR.trans (mem_subset_ground (s.left hr)))).mp hx⟩
  · have hs : (seenRows D (K \ J) x).card ≤ (K \ J).card := by
      exact card_le_card fun _ h => (mem_seenRows.mp h).1
    have hb : ¬ (J \ K) ⊆ seenRows D (J \ K) x := fun hh =>
      hlt.not_ge (hs.trans (hn.le.trans (card_le_card hh)))
    obtain ⟨A, ha, hx⟩ := not_subset.mp hb
    have ht := reflect_shatters ((sweep_squeeze _ _).shatters
      ((reflect_sub _ _).trans hw) (mem_sdiff.mp ha).1)
    obtain ⟨L, hl, hL⟩ := ht.exists_superset
    have hsg := hL.trans (mem_subset_ground (s.right hl))
    obtain ⟨M, hm, he⟩ := ht (empty_subset _)
    refine ⟨A, ha, ht, fun hh => (not_nonempty_iff_eq_empty.mpr he) (hh M hm), ?_⟩
    by_contra hn
    exact hx (mem_seenRows.mpr ⟨ha, (seen_reflect hif hsg).mpr hn⟩)

end Frankl
