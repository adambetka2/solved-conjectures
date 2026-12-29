module

public import Frankl.EqualSections
public import Frankl.BlockSize

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

theorem Blocks.extend (h : Blocks T) (hn : A.Nonempty) (hd : Disjoint A (ground T)) :
    Blocks (insert A T) := by
  constructor
  · intro B hb
    rcases mem_insert.mp hb with rfl | hb
    · exact hn
    · exact h.inhabited _ hb
  · rw [coe_insert]
    exact h.separate.insert fun B hb _ => hd.mono_right (mem_subset_ground hb)

theorem MinimalTight.intersects (h : MinimalTight F) (s : EqualSections F G U)
    (ha : A ∈ U) : ¬ Disjoint A (ground G) := by
  intro hd
  have he := s.equal
  have ht := s.total
  have hno : A ∉ G := fun hg => disjoint_left.mp s.disjoint hg ha
  have hs : ∀ i, 2 * degree G i ≤ G.card := by
    intro i
    have := h.small i
    have := s.counts i
    have heq := s.translate_degree ha hd i
    by_cases hi : i ∈ A
    · have hng : i ∉ ground G := fun ht => disjoint_left.mp hd hi ht
      rw [← degree_pos] at hng
      omega
    · rw [ite_eq_right hi] at heq
      omega
  obtain ⟨h0, hh, T, htg, hT, hu, hc⟩ :=
    h.smaller _ (s.small h.nonempty).1 ⟨(s.used h.nonempty).1, s.base, hs⟩
  have hn : A.Nonempty := ne_empty_iff_nonempty.mp fun he => hno (he ▸ h0)
  have heq : ground F = A ∪ ground G := by
    ext i
    rw [← degree_pos, mem_union, ← degree_pos]
    have := s.counts i
    have hp := card_pos.mpr (s.used h.nonempty).1
    have hh := s.translate_degree ha hd i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi] at hh
      exact iff_of_true (by omega) (.inl hi)
    · rw [ite_eq_right hi] at hh
      simp only [hi, false_or]
      omega
  apply h.defect
  refine ⟨s.left h0, ?_, insert A T, insert_subset (s.right ha) (htg.trans s.left),
    hT.extend hn (by rwa [hu]), ?_, ?_⟩
  · intro i hi
    have hsum := s.counts i
    have hb := s.translate_degree ha hd i
    rw [heq] at hi
    by_cases hm : i ∈ A
    · have hng : i ∉ ground G := fun ht => disjoint_left.mp hd hm ht
      rw [← degree_pos] at hng
      rw [ite_eq_left hm] at hb
      omega
    · have := hh i ((mem_union.mp hi).resolve_left hm)
      rw [ite_eq_right hm] at hb
      omega
  · rw [heq, ← hu]
    simp [ground]
  · have hnt : A ∉ T := fun ha => hno (htg ha)
    rw [card_insert_of_notMem hnt, pow_succ, ← hc]
    omega

theorem MinimalTight.variation (h : MinimalTight F) (s : EqualSections F G U)
    (hw : ground G ⊆ W) (hp : ∀ i ∈ W, 2 * degree U i ≤ U.card) :
    ¬ ∃ R, ∀ A ∈ U, A \ W = R := by
  rintro ⟨R, hr⟩
  have hi : Set.InjOn (fun A => A ∩ W) (↑U : Set (Finset α)) := by
    intro A ha B hb he
    have he' := (hr A ha).trans (hr B hb).symm
    ext i
    have hx := (congrArg (fun X : Finset α => i ∈ X) he).to_iff
    have hy := (congrArg (fun X : Finset α => i ∈ X) he').to_iff
    simp only [mem_sdiff, mem_inter] at hx hy
    tauto
  have hc : (traces U W).card = U.card := card_image_of_injOn hi
  have ht : Tight (traces U W) := by
    refine ⟨(s.used h.nonempty).2.image _, traces_closed s.upper _, ?_⟩
    intro i
    rw [hc]
    by_cases hh : i ∈ W
    · rw [degree, traces, filter_image, card_image_of_injOn (hi.mono (filter_subset _ _))]
      simpa only [degree, mem_inter, hh, and_true] using hp i hh
    · have hn : i ∉ ground (traces U W) := by rw [traces_ground]; simp [hh]
      rw [← degree_pos] at hn
      omega
  have he := (h.smaller _ (hc ▸ (s.small h.nonempty).2) ht).1
  obtain ⟨A, ha, he⟩ := mem_image.mp he
  exact h.intersects s ha (disjoint_left.mpr fun i hi ho =>
    notMem_empty i (he ▸ mem_inter.mpr ⟨hi, hw ho⟩))

end Frankl
