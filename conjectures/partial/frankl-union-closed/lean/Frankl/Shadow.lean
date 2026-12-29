module

public import Frankl.Squeeze

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

theorem Squeeze.map (h : Squeeze W F G) :
    ∃ f : Finset α → Finset α, F.image f = G ∧
      (∀ A ∈ F, f A ⊆ A ∧ A \ W ⊆ f A) ∧
      (∀ R, (∀ A ∈ F, A ∩ R ∈ F) → ∀ A ∈ F, f A ⊆ R → A ⊆ R) := by
  induction h with
  | start F =>
    exact ⟨id, image_id, by simp, fun _ _ _ _ h => h⟩
  | @step W F G x h ih =>
    obtain ⟨f, he, hs, hr⟩ := ih
    have hg : ∀ A ∈ F, f A ∈ G := fun A ha => he ▸ mem_image_of_mem f ha
    refine ⟨dropBit G x ∘ f, by rw [← image_image, he, dropBit_image], ?_, ?_⟩
    · intro A ha
      refine ⟨(dropBit_sub _ _ _).trans (hs _ ha).1, ?_⟩
      intro y hy
      obtain ⟨hya, hnot⟩ := mem_sdiff.mp hy
      rw [mem_insert, not_or] at hnot
      have hyf := (hs A ha).2 (mem_sdiff.mpr ⟨hya, hnot.2⟩)
      simp only [Function.comp_apply, dropBit]
      split
      · exact hyf
      · exact mem_erase.mpr ⟨hnot.1, hyf⟩
    · intro R ht A ha hh
      have hp : F ⊼ {R} ⊆ F := by
        intro L hl
        obtain ⟨M, hm, N, hn, rfl⟩ := mem_infs.mp hl
        rw [mem_singleton] at hn
        subst N
        exact ht _ hm
      have htg : ∀ L ∈ G, L ∩ R ∈ G := fun L hl =>
        h.preserve hp (inf_mem_infs hl (mem_singleton_self R))
      exact hr _ ht _ ha ((dropBit_respects (hg A ha) htg).mp hh)

theorem Squeeze.ground (h : Squeeze W F G) : Frankl.ground G ⊆ Frankl.ground F := by
  obtain ⟨f, rfl, hs, -⟩ := h.map
  intro x hx
  obtain ⟨B, hb, hxb⟩ := mem_ground.mp hx
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
  exact mem_ground.mpr ⟨A, ha, (hs A ha).1 hxb⟩

theorem Squeeze.mean (h : Squeeze W F G) (hd : Disjoint W R) :
    meanSize G R = meanSize F R := by
  obtain ⟨f, he, hs, -⟩ := h.map
  have hi := card_image_iff.mp (he ▸ h.card : (F.image f).card = F.card)
  rw [meanSize, meanSize, h.card, ← he, sum_image hi]
  congr 1
  apply sum_congr rfl
  intro A ha
  have eq : f A ∩ R = A ∩ R := by
    refine Subset.antisymm (inter_subset_inter (hs A ha).1 Subset.rfl) ?_
    intro x hx
    obtain ⟨hxa, hxr⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(hs A ha).2 (mem_sdiff.mpr
      ⟨hxa, fun h => disjoint_left.mp hd h hxr⟩), hxr⟩
  rw [eq]

theorem Strips.remove (h : Strips F W) (ha : A ∈ F) (hr : R ⊆ W) : A \ R ∈ F := by
  induction R using Finset.induction with
  | empty => simpa
  | insert x R _ ih =>
    obtain ⟨hx, hR⟩ := insert_subset_iff.mp hr
    rw [sdiff_insert]
    exact h _ hx _ (ih hR)

theorem Strips.lower (h : Strips F W) (hg : ground F ⊆ W) :
    IsLowerSet (↑F : Set (Finset α)) := by
  intro A B hba ha
  have ht := h.remove ha ((sdiff_subset (s := A) (t := B)).trans <|
    (mem_subset_ground ha).trans hg)
  rwa [Finset.sdiff_sdiff_eq_self hba] at ht

theorem shadow_projection (F G : Finset (Finset α)) (hf : ground F ⊆ W) (hg : ground G ⊆ W) :
    (hull F).card * G.card ≤ 2 ^ W.card * (F ⊼ G).card := by
  obtain ⟨K, hk⟩ := squeeze_exists G W
  have hkw := hk.ground.trans hg
  have hl := hk.strips.lower hkw
  have hh : ∀ A ∈ hull F, A ⊆ W := by
    intro A ha
    obtain ⟨B, hb, hab⟩ := mem_hull.mp ha
    exact hab.trans ((mem_subset_ground hb).trans hf)
  have he := (hull_lower F).le_card_inter_finset' hl hh
    (fun _ ha => (mem_subset_ground ha).trans hkw)
  have hs : hull F ∩ K ⊆ K ⊼ F := by
    intro A ha
    obtain ⟨hf', hk'⟩ := mem_inter.mp ha
    obtain ⟨B, hb, hab⟩ := mem_hull.mp hf'
    exact mem_infs.mpr ⟨A, hk', B, hb, inter_eq_left.mpr hab⟩
  rw [hk.card] at he
  rw [infs_comm]
  exact he.trans <| Nat.mul_le_mul_left _ ((card_le_card hs).trans (hk.contract F))

end Frankl
