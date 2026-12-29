module

public import Frankl.ProjectionBound

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

def dropBit (F : Finset (Finset α)) (x : α) (A : Finset α) :=
  if A.erase x ∈ F then A else A.erase x

theorem dropBit_mem (ha : A ∈ F) (x : α) : dropBit F x A ∈ 𝓓 x F := by
  unfold dropBit
  split
  · exact Down.mem_compression.mpr (.inl ⟨ha, by assumption⟩)
  · exact Down.erase_mem_compression ha

theorem dropBit_image (F : Finset (Finset α)) (x : α) :
    F.image (dropBit F x) = 𝓓 x F := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => dropBit_mem h _) ?_
  intro A ha
  rcases Down.mem_compression.mp ha with h | h
  · exact mem_image.mpr ⟨A, h.1, ite_eq_left h.2⟩
  · have hx : x ∉ A := insert_ne_self.mp (ne_of_mem_of_not_mem h.2 h.1)
    exact mem_image.mpr ⟨insert x A, h.2, by simp [dropBit, erase_insert hx, h.1]⟩

theorem dropBit_sub (F : Finset (Finset α)) (x : α) (A : Finset α) : dropBit F x A ⊆ A := by
  unfold dropBit
  split
  · exact Subset.rfl
  · exact erase_subset _ _

theorem dropBit_respects (ha : A ∈ F) (hs : ∀ L ∈ F, L ∩ R ∈ F) :
    dropBit F x A ⊆ R ↔ A ⊆ R := by
  refine ⟨?_, fun h => (dropBit_sub _ _ _).trans h⟩
  unfold dropBit
  split
  · exact id
  · rename_i hn
    intro he y hy
    by_cases h : y = x
    · subst y
      by_contra hx
      have hh : A ∩ R = A.erase x := by
        ext t
        rw [mem_inter, mem_erase]
        exact ⟨fun h => ⟨ne_of_mem_of_not_mem h.2 hx, h.1⟩,
          fun h => ⟨h.2, he (mem_erase.mpr h)⟩⟩
      exact hn (hh ▸ hs A ha)
    · exact he (mem_erase.mpr ⟨h, hy⟩)

theorem compression_mono (h : F ⊆ G) (x : α) : 𝓓 x F ⊆ 𝓓 x G := by
  intro A ha
  rcases Down.mem_compression.mp ha with h' | h'
  · exact Down.mem_compression.mpr (.inl ⟨h h'.1, h h'.2⟩)
  · have hx := insert_ne_self.mp (ne_of_mem_of_not_mem h'.2 h'.1)
    simpa only [erase_insert hx] using
      (Down.erase_mem_compression (a := x) (h h'.2))

theorem compression_meet (ha : A ∈ 𝓓 x F) (hb : B ∈ G) :
    A ∩ B ∈ 𝓓 x (F ⊼ G) := by
  rcases Down.mem_compression.mp ha with h | h
  · refine Down.mem_compression.mpr (.inl ⟨inf_mem_infs h.1 hb, ?_⟩)
    rw [← erase_inter]
    exact inf_mem_infs h.2 hb
  · have hx := insert_ne_self.mp (ne_of_mem_of_not_mem h.2 h.1)
    have ht : insert x A ∩ B ∈ F ⊼ G := inf_mem_infs h.2 hb
    simpa only [← erase_inter, erase_insert hx] using
      (Down.erase_mem_compression (a := x) ht)

theorem compression_infs (F G : Finset (Finset α)) (x : α) :
    (𝓓 x F) ⊼ G ⊆ 𝓓 x (F ⊼ G) := by
  intro A ha
  obtain ⟨B, hb, C, hc, rfl⟩ := mem_infs.mp ha
  exact compression_meet hb hc

theorem compression_closed (hc : InfClosed (↑F : Set (Finset α))) (x : α) :
    InfClosed (↑(𝓓 x F) : Set (Finset α)) := by
  have hh : F ⊼ F ⊆ F := by
    intro D hd
    obtain ⟨A, ha, B, hb, rfl⟩ := mem_infs.mp hd
    exact hc ha hb
  have hh' : F ⊼ (𝓓 x F) ⊆ 𝓓 x F := by
    rw [infs_comm]
    exact (compression_infs _ _ _).trans (compression_mono hh _)
  have he := (compression_infs F (𝓓 x F) x).trans (compression_mono hh' x)
  rw [Down.compression_idem] at he
  intro A ha B hb
  exact he (inf_mem_infs ha hb)

def Strips (F : Finset (Finset α)) (W : Finset α) : Prop :=
  ∀ x ∈ W, ∀ A ∈ F, A.erase x ∈ F

theorem Strips.step (h : Strips F W) (x : α) : Strips (𝓓 x F) (insert x W) := by
  intro y hy A ha
  rcases mem_insert.mp hy with rfl | hy
  · exact Down.erase_mem_compression_of_mem_compression ha
  have sub : ∀ B ∈ F, B ∩ ((ground F).erase y) ∈ F := by
    intro B hb
    rw [inter_erase, inter_eq_left.mpr (mem_subset_ground hb)]
    exact h _ hy _ hb
  have ht : F ⊼ {(ground F).erase y} ⊆ F := by
    intro C hc
    obtain ⟨B, hb, R, hR, rfl⟩ := mem_infs.mp hc
    rw [mem_singleton] at hR
    subst R
    exact sub _ hb
  have hA : A ⊆ ground F := by
    rw [← dropBit_image] at ha
    obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
    exact (dropBit_sub _ _ _).trans (mem_subset_ground hb)
  have hr := compression_mono ht x (compression_meet ha (mem_singleton_self _))
  rwa [inter_erase, inter_eq_left.mpr hA] at hr

inductive Squeeze : Finset α → Finset (Finset α) → Finset (Finset α) → Prop
  | start (F : Finset (Finset α)) : Squeeze ∅ F F
  | step {W : Finset α} {F G : Finset (Finset α)} (x : α) (h : Squeeze W F G) : Squeeze (insert x W) F (𝓓 x G)

theorem squeeze_exists (F : Finset (Finset α)) (W : Finset α) : ∃ G, Squeeze W F G := by
  induction W using Finset.induction with
  | empty => exact ⟨F, .start F⟩
  | insert x W _ ih =>
    obtain ⟨G, h⟩ := ih
    exact ⟨_, .step x h⟩

theorem Squeeze.strips (h : Squeeze W F G) : Strips G W := by
  induction h with
  | start => simp [Strips]
  | step x _ ih => exact ih.step x

theorem Squeeze.card (h : Squeeze W F G) : G.card = F.card := by
  induction h with
  | start => rfl
  | step _ _ ih => rw [Down.card_compression, ih]

theorem Squeeze.closed (h : Squeeze W F G) (hc : InfClosed (↑F : Set (Finset α))) :
    InfClosed (↑G : Set (Finset α)) := by
  induction h with
  | start => exact hc
  | step _ _ ih => exact compression_closed (ih hc) _

theorem Squeeze.contract (h : Squeeze W F G) (U : Finset (Finset α)) :
    (G ⊼ U).card ≤ (F ⊼ U).card := by
  induction h with
  | start => exact le_rfl
  | step x _ ih =>
    exact (card_le_card (compression_infs _ U x)).trans (by rw [Down.card_compression]; exact ih)

theorem Squeeze.preserve (h : Squeeze W F G) (hs : F ⊼ U ⊆ F) : G ⊼ U ⊆ G := by
  induction h with
  | start => exact hs
  | step x _ ih => exact (compression_infs _ U x).trans (compression_mono (ih hs) _)

end Frankl
