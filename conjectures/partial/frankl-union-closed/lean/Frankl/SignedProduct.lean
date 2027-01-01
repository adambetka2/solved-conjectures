module

public import Frankl.SignedCover

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


variable {β : Type u} [DecidableEq β] {H K S W R : Finset (Finset β)}

theorem limit_product (hn : F.Nonempty) (hf : F ⊻ G ⊆ C) (hh : H ⊻ K ⊆ R)
    (hu : ∀ A ∈ U, ∀ X ∈ F ⊻ G, A ⊆ X → X ∈ V)
    (hs : ∀ A ∈ S, ∀ X ∈ H ⊻ K, ground H \ A ⊆ X → X ∈ W) :
    Limits (tensor F H) (tensor G K) (tensor U S) (tensor V R ∪ tensor C W) := by
  intro A ha X hx he
  rw [Phase.tensor_sups] at hx
  obtain ⟨B,hb,D,hd,rfl⟩ := mem_tensor.mp ha
  obtain ⟨Y,hy,Z,hz,rfl⟩ := mem_tensor.mp hx
  rcases he with he | he
  · have hb' : B ⊆ Y := fun i hi => inl_mem_disjSum.mp (he (inl_mem_disjSum.mpr hi))
    exact mem_union_left _ (mem_tensor.mpr ⟨Y,hu B hb Y hy hb',Z,hh hz,rfl⟩)
  · have hd' : ground H \ D ⊆ Z := by
      intro i hi
      obtain ⟨Q,hq,hqi⟩ := mem_ground.mp (mem_sdiff.mp hi).1
      obtain ⟨P,hp⟩ := hn
      have hh := subset_top (mem_tensor.mpr ⟨P,hp,Q,hq,rfl⟩ : P.disjSum Q ∈ tensor F H)
        (inr_mem_disjSum.mpr hqi)
      exact inr_mem_disjSum.mp (he (mem_sdiff.mpr ⟨hh,
        fun hi' => (mem_sdiff.mp hi).2 (inr_mem_disjSum.mp hi')⟩))
    exact mem_union_right _ (mem_tensor.mpr ⟨Y,hf hy,Z,hs D hd Z hz hd',rfl⟩)

theorem limit_blocks (hn : F.Nonempty) (hf : F ⊻ G ⊆ C) (hh : H ⊻ K ⊆ R)
    (hu : ∀ A ∈ U, ∀ X ∈ F ⊻ G, A ⊆ X → X ∈ V)
    (hs : ∀ A ∈ S, ∀ X ∈ H ⊻ K, ground H \ A ⊆ X → X ∈ W) (n : ℕ) :
    Limits (tensor F (copies H n)) (tensor G (copies K n)) (tensor U (copies S n))
      (tensor V (copies R n) ∪ tensor C (copies W n)) := by
  apply limit_product hn hf ((Phase.power_sups H K _).trans (copies_subset hh _)) hu
  intro A ha X hx he
  obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (Phase.power_sups H K n hx)
  rw [copies_ground] at he
  refine mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr fun i => hs _
    (Fintype.mem_piFinset.mp ha' i) _ (Fintype.mem_piFinset.mp hb i) ?_, rfl⟩
  exact fun x hx => mem_flatten.mp (he (mem_sdiff.mpr
    ⟨mem_product.mpr ⟨mem_univ i,(mem_sdiff.mp hx).1⟩,
      fun h => (mem_sdiff.mp hx).2 (mem_flatten.mp h)⟩))

end Frankl
