module

public import Frankl.SharedBit

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

theorem copies_subset (h : U ⊆ F) (n : ℕ) : copies U n ⊆ copies F n := by
  intro X hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨a, Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp ha i), rfl⟩

omit [DecidableEq α] in
theorem Retaining.capacity (h : Retaining F C k) (hu : U ⊆ F)
    (hv : ∀ A ∈ U, ∀ X ∈ C, A ⊆ X → X ∈ V) : U.card ≤ V.card * k := by
  obtain ⟨e, he⟩ := h
  let f : ↥U → ↥F := fun a => ⟨a.val, hu a.property⟩
  let g : ↥U → ↥V × Fin k := fun a =>
    (⟨(e (f a)).1.val, hv a.val a.property _ (e (f a)).1.property (he (f a))⟩, (e (f a)).2)
  have hi : Function.Injective g := by
    intro a b hab
    have hh : e (f a) = e (f b) := Prod.ext
      (Subtype.ext (congrArg (fun z => z.1.val) hab)) (congrArg (fun z : ↥V × Fin k => z.2) hab)
    exact Subtype.ext (congrArg (fun y : ↥F => y.val) (e.injective hh))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective g hi

theorem Retaining.power_capacity (h : Retaining (copies F n)
    (copies F n ⊻ copies G n) k) (hu : U ⊆ F)
    (hv : ∀ A ∈ U, ∀ X ∈ F ⊻ G, A ⊆ X → X ∈ V) :
    (copies U n).card ≤ (copies V n).card * k := by
  apply h.capacity (copies_subset hu n)
  intro A ha X hx has
  obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b, hb, rfl⟩ := mem_image.mp (Phase.power_sups F G n hx)
  refine mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩
  have hua := Fintype.mem_piFinset.mp ha' i
  have hub := Fintype.mem_piFinset.mp hb i
  exact hv (a i) hua (b i) hub
    fun x hx => mem_flatten.mp (has (mem_flatten.mpr hx))

end Frankl
