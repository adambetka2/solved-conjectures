module

public import Frankl.WholeWords

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

theorem pair_off (hd : D ⊆ F) (hc : F.card ≤ 2 * D.card) :
    ∃ s, Exchange.Flip F s ∧ ∀ x ∈ F, x ∉ D → s x ∈ D := by
  let L := F \ D
  have hh : L.card ≤ D.card := by
    rw [show L = F \ D from rfl, card_sdiff_of_subset hd]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥L) (β := ↥D)
    (by simpa only [Fintype.card_coe] using hh)
  let f (x : Finset α) := if hx : x ∈ L then (e ⟨x,hx⟩).val else x
  have hf (x) (hx : x ∈ L) : f x ∈ D := by simp [f,hx]
  have hi : Set.InjOn f ↑L := by
    intro x hx y hy he
    simp only [f,dite_eq_left (show x ∈ L from hx),dite_eq_left (show y ∈ L from hy)] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  let s (x : Finset α) := if x ∈ L then f x else if x ∈ L.image f then
    Function.invFunOn f ↑L x else x
  have he (x) (hx : x ∈ L) : s x = f x := ite_eq_left hx
  have hr (x) (hx : x ∈ L) : s (f x) = x := by
    have hn : f x ∉ L := fun ht => (mem_sdiff.mp ht).2 (hf x hx)
    simp only [s,ite_eq_right hn,ite_eq_left (mem_image_of_mem f hx)]
    exact hi.leftInvOn_invFunOn hx
  refine ⟨s,?_,fun x hx hn => by
    have ha : x ∈ L := mem_sdiff.mpr ⟨hx,hn⟩
    rw [he x ha]
    exact hf _ ha⟩
  intro x hx
  by_cases ha : x ∈ L
  · rw [he _ ha]
    exact ⟨hd (hf x ha), hr x ha⟩
  by_cases hb : x ∈ L.image f
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [hr _ hy, he _ hy]
    exact ⟨(mem_sdiff.mp hy).1,rfl⟩
  · have hx' : s x = x := by simp only [s,ite_eq_right ha,ite_eq_right hb]
    rw [hx',hx']
    exact ⟨hx,rfl⟩

theorem Matching.code (h : Matching F G) : Code F G := by
  obtain ⟨D,hd,hc,f,hi,hf⟩ := h
  obtain ⟨s,hs,hh⟩ := pair_off hd hc
  let b (x : Finset α) := decide (x ∉ D)
  let p (x : Finset α) := if b x then s x else x
  have hp (x) (hx : x ∈ F) : p x ∈ D := by
    by_cases h : x ∈ D
    · simp [p,b,h]
    · simpa [p,b,h] using hh x hx h
  refine ⟨s, fun x => (f (p x),b x),hs,?_,fun A ha => hf _ (hp A ha)⟩
  intro x hx y hy he
  have h1 := hi (hp _ hx) (hp _ hy) (congrArg Prod.fst he)
  have h2 : b x = b y := congrArg Prod.snd he
  unfold p at h1
  rw [h2] at h1
  split at h1
  · exact (hs x hx).2.symm.trans ((congrArg s h1).trans (hs y hy).2)
  · exact h1

end Whole

end Frankl
