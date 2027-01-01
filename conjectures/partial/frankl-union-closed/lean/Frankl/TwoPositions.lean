module

public import Frankl.BitExchange

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

namespace Exchange

theorem two_positions {s : Finset α → Finset α} (hf : Flip F s) (h : Code F G s 2)
    (hu : U ⊆ F) (hv : U ⊻ G ⊆ V) (hc : F ⊻ G ⊆ C) :
    U.card ^ 2 ≤ 2 * V.card * C.card := by
  obtain ⟨e, he, hj⟩ := h
  let a (p : Finset α × Finset α) (i : Fin 2) := if i = 0 then p.1 else s p.2
  have ha (p) (hp : p ∈ U ×ˢ U) : a p ∈ words F 2 := by
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    exact Fintype.mem_piFinset.mpr fun i => by
      unfold a
      split
      · exact hu hx
      · exact (hf _ (hu hy)).1
  let f (p : Finset α × Finset α) :=
    ((e (a p)).2, ((e (a p)).1 0, (e (a p)).1 1))
  let D := ({false} : Finset Bool) ×ˢ (V ×ˢ C)
  let E := ({true} : Finset Bool) ×ˢ (C ×ˢ V)
  have hm : Set.MapsTo f ↑(U ×ˢ U) ↑(D ∪ E) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨B,hb,h0⟩ := hj _ (ha _ hp) 0
    obtain ⟨R,hr,h1⟩ := hj _ (ha _ hp) 1
    change (e _).1 0 = orient s _ _ 0 ∪ B at h0
    change (e _).1 1 = orient s _ _ 1 ∪ R at h1
    simp only [f, h0, h1, D, E, mem_coe, mem_union, mem_product, mem_singleton]
    cases ht : (e (a (x,y))).2 with
    | false =>
      simp only [orient, a, Bool.false_eq_true, ite_false, ite_true, one_ne_zero]
      exact .inl ⟨trivial, hv (mem_sups.mpr ⟨x,hx,B,hb,rfl⟩),
        hc (mem_sups.mpr ⟨s y,(hf _ (hu hy)).1,R,hr,rfl⟩)⟩
    | true =>
      simp only [orient, a, ite_true, one_ne_zero, ite_false, (hf _ (hu hy)).2]
      exact .inr ⟨trivial, hc (mem_sups.mpr ⟨s x,(hf _ (hu hx)).1,B,hb,rfl⟩),
        hv (mem_sups.mpr ⟨y,hy,R,hr,rfl⟩)⟩
  have hi : Set.InjOn f ↑(U ×ˢ U) := by
    intro p hp z hz hh
    have hu' : e (a p) = e (a z) := by
      refine Prod.ext (funext fun i => ?_) (congrArg Prod.fst hh)
      fin_cases i
      · exact congrArg (fun w => w.2.1) hh
      · exact congrArg (fun w => w.2.2) hh
    have hh' := he (ha p hp) (ha z hz) hu'
    have h2 : s p.2 = s z.2 := by simpa [a] using congrFun hh' 1
    exact Prod.ext (congrFun hh' 0) ((hf _ (hu (mem_product.mp hp).2)).2.symm.trans
      ((congrArg s h2).trans (hf _ (hu (mem_product.mp hz).2)).2))
  have hl := (card_le_card_of_injOn f hm hi).trans (card_union_le _ _)
  simp only [D, E, card_product, card_singleton, one_mul, Nat.mul_comm C.card V.card] at hl
  rwa [sq, two_mul, add_mul]

end Exchange

end Frankl
