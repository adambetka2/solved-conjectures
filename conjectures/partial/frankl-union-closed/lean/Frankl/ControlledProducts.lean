module

public import Frankl.PhaseProducts

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Phase

variable {Z : ι → ι → ι → Finset (Finset α)} {m n : ℕ}

universe v

variable {κ : Type v} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] in
theorem Control.product (h : Control C Z U) (s : κ → ι → ι) :
    Control (fun i => pack (fun b => C (s b i)))
      (fun i j k => pack (fun b => Z (s b i) (s b j) (s b k))) (pack (fun _ : κ => U)) where
  inhabited i := pack_nonempty (fun b => h.inhabited _)
  closed i := pack_closed (fun b => h.closed _)
  within i := pack_sub (fun b => h.within _)
  bound i j k := pack_sub (fun b => h.bound _ _ _)
  ambient := pack_closed (fun _ => h.ambient)
  absorb i j k X hx Y hy := by
    obtain ⟨v, hv, rfl⟩ := mem_pack.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_pack.mp hy
    refine mem_pack.mpr ⟨fun b => v b ∪ w b, fun b => ?_, (concat_union v w).symm⟩
    exact h.absorb _ _ _ _ (hv b) _ (hw b)
  triple i j k X hx Y hy L hl := by
    obtain ⟨v, hv, rfl⟩ := mem_pack.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_pack.mp hy
    obtain ⟨u, hu, rfl⟩ := mem_pack.mp hl
    refine mem_pack.mpr ⟨fun b => v b ∪ w b ∪ u b, fun b => ?_, ?_⟩
    · exact h.triple _ _ _ _ (hv b) _ (hw b) _ (hu b)
    · rw [concat_union, concat_union]

omit [Fintype ι] in
theorem Control.power (h : Control C Z U) (n : ℕ) :
    Control (fun i => copies (C i) n) (fun i j k => copies (Z i j k) n) (copies U n) :=
  h.product (κ := Fin n) (fun _ i => i)

theorem power_sups (D E : Finset (Finset α)) (n : ℕ) :
    copies D n ⊻ copies E n ⊆ copies (D ⊻ E) n :=
  pack_sups (κ := Fin n) (fun _ => D) (fun _ => E)

end Phase

end Frankl
