module

public import Frankl.VisibleLoss

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Refinement

variable {S T : Finset α} {D E H : Finset (Finset α)}

variable {P Q : Finset α}

def Clears (D : Finset (Finset α)) (P : Finset α) : Prop :=
  ∀ L ∈ D, L \ P ∈ D

def cleared (D : Finset (Finset α)) (P : Finset α) := D.image (· \ P)

def routed (D E : Finset (Finset α)) (S P Q A B : Finset α) :=
  cleared (part D S A) Q ⊻ cleared (part E S B) P

theorem mem_routed {X : Finset α} : X ∈ routed D E S P Q A B ↔
    ∃ L ∈ part D S A, ∃ M ∈ part E S B, L \ Q ∪ M \ P = X := by
  constructor
  · intro h
    obtain ⟨Y, hy, Z, hz, rfl⟩ := mem_sups.mp h
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hy
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hz
    exact ⟨L, hl, M, hm, rfl⟩
  · rintro ⟨L, hl, M, hm, rfl⟩
    exact mem_sups.mpr ⟨L \ Q, mem_image_of_mem (· \ Q) hl,
      M \ P, mem_image_of_mem (· \ P) hm, rfl⟩

theorem read_left (hs : P ⊆ S) (hd : Disjoint P Q) (hl : L ∈ part D S A) (M : Finset α) :
    (L \ Q ∪ M \ P) ∩ P = A ∩ P := by
  have he := (mem_part.mp (anti hs hl)).2
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp sdiff_disjoint,
    union_empty, ← he]
  ext i
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, disjoint_left.mp hd h.2⟩, h.2⟩⟩

theorem restore (hp : P ⊆ S) (hq : Q ⊆ S) (D E : Finset (Finset α)) (A B : Finset α) :
    (part D S A ⊻ part E S B).card ≤ (routed D E S P Q A B).card := by
  let f := fun X : Finset α => X ∪ (A ∩ Q ∪ B ∩ P)
  refine le_trans (card_le_card ?_) (card_image_le (f := f) (s := routed D E S P Q A B))
  intro X hx
  obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hx
  refine mem_image.mpr ⟨L \ Q ∪ M \ P, mem_routed.mpr ⟨L, hl, M, hm, rfl⟩, ?_⟩
  unfold f
  rw [← (mem_part.mp (anti hq hl)).2, ← (mem_part.mp (anti hp hm)).2,
    union_union_union_comm, sdiff_union_inter, sdiff_union_inter]

theorem route_bound (hp : P ⊆ S) (hq : Q ⊆ S) (hd : Disjoint P Q)
    (hu : Clears D Q) (hv : Clears E P) :
    ∑ A ∈ D, ∑ B ∈ E, (drop D ∅ P A + drop E ∅ Q B) ≤
      ∑ A ∈ D, ∑ B ∈ E, (log (D ⊻ E).card - log (part D S A ⊻ part E S B).card) := by
  let label := fun p : Finset α × Finset α => (p.1 ∩ P, p.2 ∩ Q)
  let read := fun X : Finset α => (X ∩ P, X ∩ Q)
  let out := fun p : Finset α × Finset α => routed D E S P Q p.1 p.2
  have hn : ∀ i ∈ D ×ˢ E, (out i).Nonempty := by
    rintro ⟨A, B⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact ⟨_, mem_routed.mpr ⟨A, self ha S, B, self hb S, rfl⟩⟩
  have h : ∀ i ∈ D ×ˢ E, ∀ b ∈ out i, b ∈ D ⊻ E ∧ read b = label i := by
    rintro ⟨A, B⟩ _ X hx
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_routed.mp hx
    refine ⟨mem_sups.mpr ⟨_, hu _ (mem_part.mp hl).1, _, hv _ (mem_part.mp hm).1,
      rfl⟩, Prod.ext (read_left hp hd hl M) ?_⟩
    change (L \ Q ∪ M \ P) ∩ Q = B ∩ Q
    rw [union_comm]
    exact read_left hq hd.symm hm L
  have he := decoded _ _ _ _ _ hn h
  rw [sum_product, sum_product] at he
  refine le_trans ?_ (he.trans ?_)
  · exact sum_le_sum fun _ ha => sum_le_sum fun _ hb => (pair_surprise ha hb P Q).symm.le
  · refine sum_le_sum fun A ha => sum_le_sum fun B hb => sub_le_sub le_rfl ?_
    exact log_le_log (Nat.cast_pos.mpr <| card_pos.mpr <|
      sups_nonempty.mpr ⟨nonempty ha S, nonempty hb S⟩)
      (Nat.cast_le.mpr (restore hp hq D E A B))

end Refinement

end Frankl
