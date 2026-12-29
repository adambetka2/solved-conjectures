module

public import Frankl.PairedTraces
public import Frankl.CubeFaces

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {D E K J : Finset (Finset α)} {p : List α}

def sweep (p : List α) (D : Finset (Finset α)) : Finset (Finset α) :=
  p.foldr (fun i G => 𝓓 i G) D

theorem sweep_squeeze (p : List α) (D : Finset (Finset α)) :
    Squeeze p.toFinset D (sweep p D) := by
  induction p with
  | nil => exact .start _
  | cons i p ih =>
    rw [List.toFinset_cons]
    exact .step i ih

theorem sweep_stable (h : ∀ A ∈ E, ∀ B ∈ D, A ∩ B ∈ E) (p : List α) :
    ∀ A ∈ E, ∀ B ∈ sweep p D, A ∩ B ∈ sweep p E := by
  induction p with
  | nil => exact h
  | cons i p ih =>
    intro A ha B hb
    have hs : (sweep p D) ⊼ E ⊆ sweep p E := by
      intro C hc
      obtain ⟨L, hl, M, hm, rfl⟩ := mem_infs.mp hc
      rw [inter_comm]
      exact ih _ hm _ hl
    rw [inter_comm]
    exact compression_mono hs i (compression_meet hb ha)

theorem sweep_exposed (h : ∀ A ∈ E, ∀ B ∈ D, A ∩ B ∈ E)
    (hs : A ∈ sweep p D \ sweep p E) : A ∉ hull E := by
  intro ha
  obtain ⟨B, hb, he⟩ := mem_hull.mp ha
  obtain ⟨hd, hn⟩ := mem_sdiff.mp hs
  exact hn (inter_eq_right.mpr he ▸ sweep_stable h p B hb A hd)

def Seen (D : Finset (Finset α)) (i : α) (A : Finset α) : Prop :=
  ∃ B ∈ D, i ∉ B ∧ A ⊆ B

open scoped Classical in
noncomputable def seenRows (D K : Finset (Finset α)) (i : α) :=
  K.filter (Seen D i)

omit [DecidableEq α] in
@[simp] theorem mem_seenRows : A ∈ seenRows D K x ↔ A ∈ K ∧ Seen D x A := by
  simp [seenRows]

theorem Squeeze.seen_le (he : Squeeze W E K)
    (h : ∀ A ∈ E, ∀ B ∈ D, A ∩ B ∈ E) (i : α) :
    (seenRows D K i).card + degree E i ≤ E.card := by
  obtain ⟨f, hf, _, hh⟩ := he.map
  have hs : seenRows D K i ⊆ (E.filter fun A => i ∉ A).image f := by
    intro L hl
    obtain ⟨hl, B, hb, hi, hsub⟩ := mem_seenRows.mp hl
    rw [← hf] at hl
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hl
    have hs := hh B (fun A ha => h A ha B hb) A ha hsub
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨ha, fun hx => hi (hs hx)⟩, rfl⟩
  have hl := (card_le_card hs).trans card_image_le
  have hv := card_filter_add_card_filter_not (s := E) (fun A => i ∈ A)
  unfold degree
  omega

theorem Squeeze.seen_eq (hd : Squeeze W D K) (h : InfClosed (↑D : Set (Finset α))) (i : α) :
    (seenRows D K i).card + degree D i = D.card := by
  apply le_antisymm (hd.seen_le (fun _ ha _ hb => h ha hb) i)
  obtain ⟨f, hf, hh, _⟩ := hd.map
  have hi := card_image_iff.mp (hf ▸ hd.card : (D.image f).card = D.card)
  have he : (D.filter fun A => i ∉ A).card ≤ (seenRows D K i).card := by
    apply card_le_card_of_injOn f _ (hi.mono (filter_subset _ _))
    intro A ha
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact mem_seenRows.mpr ⟨hf ▸ mem_image_of_mem f ha, A, ha, hx, (hh _ ha).1⟩
  have hv := card_filter_add_card_filter_not (s := D) (fun A => i ∈ A)
  unfold degree
  omega

theorem Squeeze.seen_gap (hd : Squeeze W D K) (he : Squeeze B E J)
    (hc : InfClosed (↑D : Set (Finset α)))
    (hs : ∀ A ∈ E, ∀ B ∈ D, A ∩ B ∈ E) (hn : D.card = E.card) (i : α) :
    degree E i + (seenRows D (J \ K) i).card ≤
    degree D i + (seenRows D (K \ J) i).card := by
  classical
  have ha := hd.seen_eq hc i
  have hb := he.seen_le hs i
  have hh (P Q : Finset (Finset α)) : seenRows D (P \ Q) i = seenRows D P i \ seenRows D Q i := by
    ext A
    simp only [mem_sdiff, mem_seenRows]
    tauto
  rw [hh, hh]
  have hr (P Q : Finset (Finset α)) :
      (P \ Q).card + (P ∩ Q).card = P.card := card_sdiff_add_card_inter _ _
  have hx := hr (seenRows D K i) (seenRows D J i)
  have hy := hr (seenRows D J i) (seenRows D K i)
  rw [inter_comm] at hy
  omega

end Frankl
