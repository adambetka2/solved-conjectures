module

public import Frankl.BalancedPowers
public import Frankl.Projection
public import Frankl.Intervals

@[expose] public section

open Finset
open scoped Classical

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {ι : Type u} [DecidableEq ι] {S : Finset α} {I : Finset ι}
  {f : α → Finset ι} {P Q : Finset ι}

noncomputable def face (S : Finset α) (f : α → Finset ι) (P Q : Finset ι) :=
  S.filter fun x => f x ∈ Set.Icc P Q

noncomputable def faces (S : Finset α) (I : Finset ι) (f : α → Finset ι) :=
  insert ∅ ((I.powerset ×ˢ I.powerset).image fun t => face S f t.1 t.2)

def CubeBound : Prop :=
  ∀ (β ι : Type u) [DecidableEq β] [DecidableEq ι] (S : Finset β) (I : Finset ι)
    (f : β → Finset ι), S.Nonempty → (∀ x ∈ S, f x ⊆ I) → Set.InjOn f ↑S →
    ∃ x ∈ S, 2 * degree (faces S I f) x ≤ (faces S I f).card

omit [DecidableEq α] in
theorem mem_face : x ∈ face S f P Q ↔ x ∈ S ∧ P ⊆ f x ∧ f x ⊆ Q := mem_filter

theorem mem_faces : A ∈ faces S I f ↔ A = ∅ ∨ ∃ P ⊆ I, ∃ Q ⊆ I, A = face S f P Q := by
  constructor
  · intro h
    rcases mem_insert.mp h with he | hm
    · exact .inl he
    obtain ⟨⟨P, Q⟩, hpq, rfl⟩ := mem_image.mp hm
    exact .inr ⟨P, mem_powerset.mp (mem_product.mp hpq).1, Q,
      mem_powerset.mp (mem_product.mp hpq).2, rfl⟩
  · rintro (rfl | ⟨P, hp, Q, hq, rfl⟩)
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_image.mpr
      ⟨(P, Q), mem_product.mpr ⟨mem_powerset.mpr hp, mem_powerset.mpr hq⟩, rfl⟩)

theorem faces_sub (h : A ∈ faces S I f) : A ⊆ S := by
  rcases mem_faces.mp h with rfl | ⟨P, _, Q, _, rfl⟩
  · exact empty_subset _
  exact filter_subset _ _

theorem faces_inter {B : Finset α} (ha : A ∈ faces S I f) (hb : B ∈ faces S I f) :
    A ∩ B ∈ faces S I f := by
  rcases mem_faces.mp ha with rfl | ⟨P, hp, Q, hq, rfl⟩
  · simp [faces]
  rcases mem_faces.mp hb with rfl | ⟨U, hu, V, hv, rfl⟩
  · simp [faces]
  apply mem_faces.mpr
  refine .inr ⟨P ∪ U, union_subset hp hu, Q ∩ V, inter_subset_left.trans hq, ?_⟩
  ext x
  simp only [mem_inter, mem_face, union_subset_iff, subset_inter_iff]
  tauto

def reflect (S : Finset α) (F : Finset (Finset α)) := F.image (fun A => S \ A)

theorem reflect_inj (h : ∀ A ∈ F, A ⊆ S) :
    Set.InjOn (fun A => S \ A) ↑F := by
  intro A hA B hB he
  simpa only [Finset.sdiff_sdiff_eq_self (h _ hA), Finset.sdiff_sdiff_eq_self (h _ hB)] using
    congrArg (fun U => S \ U) he

theorem reflect_card (h : ∀ A ∈ F, A ⊆ S) :
    (reflect S F).card = F.card := card_image_of_injOn (reflect_inj h)

theorem reflect_degree (h : ∀ A ∈ F, A ⊆ S) (hx : x ∈ S) :
    degree (reflect S F) x + degree F x = F.card := by
  rw [degree, reflect, filter_image, card_image_of_injOn
    ((reflect_inj h).mono (coe_subset.mpr (filter_subset _ _)))]
  simp only [mem_sdiff, hx, true_and, degree]
  rw [Nat.add_comm]
  exact card_filter_add_card_filter_not _

theorem reflect_closed (S : Finset α) (I : Finset ι) (f : α → Finset ι) :
    SupClosed (↑(reflect S (faces S I f)) : Set (Finset α)) := by
  intro A ha B hb
  obtain ⟨U, hu, rfl⟩ := mem_image.mp ha
  obtain ⟨V, hv, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨_, faces_inter hu hv, sdiff_inter_distrib_right ..⟩

theorem reflect_ground (S : Finset α) (I : Finset ι) (f : α → Finset ι) :
    ground (reflect S (faces S I f)) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨R, hR, hxr⟩ := mem_ground.mp hx
    obtain ⟨U, _, rfl⟩ := mem_image.mp hR
    exact (mem_sdiff.mp hxr).1
  · intro hx
    exact mem_ground.mpr ⟨S, mem_image.mpr ⟨∅, mem_insert_self _ _, sdiff_empty⟩, hx⟩

theorem Conjecture.cube (h : Conjecture.{u}) : CubeBound.{u} := by
  intro β ι _ _ S I f hn _ _
  have hs : ∀ A ∈ faces S I f, A ⊆ S := fun _ hA => faces_sub hA
  have he := reflect_ground S I f
  have hp := card_pos.mpr (show (faces S I f).Nonempty from ⟨∅, mem_insert_self _ _⟩)
  by_contra! hbad
  apply Counterexample.refutes (F := reflect S (faces S I f)) _ h
  refine ⟨reflect_closed S I f, he.symm ▸ hn, ?_⟩
  intro x
  rw [reflect_card hs]
  by_cases hx : x ∈ S
  · have := hbad x hx
    have := reflect_degree hs hx
    omega
  · have he' : ¬ 0 < degree (reflect S (faces S I f)) x := by rwa [degree_pos, he]
    omega

end Frankl
