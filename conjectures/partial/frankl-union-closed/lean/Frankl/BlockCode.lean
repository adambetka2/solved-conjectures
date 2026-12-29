module

public import Frankl.CubeFaces

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {n : ℕ}

def places (F : Finset (Finset α)) (n : ℕ) := (univ : Finset (Fin n)) ×ˢ ground F

def axes (F : Finset (Finset α)) (n : ℕ) := (univ : Finset (Fin n)) ×ˢ F

def signature (F : Finset (Finset α)) (p : Fin n × α) : Finset (Fin n × Finset α) :=
  {p.1} ×ˢ F.filter (fun A => p.2 ∈ A)

@[simp] theorem mem_signature {i j : Fin n} :
    (j, A) ∈ signature F (i, x) ↔ j = i ∧ A ∈ F ∧ x ∈ A := by
  simp only [signature, mem_product, mem_singleton, mem_filter]

theorem signature_sub (F : Finset (Finset α)) (n : ℕ) (p : Fin n × α) :
    signature F p ⊆ axes F n := by
  rintro ⟨i, A⟩ h
  exact mem_product.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp h).2).1⟩

theorem Smallest.separates (h : Smallest F) {y : α} (hx : x ∈ ground F)
    (he : ∀ A ∈ F, x ∈ A ↔ y ∈ A) : x = y := by
  obtain ⟨B, hb⟩ := h.has_pair hx
  obtain ⟨hB, hn, hi⟩ := mem_pairs.mp hb
  rcases mem_insert.mp ((he _ hi).mp (mem_insert_self _ _)) with rfl | hy
  · rfl
  · exact (hn ((he _ hB).mpr hy)).elim

theorem Smallest.signatures (h : Smallest F) (n : ℕ) :
    Set.InjOn (signature (n := n) (insert ∅ F)) ↑(places (insert ∅ F) n) := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ _ he
  have hx' : x ∈ ground F := by
    have := (mem_product.mp hx).2
    simpa [mem_ground] using this
  obtain ⟨A, hA, hxA⟩ := mem_ground.mp hx'
  have hj : (i, A) ∈ signature (insert ∅ F) (j, y) := he ▸
    (mem_signature.mpr ⟨rfl, mem_insert_of_mem hA, hxA⟩ :
      (i, A) ∈ signature (insert ∅ F) (i, x))
  obtain rfl : i = j := (mem_signature.mp hj).1
  refine Prod.ext rfl (h.separates hx' ?_)
  intro B hB
  have hi : B ∈ insert ∅ F := mem_insert_of_mem hB
  simpa only [mem_signature, hi, true_and, eq_self] using
    (congrArg (fun s => (i, B) ∈ s) he).to_iff

def omitted (F : Finset (Finset α)) (Q : Finset (Fin n × Finset α)) (i : Fin n) :=
  (F.filter fun A => (i, A) ∉ Q).biUnion id

theorem omitted_mem (hc : SupClosed (↑F : Set (Finset α))) (he : ∅ ∈ F)
    (Q : Finset (Fin n × Finset α)) : omitted F Q ∈ words F n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  let R := F.filter fun A => (i, A) ∉ Q
  change R.biUnion id ∈ F
  by_cases hn : R.Nonempty
  · rw [← sup_eq_biUnion, ← sup'_eq_sup hn]
    exact hc.finsetSup'_mem hn fun _ hA => (mem_filter.mp hA).1
  · simpa [not_nonempty_iff_eq_empty.mp hn] using he

theorem signature_iff (F : Finset (Finset α)) (Q : Finset (Fin n × Finset α))
    (i : Fin n) (x : α) : signature F (i, x) ⊆ Q ↔ x ∉ omitted F Q i := by
  constructor
  · intro hs hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    obtain ⟨ha, hn⟩ := mem_filter.mp hA
    exact hn (hs (mem_signature.mpr ⟨rfl, ha, hxA⟩))
  · intro hn
    rintro ⟨j, A⟩ hA
    obtain ⟨rfl, ha, hx⟩ := mem_signature.mp hA
    by_contra hq
    exact hn (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨ha, hq⟩, hx⟩)

theorem face_zero (hc : SupClosed (↑F : Set (Finset α))) (he : ∅ ∈ F)
    (Q : Finset (Fin n × Finset α)) :
    places F n \ face (places F n) (signature F) ∅ Q ∈ copies F n := by
  have h := omitted_mem hc he Q
  have hm := mem_image_of_mem flatten h
  have ht := subset_top (F := copies F n) hm
  rw [copies_ground] at ht
  refine mem_image.mpr ⟨_, h, ?_⟩
  ext ⟨i, x⟩
  simp only [mem_sdiff, mem_face, empty_subset, true_and, signature_iff, mem_flatten]
  have hi : x ∈ omitted F Q i → (i, x) ∈ places F n := fun hx => ht (mem_flatten.mpr hx)
  tauto

noncomputable def excluded (F : Finset (Finset α)) (n : ℕ) :=
  reflect (places F n) (faces (places F n) (axes F n) (signature F))

theorem copies_subset_excluded (F : Finset (Finset α)) (n : ℕ) :
    copies F n ⊆ excluded F n := by
  intro A hA
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  let Q := (axes F n).filter fun z => z.2 ≠ a z.1
  refine mem_image.mpr ⟨face (places F n) (signature F) ∅ Q, mem_faces.mpr
    (.inr ⟨∅, empty_subset _, Q, filter_subset _ _, rfl⟩), ?_⟩
  ext ⟨i, x⟩
  rw [mem_sdiff, mem_face, mem_flatten]
  constructor
  · rintro ⟨hx, hn⟩
    by_contra hxa
    apply hn
    refine ⟨hx, empty_subset _, ?_⟩
    rintro ⟨j, B⟩ hB
    have hs := signature_sub F n (i, x) hB
    obtain ⟨rfl, hb, hxB⟩ := mem_signature.mp hB
    refine mem_filter.mpr ⟨hs, ?_⟩
    change B ≠ a j
    rintro rfl
    exact hxa hxB
  · intro hx
    have hi := Fintype.mem_piFinset.mp ha i
    refine ⟨mem_product.mpr ⟨mem_univ _, subset_top hi hx⟩, ?_⟩
    intro he
    have hq := he.2.2 (mem_signature.mpr ⟨rfl, hi, hx⟩)
    exact (mem_filter.mp hq).2 rfl

end Frankl
