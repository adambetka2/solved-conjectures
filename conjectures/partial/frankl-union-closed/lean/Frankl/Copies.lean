module

public import Frankl.Products

public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {n k : ℕ}

theorem top_row (h : SupClosed (↑F : Set (Finset α))) (hn : F.Nonempty) :
    ground F ∈ F := by
  rw [ground, ← sup_eq_biUnion, ← sup'_eq_sup hn]
  exact h.finsetSup'_mem hn fun _ ha => ha

theorem subset_top {A : Finset α} (ha : A ∈ F) : A ⊆ ground F :=
  fun _ hx => mem_ground.mpr ⟨A, ha, hx⟩

def words (F : Finset (Finset α)) (n : ℕ) :=
  Fintype.piFinset (fun _ : Fin n => F)

omit [DecidableEq α] in
theorem words_card (F : Finset (Finset α)) (n : ℕ) :
    (words F n).card = F.card ^ n := by
  simp [words, Fintype.card_piFinset]

theorem words_count (F : Finset (Finset α)) (i : Fin n) (x : α) :
    ((words F n).filter fun f => x ∈ f i).card = degree F x * F.card ^ (n - 1) := by
  let s := fun j : Fin n => if j = i then F.filter (fun A => x ∈ A) else F
  have he : (words F n).filter (fun f => x ∈ f i) = Fintype.piFinset s := by
    ext f
    rw [mem_filter, words, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hf, hx⟩ j
      by_cases hj : j = i
      · subst j
        simpa [s] using And.intro (hf i) hx
      · simpa [s, hj] using hf j
    · intro h
      have hi : f i ∈ F ∧ x ∈ f i := by simpa [s] using h i
      refine ⟨fun j => ?_, hi.2⟩
      by_cases hj : j = i
      · exact hj.symm ▸ hi.1
      · simpa [s, hj] using h j
  rw [he, Fintype.card_piFinset, ← prod_erase_mul _ _ (mem_univ i)]
  have he' : (∏ j ∈ univ.erase i, (s j).card) = ∏ _j ∈ univ.erase i, F.card := by
    refine prod_congr rfl fun j hj => ?_
    simp [s, (mem_erase.mp hj).1]
  rw [he', prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.mul_comm]
  simp [s, degree]

def flatten (a : Fin n → Finset α) : Finset (Fin n × α) :=
  univ.biUnion fun i => (a i).image (Prod.mk i)

@[simp] theorem mem_flatten {a : Fin n → Finset α} {i : Fin n} :
    (i, x) ∈ flatten a ↔ x ∈ a i := by
  simp [flatten]

theorem flatten_injective : Function.Injective (flatten (α := α) (n := n)) := by
  intro a b he
  funext i
  ext x
  simpa only [mem_flatten] using (congrArg (fun S => (i, x) ∈ S) he).to_iff

def copies (F : Finset (Finset α)) (n : ℕ) : Finset (Finset (Fin n × α)) :=
  (words F n).image flatten

theorem copies_card (F : Finset (Finset α)) (n : ℕ) :
    (copies F n).card = F.card ^ n := by
  rw [copies, card_image_of_injective _ flatten_injective, words_card]

theorem copies_degree (F : Finset (Finset α)) (i : Fin n) (x : α) :
    degree (copies F n) (i, x) = degree F x * F.card ^ (n - 1) := by
  rw [degree, copies, filter_image, card_image_of_injective _ flatten_injective]
  simp only [mem_flatten, words_count]

theorem copies_closed (h : SupClosed (↑F : Set (Finset α))) :
    SupClosed (↑(copies F n) : Set (Finset (Fin n × α))) := by
  intro A hA B hB
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hA
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hB
  refine mem_image.mpr ⟨fun i => a i ∪ b i, Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
  · exact h (Fintype.mem_piFinset.mp ha i) (Fintype.mem_piFinset.mp hb i)
  · ext ⟨i, x⟩
    simp

theorem copies_ground (F : Finset (Finset α)) (n : ℕ) :
    ground (copies F n) = univ ×ˢ ground F := by
  ext ⟨i, x⟩
  simp only [mem_product, mem_univ, true_and]
  rw [← degree_pos, copies_degree]
  constructor
  · intro h
    exact degree_pos.mp (Nat.pos_of_mul_pos_right h)
  · intro hx
    obtain ⟨A, hA, _⟩ := mem_ground.mp hx
    exact Nat.mul_pos (degree_pos.mpr hx) (Nat.pow_pos (card_pos.mpr ⟨A, hA⟩))

theorem Margin.copies (h : Margin F k) (n : ℕ) : Margin (Frankl.copies F n) k := by
  rintro ⟨i, x⟩
  rw [copies_degree, copies_card]
  have he : F.card ^ n = F.card * F.card ^ (n - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ n from Nat.pos_of_ne_zero
      (fun he => by have := i.isLt; omega)), pow_succ, Nat.mul_comm]
  rw [he, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h x)

end Frankl
