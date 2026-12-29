module

public import Frankl.PairCriterion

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

universe v

variable {κ : Type v} [Fintype κ] [DecidableEq κ] {J K : κ → Finset (Finset α)}
    {R' : ι → ι → ι → Finset (Finset α)}

structure Control {α : Type*} [DecidableEq α] (C : ι → Finset (Finset α))
    (cover : ι → ι → ι → Finset (Finset α)) (U : Finset (Finset α)) : Prop where
  inhabited : ∀ i, (C i).Nonempty
  closed : ∀ i, SupClosed (↑(C i) : Set (Finset α))
  within : ∀ i, C i ⊆ U
  bound : ∀ i j k, cover i j k ⊆ U
  ambient : SupClosed (↑U : Set (Finset α))
  absorb : ∀ i j k, ∀ A ∈ cover i j k, ∀ B ∈ U, A ∪ B ∈ cover i j k
  triple : ∀ i j k, ∀ A ∈ C i, ∀ B ∈ C j, ∀ L ∈ C k, A ∪ B ∪ L ∈ cover i j k

omit [Fintype ι] in
theorem Control.nonempty (h : Control C R' U) (i j k : ι) : (R' i j k).Nonempty := by
  obtain ⟨A, ha⟩ := h.inhabited i
  obtain ⟨B, hb⟩ := h.inhabited j
  obtain ⟨L, hl⟩ := h.inhabited k
  exact ⟨_, h.triple i j k A ha B hb L hl⟩

noncomputable def tripleTotal (R' : ι → ι → ι → Finset (Finset α)) : ℝ :=
  ∑ i, ∑ j, ∑ k, log (R' i j k).card

structure Buffered (C : ι → Finset (Finset α))
    (cover : ι → ι → ι → Finset (Finset α)) (U : Finset (Finset α)) : Prop
    extends Control C cover U where
  many : 3 ≤ Fintype.card ι
  small : ∀ x, 2 * ∑ i, frequency (C i) x < Fintype.card ι
  gap : pairTotal C < Fintype.card ι * logTotal C
  high : tripleTotal cover <
    ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι - 2) * logTotal C

structure Separated (C : ι → Finset (Finset α))
    (cover : ι → ι → ι → Finset (Finset α)) (U : Finset (Finset α)) (m : ℕ) : Prop
    extends Control C cover U where
  many : 3 ≤ Fintype.card ι
  size : ∀ i, (C i).card = m
  small : ∀ x, 2 * ∑ i, degree (C i) x < Fintype.card ι * m
  pair : ∀ i j, i ≠ j → (C i ⊻ C j).card < m
  high : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (cover i j k).card < m

def concatenate (v : κ → Finset α) : Finset (κ × α) :=
  univ.biUnion fun i => (v i).image (Prod.mk i)

@[simp] theorem mem_concatenate {v : κ → Finset α} {i : κ} :
    (i, x) ∈ concatenate v ↔ x ∈ v i := by
  simp [concatenate]

theorem concat_inj : Function.Injective (concatenate (α := α) (κ := κ)) := by
  intro v w he
  funext i
  ext x
  simpa only [mem_concatenate] using (congrArg (fun S => (i, x) ∈ S) he).to_iff

theorem concat_union (v w : κ → Finset α) :
    concatenate v ∪ concatenate w = concatenate (fun i => v i ∪ w i) := by
  ext ⟨i, x⟩
  simp

def pack (J : κ → Finset (Finset α)) := (Fintype.piFinset J).image concatenate

theorem mem_pack {X : Finset (κ × α)} :
    X ∈ pack J ↔ ∃ v, (∀ i, v i ∈ J i) ∧ concatenate v = X := by
  simp only [pack, mem_image, Fintype.mem_piFinset]

theorem pack_card (J : κ → Finset (Finset α)) : (pack J).card = ∏ i, (J i).card := by
  rw [pack, card_image_of_injective _ concat_inj, Fintype.card_piFinset]

theorem pack_nonempty (h : ∀ i, (J i).Nonempty) : (pack J).Nonempty := by
  rw [← card_pos, pack_card]
  exact prod_pos fun i _ => card_pos.mpr (h i)

theorem pack_sub (h : ∀ i, J i ⊆ K i) : pack J ⊆ pack K := by
  intro X hx
  obtain ⟨v, hv, rfl⟩ := mem_pack.mp hx
  exact mem_pack.mpr ⟨v, fun i => h i (hv i), rfl⟩

theorem pack_sups (J K : κ → Finset (Finset α)) :
    pack J ⊻ pack K ⊆ pack (fun i => J i ⊻ K i) := by
  intro X hx
  obtain ⟨A, ha, B, hb, rfl⟩ := mem_sups.mp hx
  obtain ⟨v, hv, rfl⟩ := mem_pack.mp ha
  obtain ⟨w, hw, rfl⟩ := mem_pack.mp hb
  exact mem_pack.mpr ⟨_, fun i => sup_mem_sups (hv i) (hw i), (concat_union v w).symm⟩

theorem pack_closed (h : ∀ i, SupClosed (↑(J i) : Set (Finset α))) :
    SupClosed (↑(pack J) : Set (Finset (κ × α))) := by
  intro X hx Y hy
  obtain ⟨v, hv, rfl⟩ := mem_pack.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_pack.mp hy
  exact mem_pack.mpr ⟨_, fun i => h i (hv i) (hw i), (concat_union v w).symm⟩

theorem pack_log (h : ∀ i, (J i).Nonempty) :
    log (pack J).card = ∑ i, log (J i).card := by
  rw [pack_card, Nat.cast_prod, log_prod]
  exact fun i _ => (Nat.cast_pos.mpr <| card_pos.mpr (h i)).ne'

theorem pack_frequency (h : ∀ i, (J i).Nonempty) (i : κ) (x : α) :
    frequency (pack J) (i, x) = frequency (J i) x := by
  let s := fun j : κ => if j = i then (J j).filter (fun A => x ∈ A) else J j
  have he : ((Fintype.piFinset J).filter fun f => x ∈ f i) = Fintype.piFinset s := by
    ext f
    rw [mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hf, hx⟩ j
      by_cases hj : j = i
      · subst j
        simpa [s] using And.intro (hf i) hx
      · simpa [s, hj] using hf j
    · intro hr
      have hi : f i ∈ J i ∧ x ∈ f i := by simpa [s] using hr i
      refine ⟨fun j => ?_, hi.2⟩
      by_cases hj : j = i
      · exact hj.symm ▸ hi.1
      · simpa [s, hj] using hr j
  have hp : (0 : ℝ) < (pack J).card := Nat.cast_pos.mpr <| card_pos.mpr (pack_nonempty h)
  have hi : (0 : ℝ) < (J i).card := Nat.cast_pos.mpr <| card_pos.mpr (h i)
  rw [frequency, frequency, div_eq_div_iff hp.ne' hi.ne']
  have hu : degree (pack J) (i, x) = ∏ j, (s j).card := by
    rw [degree, pack, filter_image, card_image_of_injective _ concat_inj]
    simp only [mem_concatenate, he, Fintype.card_piFinset]
  rw [hu, pack_card, ← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ (fun j => (J j).card) (mem_univ i)]
  have he' : (∏ j ∈ univ.erase i, (s j).card) = ∏ j ∈ univ.erase i, (J j).card := by
    refine prod_congr rfl fun j hj => ?_
    simp [s, (mem_erase.mp hj).1]
  rw [he', show (s i).card = degree (J i) x by simp [s, degree], Nat.cast_mul, Nat.cast_mul]
  ring

end Phase

end Frankl
