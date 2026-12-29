module

public import Frankl.TraceEnergy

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

section

variable {ι β κ : Type*} [DecidableEq κ]

noncomputable def surprise (I : Finset ι) (label : ι → κ) (i : ι) : ℝ :=
  log I.card - log (I.filter fun j => label j = label i).card

theorem decoded (I : Finset ι) (O : Finset β) (label : ι → κ) (read : β → κ)
    (out : ι → Finset β) (hne : ∀ i ∈ I, (out i).Nonempty)
    (h : ∀ i ∈ I, ∀ b ∈ out i, b ∈ O ∧ read b = label i) :
    ∑ i ∈ I, surprise I label i ≤ ∑ i ∈ I, (log O.card - log (out i).card) := by
  by_cases hi : I.Nonempty
  · let J := O.image read
    let p : κ → ℝ := fun k => (I.filter fun j => label j = k).card
    let a : κ → ℝ := fun k => (O.filter fun b => read b = k).card
    have hm : ∀ i ∈ I, label i ∈ J := by
      intro i hil
      obtain ⟨b, hb⟩ := hne i hil
      exact mem_image.mpr ⟨b, (h i hil b hb).1, (h i hil b hb).2⟩
    have hsum : ∑ k ∈ J, p k = I.card := by
      simpa only [p, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ)
        (card_eq_sum_card_fiberwise (f := label) (s := I) (t := J) hm).symm
    have hsum' : ∑ k ∈ J, a k = O.card := by
      simpa only [a, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ)
        (card_eq_sum_card_fiberwise (f := read) (s := O) (t := J)
          (fun _ hb => mem_image_of_mem read hb)).symm
    have hp : ∀ k ∈ J, 0 < a k := by
      intro k hk
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hk
      exact Nat.cast_pos.mpr <| card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, rfl⟩⟩
    have ht := log_budget J p a (fun k _ => Nat.cast_nonneg _)
      (fun k hk => (hp k hk).le) (fun k hk _ => hp k hk)
      (hsum.symm ▸ (Nat.cast_pos.mpr (card_pos.mpr hi) : (0 : ℝ) < I.card))
    rw [hsum, hsum'] at ht
    have hl : ∑ i ∈ I, (log (out i).card - log (p (label i))) ≤
        (I.card : ℝ) * (log O.card - log I.card) := by
      apply le_trans _ ht
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_le_sum fun k hk => ?_
      calc
        _ ≤ ∑ _i ∈ I.filter (fun j => label j = k), (log (a k) - log (p k)) := by
          refine sum_le_sum fun i hi' => ?_
          obtain ⟨hil, he⟩ := mem_filter.mp hi'
          rw [he]
          exact sub_le_sub (by
            apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr (hne i hil)))
            apply Nat.cast_le.mpr
            apply card_le_card
            intro b hb
            exact mem_filter.mpr ⟨(h i hil b hb).1, (h i hil b hb).2.trans he⟩) le_rfl
        _ = _ := by simp [p, mul_sub]
    rw [sum_sub_distrib] at hl
    unfold surprise
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    unfold p at hl
    linarith
  · simp [not_nonempty_iff_eq_empty.mp hi]

end

theorem decoded_pair {κ : Type*} [DecidableEq κ] (D E : Finset (Finset α)) (S : Finset α)
    (label : Finset α × Finset α → κ) (read : Finset α → κ)
    (hk : ∀ A ∈ D, ∀ B ∈ E, ∀ L ∈ part D S A, ∀ M ∈ part E S B,
      read (L ∪ M) = label (A, B)) :
    ∑ A ∈ D, ∑ B ∈ E, surprise (D ×ˢ E) label (A, B) ≤
      ∑ A ∈ D, ∑ B ∈ E, (log (D ⊻ E).card - log (part D S A ⊻ part E S B).card) := by
  let out := fun p : Finset α × Finset α => part D S p.1 ⊻ part E S p.2
  have he : ∀ i ∈ D ×ˢ E, (out i).Nonempty := by
    rintro ⟨A, B⟩ h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact sups_nonempty.mpr ⟨nonempty ha S, nonempty hb S⟩
  have h : ∀ i ∈ D ×ˢ E, ∀ b ∈ out i, b ∈ D ⊻ E ∧ read b = label i := by
    rintro ⟨A, B⟩ h X hx
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hx
    exact ⟨mem_sups.mpr ⟨L, (mem_part.mp hl).1, M, (mem_part.mp hm).1, rfl⟩,
      hk A ha B hb L hl M hm⟩
  simpa only [sum_product, out] using decoded _ _ _ _ _ he h

theorem pair_surprise (ha : A ∈ D) (hb : B ∈ E) (W S : Finset α) :
    surprise (D ×ˢ E) (fun p => (p.1 ∩ W, p.2 ∩ S)) (A, B) =
      drop D ∅ W A + drop E ∅ S B := by
  have he : ((D ×ˢ E).filter fun p => (p.1 ∩ W, p.2 ∩ S) = (A ∩ W, B ∩ S)) =
      part D W A ×ˢ part E S B := by
    ext p
    simp [and_assoc, and_left_comm]
  unfold surprise drop
  dsimp only
  rw [he, card_product, card_product, Nat.cast_mul, Nat.cast_mul, part_empty, part_empty]
  rw [log_mul (Nat.cast_ne_zero.mpr (card_pos.mpr (show D.Nonempty from ⟨A, ha⟩)).ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr (show E.Nonempty from ⟨B, hb⟩)).ne'),
    log_mul (Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty ha W)).ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr (nonempty hb S)).ne')]
  ring

theorem decoded_masks (D E : Finset (Finset α)) (S : Finset α) :
    ∑ A ∈ D, ∑ B ∈ E, (drop D ∅ (S \ ground E) A + drop E ∅ (S \ ground D) B) ≤
      ∑ A ∈ D, ∑ B ∈ E, (log (D ⊻ E).card - log (part D S A ⊻ part E S B).card) := by
  refine le_trans ?_ (decoded_pair D E S
    (fun p => (p.1 ∩ (S \ ground E), p.2 ∩ (S \ ground D)))
    (fun X => (X ∩ (S \ ground E), X ∩ (S \ ground D))) ?_)
  · refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
    exact (pair_surprise ha hb _ _).symm.le
  · intro A ha B hb L hl M hm
    have hl' := mem_part.mp hl
    have hm' := mem_part.mp hm
    have h₁ := (disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_left
      (mem_subset_ground hm'.1)) : M ∩ (S \ ground E) = ∅)
    have h₂ := (disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_left
      (mem_subset_ground hl'.1)) : L ∩ (S \ ground D) = ∅)
    rw [union_inter_distrib_right, union_inter_distrib_right, h₁, h₂, union_empty, empty_union]
    apply Prod.ext
    · simpa only [inter_assoc, inter_eq_right.mpr sdiff_subset] using
        congrArg (· ∩ (S \ ground E)) hl'.2
    · simpa only [inter_assoc, inter_eq_right.mpr sdiff_subset] using
        congrArg (· ∩ (S \ ground D)) hm'.2

end Refinement

end Frankl
