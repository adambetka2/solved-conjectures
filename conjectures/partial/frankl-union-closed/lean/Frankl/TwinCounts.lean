module

public import Frankl.TwinFamilies

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

namespace Twin

variable {a b : α → ℕ} {u v : Bool}

theorem column (F : Finset (Finset α)) (u v : Bool) (hx : x ∈ T) (ha : a x ≤ k) :
    degree (family F T k a u) (.inl (x, v)) =
      k * degree F x + (if v = u then a x else 0) * (F.card - degree F x) := by
  rw [degree, family, filter_image, card_image_of_injOn
    ((shift_inj _ _ _ _ _).mono (coe_subset.mpr (filter_subset _ _))), card_filter, sum_product]
  have hl : (range k).filter (fun i => i < a x) = range (a x) := by
    ext i
    simp
    omega
  have he (A : Finset α) : (∑ i ∈ range k, if Sum.inl (x, v) ∈ shift T k a u (A, i)
      then 1 else 0) = if x ∈ A then k else (if v = u then a x else 0) := by
    by_cases h : x ∈ A
    · simp [payload, h]
    by_cases hb : v = u
    · simp only [payload, h, false_or, hx, true_and, hb, and_true, ite_false, ite_true,
        ← card_filter, hl, card_range]
    · simp [payload, h, hb]
  simp only [he]
  rw [sum_ite, sum_const, sum_const]
  rw [filter_not (fun A => x ∈ A), card_sdiff_of_subset (filter_subset _ _)]
  rw [degree]
  ring

theorem label_degree (F : Finset (Finset α)) (T : Finset α) (k : ℕ) (a : α → ℕ)
    (u : Bool) (j : ℕ) :
    degree (family F T k a u) (.inr j) =
      F.card * ((range k).filter (fun i => j ∈ label k u i)).card := by
  rw [degree, family, filter_image, card_image_of_injOn
    ((shift_inj _ _ _ _ _).mono (coe_subset.mpr (filter_subset _ _))), card_filter, sum_product]
  simp only [tag, ← card_filter, sum_const, smul_eq_mul]

theorem ground_bound (ht : ground F ⊆ T) :
    ground (family F T k a u) ⊆ (T ×ˢ univ).disjSum (range k) := by
  intro X hx
  obtain ⟨Y, hy, hx⟩ := mem_ground.mp hx
  obtain ⟨A, ha, i, hi, rfl⟩ := mem_family.mp hy
  rcases X with ⟨x, b⟩ | j
  · rw [payload] at hx
    exact inl_mem_disjSum.mpr (mem_product.mpr ⟨hx.elim (fun h => ht (mem_subset_ground ha h))
      (fun h => h.1.1), mem_univ _⟩)
  · exact inr_mem_disjSum.mpr ((filter_subset _ _) (tag.mp hx))

end Twin

end Frankl
