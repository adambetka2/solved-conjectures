module

public import Frankl.Encoding

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {r k : ℕ} {a : α → ℕ}

theorem Fits.payload (h : Fits F r a) (hx : x ∈ ground F) (b : Bool) :
    degree (encoded F r a) (.inl (x, b)) = r * F.card := by
  obtain ⟨ha, he⟩ := h x hx
  rw [degree, encoded, filter_image, card_image_of_injOn
    ((encode_inj F r a).mono (coe_subset.mpr (filter_subset _ _))), card_filter, sum_product]
  have hi : ∀ A : Finset α, (∑ s ∈ labels r,
      if Sum.inl (x, b) ∈ encode F r a (A, s) then 1 else 0) =
      if x ∈ A then 2 * r else a x := by
    intro A
    by_cases hA : x ∈ A
    · simp [encode_payload, hA, labels_card]
    · simp only [encode_payload, hA, hx, true_and, false_or, ite_false, ← card_filter,
        boost_count ha]
  simp only [hi, sum_ite, sum_const]
  rw [filter_not (fun A => x ∈ A), card_sdiff_of_subset (filter_subset _ _)]
  rw [← he, degree]
  ring

theorem encoded_flag (F : Finset (Finset α)) (a : α → ℕ) {j : ℕ}
    (hj : j ∈ range (r + 1)) :
    degree (encoded F r a) (.inr j) = r * F.card := by
  rw [degree, encoded, filter_image, card_image_of_injOn
    ((encode_inj F r a).mono (coe_subset.mpr (filter_subset _ _)))]
  simp only [encode, double, patch, mem_union, inr_mem_disjSum, notMem_empty, false_or]
  rw [filter_product_right (fun s => j ∈ flag r s), card_product, flag_count hj, Nat.mul_comm]

def envelope (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :=
  (F ×ˢ (labels r).powerset).image fun p => double p.1 ∪ p.2.biUnion (patch F r a)

theorem envelope_contains (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :
    F.image double ⊆ envelope F r a := by
  intro R hR
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hR
  exact mem_image.mpr ⟨(A, ∅), mem_product.mpr ⟨hA, mem_powerset.mpr (empty_subset _)⟩, by simp⟩

theorem encoded_subset (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :
    encoded F r a ⊆ envelope F r a := by
  intro R hR
  obtain ⟨⟨A, s⟩, h, rfl⟩ := mem_image.mp hR
  obtain ⟨hA, hs⟩ := mem_product.mp h
  exact mem_image.mpr ⟨(A, {s}), mem_product.mpr
    ⟨hA, mem_powerset.mpr (singleton_subset_iff.mpr hs)⟩, by simp [encode]⟩

theorem envelope_cost (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :
    (envelope F r a).card ≤ 2 ^ (2 * r) * (F.image double).card := by
  apply card_image_le.trans
  rw [card_product, card_powerset, labels_card, card_image_of_injective _ double_inj,
    Nat.mul_comm]

theorem envelope_closed (h : SupClosed (↑F : Set (Finset α))) (r : ℕ) (a : α → ℕ) :
    SupClosed (↑(envelope F r a) : Set (Finset ((α × Bool) ⊕ ℕ))) := by
  intro R hR S hS
  obtain ⟨⟨A, I⟩, hI, rfl⟩ := mem_image.mp hR
  obtain ⟨⟨B, J⟩, hJ, rfl⟩ := mem_image.mp hS
  obtain ⟨hA, hi⟩ := mem_product.mp hI
  obtain ⟨hB, hj⟩ := mem_product.mp hJ
  refine mem_image.mpr ⟨(A ∪ B, I ∪ J), mem_product.mpr ⟨h hA hB,
    mem_powerset.mpr (union_subset (mem_powerset.mp hi) (mem_powerset.mp hj))⟩, ?_⟩
  change double (A ∪ B) ∪ (I ∪ J).biUnion _ = (_ ∪ _) ∪ (_ ∪ _)
  rw [← double_union, union_biUnion]
  ac_rfl

theorem Fits.balanced (h : Fits F r a) :
    HalfOn (encoded F r a) (ground (envelope F r a)) := by
  intro y hy
  obtain ⟨R, hR, hY⟩ := mem_ground.mp hy
  obtain ⟨⟨A, I⟩, hI, rfl⟩ := mem_image.mp hR
  obtain ⟨hA, hi⟩ := mem_product.mp hI
  rw [encoded_card]
  rcases y with ⟨x, b⟩ | j
  · have hx : x ∈ ground F := by
      rcases mem_union.mp hY with hD | hM
      · exact subset_top hA (mem_product.mp (inl_mem_disjSum.mp hD)).1
      · obtain ⟨s, _, hs⟩ := mem_biUnion.mp hM
        exact (mem_filter.mp (mem_product.mp (inl_mem_disjSum.mp hs)).1).1
    rw [h.payload hx]
    ring
  · have hj : j ∈ range (r + 1) := by
      rcases mem_union.mp hY with hD | hM
      · exact (notMem_empty j (inr_mem_disjSum.mp hD)).elim
      · obtain ⟨s, hs, h⟩ := mem_biUnion.mp hM
        exact flag_subset ((mem_powerset.mp hi) hs) (inr_mem_disjSum.mp h)
    rw [encoded_flag _ _ hj]
    ring

theorem Fits.cover (h : Fits F r a) (hr : 0 < r)
    (hc : SupClosed (↑F : Set (Finset α))) (hm : Margin F k) (hk : 0 < k) :
    BalancedCover (F.image double) (envelope F r a) (encoded F r a) k (2 ^ (2 * r)) := by
  refine ⟨double_closed hc, envelope_closed hc _ _, envelope_contains _ _ _, hm.double hk,
    encoded_subset _ _ _, h.balanced, envelope_cost _ _ _, ?_⟩
  rw [card_image_of_injective _ double_inj, encoded_card]
  exact Nat.le_mul_of_pos_right _ (by omega)

end Frankl
