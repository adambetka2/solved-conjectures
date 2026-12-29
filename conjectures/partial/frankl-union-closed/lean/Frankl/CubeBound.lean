module

public import Frankl.BlockCode

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {n : ℕ}

def slices (F : Finset (Finset α)) (n : ℕ) :=
  (univ : Finset (Fin n)).biUnion fun i => ({i} ×ˢ ground F).powerset

theorem slices_card (F : Finset (Finset α)) (n : ℕ) :
    (slices F n).card ≤ n * 2 ^ (ground F).card := by
  apply card_biUnion_le.trans
  simp [card_powerset]

theorem excluded_difference (hc : SupClosed (↑F : Set (Finset α))) (he : ∅ ∈ F)
    (hn : 0 < n) :
    excluded F n \ copies F n ⊆ reflect (places F n) (slices F n) := by
  intro R hR
  obtain ⟨hr, hne⟩ := mem_sdiff.mp hR
  obtain ⟨B, hb, rfl⟩ := mem_image.mp hr
  refine mem_image.mpr ⟨B, ?_, rfl⟩
  apply mem_biUnion.mpr
  rcases mem_faces.mp hb with rfl | ⟨P, _, Q, _, rfl⟩
  · exact ⟨⟨0, hn⟩, mem_univ _, mem_powerset.mpr (empty_subset _)⟩
  rcases eq_empty_or_nonempty P with rfl | ⟨⟨i, A⟩, ha⟩
  · exact (hne (face_zero hc he Q)).elim
  refine ⟨i, mem_univ _, mem_powerset.mpr ?_⟩
  rintro ⟨j, x⟩ hx
  obtain ⟨hplace, hl, _⟩ := mem_face.mp hx
  have heq : i = j := (mem_signature.mp (hl ha)).1
  exact mem_product.mpr ⟨mem_singleton.mpr heq.symm, (mem_product.mp hplace).2⟩

theorem excluded_bound (hc : SupClosed (↑F : Set (Finset α))) (he : ∅ ∈ F)
    (hn : 0 < n) :
    (excluded F n \ copies F n).card ≤ n * 2 ^ (ground F).card := by
  exact (card_le_card (excluded_difference hc he hn)).trans
    (card_image_le.trans (slices_card _ _))

theorem power_beats_linear {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ∃ n : ℕ, 0 < n ∧ r * n ≤ m ^ n := by
  let a := 2 * r + 1
  have ha : a ≤ m ^ a :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hm a)
  refine ⟨a + a, by unfold a; omega, ?_⟩
  rw [pow_add]
  calc
    _ = 2 * r * a := by ring
    _ ≤ a * a := Nat.mul_le_mul_right _ (by unfold a; omega)
    _ ≤ _ := Nat.mul_le_mul ha ha

theorem Counterexample.cubical (h : Counterexample F) (he : ∅ ∈ F) :
    ∃ n : ℕ, 0 < n ∧ Margin (excluded F n) (2 * F.card) := by
  obtain ⟨n, hn, hle⟩ := power_beats_linear h.size.le (4 * F.card * 2 ^ (ground F).card)
  have he' : 4 * F.card * (excluded F n \ copies F n).card ≤ (copies F n).card := by
    rw [copies_card]
    apply (Nat.mul_le_mul_left _ (excluded_bound h.closed he hn)).trans
    convert hle using 1
    ring
  have hm := (h.margin.copies n).enlarge (lt_trans (by decide : 0 < 2) h.size) he'
  rw [union_sdiff_of_subset (copies_subset_excluded _ _)] at hm
  exact ⟨n, hn, hm⟩

theorem Smallest.refutes_cube (h : Smallest F) : ¬ CubeBound.{u} := by
  intro hh
  let G := insert ∅ F
  have hg : Counterexample G := h.toCounterexample.with_empty
  obtain ⟨n, hn, hm⟩ := hg.cubical (mem_insert_self _ _)
  have hs : (places G n).Nonempty :=
    hg.used.elim fun x hx => ⟨(⟨0, hn⟩, x), mem_product.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hle⟩ := hh _ _ (places G n) (axes G n) (signature G) hs
    (fun p _ => signature_sub G n p) (h.signatures n)
  have hsub : ∀ A ∈ faces (places G n) (axes G n) (signature G), A ⊆ places G n :=
    fun _ ha => faces_sub ha
  have hd := reflect_degree hsub hx
  have hc := reflect_card hsub
  have hp := card_pos.mpr (show (faces (places G n) (axes G n) (signature G)).Nonempty from
    ⟨∅, mem_insert_self _ _⟩)
  have he : (excluded G n).card ≤ 2 * degree (excluded G n) x := by
    unfold excluded
    omega
  have hineq := Nat.mul_le_mul_left (2 * G.card) he
  rw [← Nat.mul_assoc, Nat.mul_comm (2 * G.card) 2] at hineq
  have hpos : 0 < (excluded G n).card := hc.symm ▸ hp
  have hm' := hm x
  omega

theorem conjecture_iff_cube : Conjecture.{u} ↔ CubeBound.{u} := by
  refine ⟨Conjecture.cube, ?_⟩
  intro hh
  apply conjecture_iff.mpr
  intro β _ G h
  exact h.refutes_cube hh

end Frankl
