module

public import Frankl.Sections

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

def joint (G : Finset (Finset α)) (T : Finset α) : Finset (Finset α) :=
  G.filter fun A => ∃ x ∈ A, ∀ B ∈ G, B ⊆ A → x ∈ B → T ⊆ B

@[simp] theorem mem_joint {T : Finset α} :
    A ∈ joint G T ↔ A ∈ G ∧ ∃ x ∈ A, ∀ B ∈ G, B ⊆ A → x ∈ B → T ⊆ B := mem_filter

theorem joint_subset {T : Finset α} (ha : A ∈ joint G T) : T ⊆ A := by
  obtain ⟨hA, x, hx, h⟩ := mem_joint.mp ha
  exact h A hA Subset.rfl hx

theorem joint_mono {T U : Finset α} (h : T ⊆ U) : joint G U ⊆ joint G T := by
  intro A ha
  obtain ⟨hA, x, hx, h'⟩ := mem_joint.mp ha
  exact mem_joint.mpr ⟨hA, x, hx, fun B hb hba hxb => h.trans (h' B hb hba hxb)⟩

theorem joint_closed (hc : SupClosed (↑G : Set (Finset α))) (T : Finset α) :
    SupClosed (↑(G \ joint G T) : Set (Finset α)) := by
  intro A ha B hb
  obtain ⟨hA, hna⟩ := mem_sdiff.mp ha
  obtain ⟨hB, hnb⟩ := mem_sdiff.mp hb
  refine mem_sdiff.mpr ⟨hc hA hB, ?_⟩
  intro h
  obtain ⟨_, x, hx, hx'⟩ := mem_joint.mp h
  rcases mem_union.mp hx with hx | hx
  · exact hna (mem_joint.mpr ⟨hA, x, hx, fun C hC hs =>
      hx' C hC (hs.trans subset_union_left)⟩)
  · exact hnb (mem_joint.mpr ⟨hB, x, hx, fun C hC hs =>
      hx' C hC (hs.trans subset_union_right)⟩)

theorem joint_minimal (hc : SupClosed (↑F : Set (Finset α)))
    {T : Finset α} (hkeep : ∀ B ∈ G, ¬ T ⊆ B → B ∈ F) (ht : T.Nonempty) :
    G \ joint G T ⊆ F := by
  intro A hA
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hA
  let S := F.filter (· ⊆ A)
  have he : ∀ x ∈ A, ∃ B ∈ S, x ∈ B := by
    intro x hx
    by_contra hb
    refine hn (mem_joint.mpr ⟨ha, x, hx, ?_⟩)
    intro B hB hba hxb
    by_contra hnt
    exact hb ⟨B, mem_filter.mpr ⟨hkeep B hB hnt, hba⟩, hxb⟩
  by_cases hta : T ⊆ A
  · obtain ⟨x, hx⟩ := ht
    obtain ⟨B, hB, _⟩ := he x (hta hx)
    obtain ⟨C, hC, hmax⟩ := S.exists_max_image card ⟨B, hB⟩
    obtain ⟨hCF, hCA⟩ := mem_filter.mp hC
    have hac : A ⊆ C := by
      intro y hy
      obtain ⟨D, hD, hyD⟩ := he y hy
      obtain ⟨hDF, hDA⟩ := mem_filter.mp hD
      have hDC : D ∪ C = C := (eq_of_subset_of_card_le subset_union_right
        (hmax _ (mem_filter.mpr ⟨hc hDF hCF, union_subset hDA hCA⟩))).symm
      exact union_eq_right.mp hDC hyD
    rwa [Subset.antisymm hac hCA]
  · exact hkeep A ha hta

theorem joint_step {D : Finset (Finset α)}
    (hd : SupClosed (↑(G \ D) : Set (Finset α))) {T : Finset α}
    (ht : D.card < (joint G T).card) :
    ∃ B ∈ joint G T, B ∉ D ∧ SupClosed (↑(G \ insert B D) : Set (Finset α)) := by
  obtain ⟨A, ha, hnd⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨hA, x, hx, h⟩ := mem_joint.mp ha
  obtain ⟨B, hb, hxb, hba⟩ := removable_below hd (mem_sdiff.mpr ⟨hA, hnd⟩) hx
  obtain ⟨hB, hbd⟩ := mem_sdiff.mp hb.1
  refine ⟨B, mem_joint.mpr ⟨hB, x, hxb, fun C hC hs => h C hC (hs.trans hba)⟩, hbd, ?_⟩
  rw [sdiff_insert]
  exact hb.2

theorem joint_trim (hc : SupClosed (↑G : Set (Finset α))) {r n : ℕ}
    (h : ∀ t < n, t < (joint G (over G (r + t))).card) :
    ∃ D ⊆ G, D.card = n ∧ SupClosed (↑(G \ D) : Set (Finset α)) ∧
      ∀ y, min n (degree G y - r) ≤ degree D y := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, rfl, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨D, hD, hd, hcl, hp⟩ := ih (fun t ht => h t (by omega))
    have hj := h n (Nat.lt_succ_self _)
    obtain ⟨B, hb, hbd, hb'⟩ := joint_step hcl (show D.card < (joint G (over G (r + n))).card by omega)
    refine ⟨insert B D, insert_subset (mem_joint.mp hb).1 hD,
      by rw [card_insert_of_notMem hbd, hd], hb', ?_⟩
    intro y
    have hpy := hp y
    by_cases hy : r + n < degree G y
    · have hyb := joint_subset hb (mem_over.mpr hy)
      unfold degree at *
      rw [filter_insert, ite_eq_left hyb, card_insert_of_notMem
        (show B ∉ D.filter (fun C => y ∈ C) from fun he => hbd (mem_filter.mp he).1)]
      omega
    · have := degree_mono (subset_insert B D) y
      omega

theorem Smallest.obstruction (h : Smallest F) (hc : SupClosed (↑G : Set (Finset α)))
    {r n : ℕ} (hr : 0 < r) (hs : 2 * r + 1 < F.card)
    (he : G.card = 2 * r + 1 + n) (hb : ∀ y, degree G y ≤ r + n) :
    ∃ t < n, (joint G (over G (r + t))).card ≤ t := by
  by_contra! hn
  obtain ⟨D, hd, hD, hcl, hp⟩ := joint_trim hc hn
  have hm := card_sdiff_add_card_eq_card hd
  have hbad : Counterexample (G \ D) := by
    refine ⟨hcl, ground_nonempty_of_card (by omega), ?_⟩
    intro y
    have := degree_partition hd y
    have := hp y
    have := hb y
    omega
  have := h.rows _ hbad
  omega

end Frankl
