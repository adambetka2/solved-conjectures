module

public import Frankl.Incidence

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

def project (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.image fun A => A.erase x

def pairs (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.memberSubfamily x ∩ F.nonMemberSubfamily x

@[simp] theorem mem_pairs : A ∈ pairs F x ↔ A ∈ F ∧ x ∉ A ∧ insert x A ∈ F := by
  simp only [pairs, mem_inter, mem_memberSubfamily, mem_nonMemberSubfamily]
  tauto

theorem pairs_absorb (hc : SupClosed (↑F : Set (Finset α))) (ha : A ∈ pairs F x)
    {B : Finset α} (hb : B ∈ F) (hx : x ∉ B) : A ∪ B ∈ pairs F x := by
  obtain ⟨ha', hxa, ha''⟩ := mem_pairs.mp ha
  exact mem_pairs.mpr ⟨hc ha' hb, by simp [hx, hxa], by rw [← insert_union]; exact hc ha'' hb⟩

theorem pairs_closed (hc : SupClosed (↑F : Set (Finset α))) (x : α) :
    SupClosed (↑(pairs F x) : Set (Finset α)) := by
  intro A ha B hb
  exact pairs_absorb hc ha (mem_pairs.mp hb).1 (mem_pairs.mp hb).2.1

theorem project_closed (hc : SupClosed (↑F : Set (Finset α))) (x : α) :
    SupClosed (↑(project F x) : Set (Finset α)) := by
  intro A ha B hb
  obtain ⟨U, hu, rfl⟩ := mem_image.mp ha
  obtain ⟨V, hv, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨U ∪ V, hc hu hv, erase_union_distrib _ _ _⟩

theorem project_ground (F : Finset (Finset α)) (x : α) :
    ground (project F x) = (ground F).erase x := by
  ext y
  simp only [mem_ground, project, mem_image, mem_erase]
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hy⟩
    exact ⟨(mem_erase.mp hy).1, B, hB, mem_of_mem_erase hy⟩
  · rintro ⟨hne, B, hB, hy⟩
    exact ⟨B.erase x, ⟨B, hB, rfl⟩, mem_erase.mpr ⟨hne, hy⟩⟩

theorem project_card (F : Finset (Finset α)) (x : α) :
    (project F x).card + (pairs F x).card = F.card := by
  unfold project pairs
  rw [← memberSubfamily_union_nonMemberSubfamily, card_union_add_card_inter,
    card_memberSubfamily_add_card_nonMemberSubfamily]

theorem project_degree {y : α} (hne : y ≠ x) (F : Finset (Finset α)) :
    degree (project F x) y + degree (pairs F x) y = degree F y := by
  let G := F.filter fun A => y ∈ A
  have he : (project F x).filter (fun A => y ∈ A) = project G x := by
    unfold project
    rw [filter_image]
    simp [G, hne]
  have hp : (pairs F x).filter (fun A => y ∈ A) = pairs G x := by
    ext A
    simp [G, hne]
    tauto
  unfold degree
  rw [he, hp]
  exact project_card G x

theorem Smallest.projected (h : Smallest F) (hx : x ∈ ground F) {r : ℕ} (hr : 0 < r) :
    F.card ≤ 2 * r + (pairs F x).card +
      ∑ y ∈ (ground F).erase x, (degree F y - degree (pairs F x) y - r) := by
  have hs : (project F x).card ≤ F.card := card_image_le
  have hg : (ground (project F x)).card < (ground F).card := by
    rw [project_ground]
    exact card_erase_lt_of_mem hx
  have he : excess (project F x) r =
      ∑ y ∈ (ground F).erase x, (degree F y - degree (pairs F x) y - r) := by
    unfold excess
    rw [project_ground]
    apply sum_congr rfl
    intro y hy
    have := project_degree (mem_erase.mp hy).1 F
    omega
  rw [← he]
  have := h.capacity (project_closed h.closed x) hs (.inr hg) hr
  have := project_card F x
  omega

theorem member_card (F : Finset (Finset α)) (x : α) :
    (F.memberSubfamily x).card = degree F x := by
  unfold memberSubfamily degree
  exact card_image_of_injOn ((erase_injOn' x).mono fun _ ha => (mem_filter.mp ha).2)

theorem pairs_le (F : Finset (Finset α)) (x : α) : (pairs F x).card ≤ degree F x := by
  rw [← member_card]
  exact card_le_card inter_subset_left

theorem Smallest.projection_witness (h : Smallest F) (hx : x ∈ ground F) :
    ∃ y ∈ (ground F).erase x, F.card + 2 * degree (pairs F x) y ≤
      2 * degree F y + (pairs F x).card := by
  have hcard := project_card F x
  have hd := pairs_le F x
  have hs := h.small x
  have h5 := h.five
  have he : ∃ y, (project F x).card ≤ 2 * degree (project F x) y := by
    by_contra hn
    have hbad : Counterexample (project F x) :=
      ⟨project_closed h.closed x, ground_nonempty_of_card (by omega),
        fun y => lt_of_not_ge fun hy => hn ⟨y, hy⟩⟩
    have hw := h.width _ hbad (by have := h.rows _ hbad; omega)
    rw [project_ground] at hw
    exact (card_erase_lt_of_mem hx).not_ge hw
  obtain ⟨y, hy⟩ := he
  have hy' : y ∈ ground (project F x) := degree_pos.mp (by omega)
  rw [project_ground] at hy'
  have := project_degree (mem_erase.mp hy').1 F
  exact ⟨y, hy', by omega⟩

theorem Smallest.has_pair (h : Smallest F) (hx : x ∈ ground F) : (pairs F x).Nonempty := by
  obtain ⟨y, _, hy⟩ := h.projection_witness hx
  have := h.small y
  exact card_pos.mp (by omega)

end Frankl
