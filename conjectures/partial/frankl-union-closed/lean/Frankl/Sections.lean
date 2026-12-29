module

public import Frankl.Projection

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

def lower (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  project F x \ F.memberSubfamily x

theorem member_project (F : Finset (Finset α)) (x : α) :
    F.memberSubfamily x ⊆ project F x := by
  unfold project
  rw [← memberSubfamily_union_nonMemberSubfamily]
  exact subset_union_left

@[simp] theorem mem_lower : A ∈ lower F x ↔ A ∈ F ∧ x ∉ A ∧ insert x A ∉ F := by
  unfold lower project
  rw [← memberSubfamily_union_nonMemberSubfamily]
  simp only [mem_sdiff, mem_union, mem_memberSubfamily, mem_nonMemberSubfamily]
  tauto

theorem lower_project (F : Finset (Finset α)) (x : α) : lower F x ⊆ project F x :=
  sdiff_subset

theorem lower_down (h : SupClosed (↑F : Set (Finset α))) (ha : A ∈ lower F x)
    {B : Finset α} (hb : B ∈ project F x) (hba : B ⊆ A) : B ∈ lower F x := by
  refine mem_sdiff.mpr ⟨hb, fun hn => ?_⟩
  have hh : insert x B ∪ A ∈ F := h (mem_memberSubfamily.mp hn).1 (mem_lower.mp ha).1
  rw [insert_union, union_eq_right.mpr hba] at hh
  exact (mem_lower.mp ha).2.2 hh

theorem lower_degree {y : α} (hne : y ≠ x) (F : Finset (Finset α)) :
    degree F y + (pairs F x).card ≤
      degree (lower F x) y + degree F x + 2 * degree (pairs F x) y := by
  let R := F.memberSubfamily x
  let P := pairs F x
  have hpr : P ⊆ R := inter_subset_left
  have hp := degree_partition hpr y
  have hh := degree_partition (member_project F x) y
  have hd := project_degree hne F
  have he : degree (R \ P) y ≤ (R \ P).card := card_filter_le _ _
  have hs := card_sdiff_add_card_eq_card hpr
  have ha : R.card = degree F x := member_card F x
  change degree (lower F x) y + degree R y = _ at hh
  change degree F y + P.card ≤ degree (lower F x) y + degree F x + 2 * degree P y
  change degree (project F x) y + degree P y = _ at hd
  omega

theorem lower_surplus (h : Counterexample F) {y : α} (hne : y ≠ x) :
    2 * degree (project F x) y + 1 ≤ (project F x).card + degree (lower F x) y := by
  have := h.small x
  have := h.small y
  have := project_card F x
  have := project_degree hne F
  have := lower_degree hne F
  omega

theorem remove_through (hc : SupClosed (↑F : Set (Finset α))) (hsub : G ⊆ F)
    (hdown : ∀ A ∈ G, ∀ B ∈ F, B ⊆ A → B ∈ G)
    (y : α) {n : ℕ} (hn : n ≤ degree G y) :
    ∃ D ⊆ G, D.card = n ∧ degree D y = n ∧ SupClosed (↑(F \ D) : Set (Finset α)) := by
  induction n with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp [degree], by simpa⟩
  | succ n ih =>
    obtain ⟨D, hD, hdn, hdy, hcl⟩ := ih (by omega)
    have hdg := degree_partition hD y
    obtain ⟨A, hdA, hyA⟩ := mem_ground.mp (degree_pos.mp (show 0 < degree (G \ D) y by omega))
    obtain ⟨hAG, hAD⟩ := mem_sdiff.mp hdA
    obtain ⟨B, hb, hyb, hBA⟩ :=
      removable_below hcl (mem_sdiff.mpr ⟨hsub hAG, hAD⟩) hyA
    obtain ⟨hBF, hBD⟩ := mem_sdiff.mp hb.1
    have hBG := hdown A hAG B hBF hBA
    refine ⟨insert B D, insert_subset hBG hD, by rw [card_insert_of_notMem hBD, hdn], ?_, ?_⟩
    · change ((insert B D).filter (fun C => y ∈ C)).card = _
      unfold degree at hdy
      rw [filter_insert, ite_eq_left hyb, card_insert_of_notMem
        (show B ∉ D.filter (fun C => y ∈ C) from fun he => hBD (mem_filter.mp he).1), hdy]
    · rw [sdiff_insert]
      exact hb.2

theorem Counterexample.section (h : Counterexample F) {y : α} (hne : y ≠ x)
    {n : ℕ} (hn : (project F x).card + n ≤ 2 * degree (project F x) y + 1) :
    ∃ D ⊆ lower F x, D.card = n ∧ degree D y = n ∧
      SupClosed (↑(project F x \ D) : Set (Finset α)) := by
  have := lower_surplus h hne
  exact remove_through (project_closed h.closed x) (lower_project _ _)
    (fun _ ha _ hb => lower_down h.closed ha hb) y (by omega)

end Frankl
