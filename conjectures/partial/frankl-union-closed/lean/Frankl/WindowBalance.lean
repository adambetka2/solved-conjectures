module

public import Frankl.WindowDegrees

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window


def project : Point → P ⊕ Z
  | .inl (.inl i) => .inl i
  | .inl (.inr _) => .inl (.inr 0)
  | .inr j => .inr j

def missing (S : Finset (P ⊕ Z)) := univ.filter fun x => project x ∉ S

def right := source.image missing

theorem missing_inj : Function.Injective missing := by
  intro A B he
  ext i
  have hp : ∃ x, project x = i := by
    cases i with
    | inl i => exact ⟨.inl (.inl i), rfl⟩
    | inr j => exact ⟨.inr j, rfl⟩
  obtain ⟨x, rfl⟩ := hp
  simpa [missing] using not_congr ((congrArg (fun S => x ∈ S) he).to_iff)

attribute [local irreducible] left inputs source base branches branch

theorem right_closed : SupClosed (↑right : Set (Finset Point)) := by
  intro A ha B hb
  obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨_,source_inter hs hr, ?_⟩
  ext x
  simp [missing]
  tauto

theorem same_size : left.card = right.card := by
  rw [right, card_image_of_injective _ missing_inj, left_card, source_card]

theorem paired (x : Point) :
    degree source (project x) + degree right x = source.card := by
  rw [degree, degree, right, filter_image, card_image_of_injective _ missing_inj]
  simp only [missing, mem_filter, mem_univ, true_and]
  exact card_filter_add_card_filter_not _

theorem first_count (i : P) :
    degree source (.inl i) = 2^103 + 2^98 - 1 := by
  rw [source_degree, base_first]
  simp only [branch_first, ← sum_mul, weights, P, Z, Fintype.card_sum, Fintype.card_fin]
  norm_num

theorem last_count (i : Z) : degree source (.inr i) = 2^97 := by
  rw [source_degree, base_second]
  simp only [branch_second, sum_ite_eq, mem_univ, ite_true, zero_add]

theorem matching (x : Point) : degree left x = degree source (project x) := by
  rw [show left = base T ∪ inputs from by unfold left; rfl, degree_add left_split]
  cases x with
  | inl i =>
    rw [base_first, inputs_first]
    cases i <;> simp only [project, first_count, T, P, Z, Fintype.card_sum,
      Fintype.card_fin] <;> norm_num
  | inr i => rw [base_second, zero_add, inputs_second, project, last_count]

theorem balanced : EqualPair left right := by
  have hl : left.Nonempty := card_pos.mp (by rw [left_card]; norm_num)
  refine ⟨hl, card_pos.mp (same_size ▸ card_pos.mpr hl), left_closed, right_closed,
    same_size, fun x _ => ?_⟩
  rw [matching, paired, source_card, left_card]

end Window

end Frankl
