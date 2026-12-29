module

public import Frankl.BooleanCover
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

variable {β : Type u} [DecidableEq β] {V : Finset β} {r : ℕ}

theorem power_closed (T : Finset α) : SupClosed (↑T.powerset : Set (Finset α)) := by
  intro L hl M hm
  exact mem_powerset.mpr (union_subset (mem_powerset.mp hl) (mem_powerset.mp hm))

theorem power_boolean (T : Finset α) : BooleanTrace T.powerset T :=
  ⟨power_closed T, shatters_of_forall_subset fun _ ht => mem_powerset.mpr ht, card_powerset _⟩

theorem neutral (D : Finset (Finset α)) : {∅} ⊻ D = D := by
  ext A
  simp

theorem force (T : Finset α) (h : D ⊆ T.powerset) (hn : D.Nonempty) :
    {T} ⊻ D = {T} := by
  ext A
  constructor
  · intro ha
    obtain ⟨L, hl, B, hb, rfl⟩ := mem_sups.mp ha
    rw [mem_singleton] at hl
    subst L
    exact mem_singleton.mpr (union_eq_left.mpr (mem_powerset.mp (h hb)))
  · intro ha
    obtain ⟨B, hb⟩ := hn
    rw [mem_singleton] at ha
    subst A
    exact mem_sups.mpr ⟨T, mem_singleton_self _, B, hb, union_eq_left.mpr (mem_powerset.mp (h hb))⟩

theorem tensor_holds {E : Finset (Finset β)} (hd : D.Nonempty) (he : E.Nonempty) :
    (tensor D E).Nonempty := by
  rw [← card_pos, tensor_card]
  exact Nat.mul_pos (card_pos.mpr hd) (card_pos.mpr he)

theorem tensor_log {E : Finset (Finset β)} (hd : D.Nonempty) (he : E.Nonempty) :
    log (tensor D E).card = log D.card + log E.card := by
  rw [tensor_card, Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr (card_pos.mpr hd).ne')
    (Nat.cast_ne_zero.mpr (card_pos.mpr he).ne')]

theorem tensor_sups (D G : Finset (Finset α)) (E H : Finset (Finset β)) :
    tensor D E ⊻ tensor G H = tensor (D ⊻ G) (E ⊻ H) := by
  ext X
  constructor
  · intro hx
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hx
    obtain ⟨A, ha, B, hb, rfl⟩ := mem_tensor.mp hl
    obtain ⟨Y, hy, W, hw, rfl⟩ := mem_tensor.mp hm
    exact mem_tensor.mpr ⟨A ∪ Y, sup_mem_sups ha hy, B ∪ W,
      sup_mem_sups hb hw, disjSum_union _ _ _ _⟩
  · intro hx
    obtain ⟨L, hl, M, hm, rfl⟩ := mem_tensor.mp hx
    obtain ⟨A, ha, B, hb, rfl⟩ := mem_sups.mp hl
    obtain ⟨Y, hy, W, hw, rfl⟩ := mem_sups.mp hm
    exact mem_sups.mpr ⟨_, mem_tensor.mpr ⟨A, ha, Y, hy, rfl⟩,
      _, mem_tensor.mpr ⟨B, hb, W, hw, rfl⟩, disjSum_union _ _ _ _⟩

theorem frequency_left {E : Finset (Finset β)} (he : E.Nonempty)
    (D : Finset (Finset α)) (x : α) : frequency (tensor D E) (.inl x) = frequency D x := by
  have hp : (0 : ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr he)
  rw [frequency, frequency, tensor_left, tensor_card, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ hp.ne']

theorem frequency_right (hd : D.Nonempty) (E : Finset (Finset β)) (x : β) :
    frequency (tensor D E) (.inr x) = frequency E x := by
  have hp : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hd)
  rw [frequency, frequency, tensor_right, tensor_card, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hp.ne']

def state (V : Finset β) (i : Fin 3) : Finset (Finset β) :=
  if i = 0 then {∅} else if i = 1 then V.powerset else {V}

omit [DecidableEq β] in
theorem state_mem (V : Finset β) (i : Fin 3) : state V i ⊆ V.powerset := by
  unfold state
  split
  · simp
  split <;> simp

omit [DecidableEq β] in
theorem state_nonempty (V : Finset β) (i : Fin 3) : (state V i).Nonempty := by
  unfold state
  split
  · simp
  split <;> simp

theorem state_closed (V : Finset β) (i : Fin 3) :
    SupClosed (↑(state V i) : Set (Finset β)) := by
  unfold state
  split
  · simp
  split
  · exact power_closed _
  · simp

end Phase

end Frankl
