module

public import Frankl.EraseBalance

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

def avoiding (D : Finset (Finset α)) (T : Finset α) :=
  D.filter fun A => A ∩ T = ∅

theorem Deepest.local_gap (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : T ⊆ ground F \ W) (hn : T.Nonempty) (hf : F.card ≤ 2 * (avoiding F T).card) :
    ∃ L ∈ traces F W, ¬ Blank (lifts F W L) T ∧ (avoiding (lifts F W L) T).Nonempty ∧
      (¬ Clears (lifts F W L) T ∨ (lifts F W L).card < 2 * (avoiding (lifts F W L) T).card) := by
  classical
  have he : ∑ B ∈ F, weight (part F W B) T <
      ∑ B ∈ F, (2 : ℝ) * (if B ∩ T = ∅ then 1 else 0) := by
    refine lt_of_lt_of_le (hw.light hc hs hn) ?_
    rw [← mul_sum, sum_boole]
    exact_mod_cast hf
  rw [← fibre_sum F W, ← fibre_sum F W (fun B => (2 : ℝ) *
    (if B ∩ T = ∅ then 1 else 0))] at he
  obtain ⟨L, hl, hh⟩ := exists_lt_of_sum_lt he
  let D := lifts F W L
  have hw' : ∑ A ∈ D, weight (part F W A) T = D.card * weight D T := by
    rw [sum_congr rfl (g := fun _ => weight D T) (fun A ha => by rw [part_eq ha]),
      sum_const, nsmul_eq_mul]
  rw [hw', ← mul_sum, sum_boole] at hh
  change (D.card : ℝ) * weight D T < 2 * (avoiding D T).card at hh
  have hp : (0 : ℝ) ≤ weight D T := by
    unfold weight
    split <;> split <;> norm_num
  have hp' := (mul_nonneg (Nat.cast_nonneg _) hp).trans_lt hh
  have ha : ¬ Blank D T := by
    intro h
    have he : (avoiding D T).card = D.card := card_filter_eq_iff.mpr h
    rw [he] at hh
    simp [weight, h, h.clears] at hh
    linarith
  refine ⟨L, hl, ha, card_pos.mp ?_, or_iff_not_imp_left.mpr ?_⟩
  · have hh' : (0 : ℝ) < (avoiding D T).card := by linarith
    exact Nat.cast_pos.mp hh'
  · intro hn'
    have h : Clears D T := not_not.mp hn'
    rw [show weight D T = 1 by simp [weight, ha, h], mul_one] at hh
    exact_mod_cast hh

theorem avoiding_point (D : Finset (Finset α)) (x : α) :
    (avoiding D {x}).card + degree D x = D.card := by
  have he : avoiding D {x} = D.filter fun A => x ∉ A := by
    ext A
    by_cases h : x ∈ A
    · simp [avoiding, h]
    · simp [avoiding, inter_singleton_of_notMem h, h]
  rw [he, add_comm]
  exact card_filter_add_card_filter_not _

theorem avoided_point (ha : A ∈ avoiding D {x}) : x ∉ A := by
  intro hx
  have := (mem_filter.mp ha).2
  rw [inter_singleton_of_mem hx] at this
  simp at this

theorem unpaired_low (hs : D.card < 2 * (avoiding D {x}).card) :
    ∃ A ∈ D, x ∉ A ∧ insert x A ∉ D := by
  by_contra! h
  have he : (avoiding D {x}).card ≤ degree D x := by
    refine card_le_card_of_injOn (insert x) ?_ ?_
    · intro A ha
      exact mem_filter.mpr ⟨h A (mem_filter.mp ha).1 (avoided_point ha), mem_insert_self _ _⟩
    · intro A ha B hb h
      simpa only [erase_insert (avoided_point ha), erase_insert (avoided_point hb)] using
        congrArg (·.erase x) h
  have := avoiding_point D x
  omega

theorem Deepest.unpaired (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hx : x ∈ ground F \ W) (hp : 2 * degree F x ≤ F.card) :
    ∃ L ∈ traces F W, ∃ A ∈ lifts F W L, ∃ B ∈ lifts F W L, x ∉ A ∧ x ∈ B ∧
      (insert x A ∉ F ∨ B.erase x ∉ F) := by
  have h := avoiding_point F x
  obtain ⟨L, hl, hb, ⟨M, hm⟩, hd⟩ := hw.local_gap hc (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by omega)
  have hn := (mem_sdiff.mp hx).2
  rcases hd with hd | hd
  · unfold Clears at hd
    push Not at hd
    obtain ⟨B, hb, hn'⟩ := hd
    rw [sdiff_singleton_eq_erase] at hn'
    have he : x ∈ B := by
      by_contra h
      rw [erase_eq_of_notMem h] at hn'
      exact hn' hb
    refine ⟨L, hl, M, (mem_filter.mp hm).1, B, hb, avoided_point hm, he, .inr ?_⟩
    intro hu
    apply hn'
    refine mem_lifts.mpr ⟨hu, ?_⟩
    rw [erase_inter, (mem_lifts.mp hb).2, erase_eq_of_notMem (fun hx => hn (trace_sub hl hx))]
  · obtain ⟨A, ha, hn', hu⟩ := unpaired_low hd
    have he : ∃ B ∈ lifts F W L, x ∈ B := by
      by_contra! he
      exact hb (fun B hh => inter_singleton_of_notMem (he B hh))
    obtain ⟨B, hb, hx⟩ := he
    refine ⟨L, hl, A, ha, B, hb, hn', hx, .inl ?_⟩
    intro hv
    exact hu (mem_lifts.mpr ⟨hv, by rw [inter_insert, ite_eq_right hn, (mem_lifts.mp ha).2]⟩)

end Refinement

end Frankl
