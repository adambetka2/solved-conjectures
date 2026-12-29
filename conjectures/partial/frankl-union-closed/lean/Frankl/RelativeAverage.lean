module

public import Frankl.LowerAverage

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

theorem generator_intervals (h : InfClosed (↑F : Set (Finset α))) :
    ∃ f : Finset α → Finset α,
      (∀ A ∈ F, f A ⊆ A) ∧ Set.InjOn f (↑F : Set (Finset α)) ∧
      IsLowerSet (↑(F.image f) : Set (Finset α)) ∧
      (∑ A ∈ F, (Icc (f A) A).card) ≤ (hull F).card := by
  obtain ⟨K, hk⟩ := squeeze_exists F (ground F)
  obtain ⟨f, he, hs, hc⟩ := hk.map
  have hi : Set.InjOn f (↑F : Set (Finset α)) := card_image_iff.mp (by rw [he, hk.card])
  refine ⟨f, fun _ ha => (hs _ ha).1, hi, he.symm ▸ hk.strips.lower hk.ground, ?_⟩
  have hd : (↑F : Set (Finset α)).PairwiseDisjoint (fun A => Icc (f A) A) := by
    intro A ha B hb hne
    refine disjoint_left.mpr ?_
    intro Y hy hy'
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    obtain ⟨h₃, h₄⟩ := mem_Icc.mp hy'
    exact hne (Subset.antisymm
      (hc _ (fun _ hm => h hm hb) _ ha (le_trans h₁ h₄))
      (hc _ (fun _ hm => h hm ha) _ hb (le_trans h₃ h₂)))
  rw [← card_biUnion hd]
  apply card_le_card
  intro X hx
  obtain ⟨A, ha, hh⟩ := mem_biUnion.mp hx
  exact mem_hull.mpr ⟨A, ha, (mem_Icc.mp hh).2⟩

theorem interval_budget {f : Finset α → Finset α} (hs : ∀ A ∈ F, f A ⊆ A)
    (hb : (∑ A ∈ F, (Icc (f A) A).card) ≤ (hull F).card) (hn : F.Nonempty) :
    ((∑ A ∈ F, (A.card : ℝ)) - ∑ A ∈ F, ((f A).card : ℝ)) * log 2 ≤
      F.card * (log (hull F).card - log F.card) := by
  let a := fun A => ((Icc (f A) A).card : ℝ)
  have ha : ∀ A ∈ F, 0 < a A := fun A h => by
    unfold a
    rw [card_Icc_finset (hs _ h)]
    positivity
  have hh : (∑ A ∈ F, a A) ≤ (hull F).card := by unfold a; exact_mod_cast hb
  have hp := sum_pos ha hn
  have he := log_budget F (fun _ => 1) a (by simp) (fun _ h => (ha _ h).le)
    (fun _ h _ => ha _ h) (by simpa using hn)
  simp only [one_mul, log_one, sub_zero, sum_const, nsmul_eq_mul, mul_one] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (log_le_log hp hh) le_rfl) (by positivity)))
  rw [← sum_sub_distrib, sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro A h
  unfold a
  rw [card_Icc_finset (hs _ h), Nat.cast_pow, Nat.cast_ofNat, log_pow,
    Nat.cast_sub (card_le_card (hs _ h))]

theorem relative_average (h : InfClosed (↑F : Set (Finset α))) :
    2 * (∑ A ∈ F, (A.card : ℝ)) * log 2 ≤
      F.card * (2 * log (hull F).card - log F.card) := by
  rcases F.eq_empty_or_nonempty with h₀ | h₀
  · simp [h₀]
  obtain ⟨f, hs, hi, hl, hh⟩ := generator_intervals h
  have ht := lower_average hl
  rw [sum_image hi, card_image_of_injOn hi] at ht
  have he := interval_budget hs hh h₀
  linarith

end Frankl
