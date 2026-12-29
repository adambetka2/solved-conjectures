module

public import Frankl.ProductGain

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

theorem potential_gap (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ)
    (D G H : Finset (Finset α)) :
    potential F w G + potential F w H - potential F w D =
    ∑ E ∈ blocks F, w E * gain D G H E := by
  unfold potential gain
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun E _ => ?_
  rw [kernel_comm G E, kernel_comm H E, kernel_comm D E]
  ring

theorem Minimum.upper (hw : Minimum F w) (hd : D ∈ blocks F) (hp : 0 < w D)
    (hi : x ∈ ground D) (hs : degree D x < D.card) :
    (F.card : ℝ) < 2 * upperMass F w x := by
  obtain ⟨G, H, h, -⟩ := slice_exists (mem_blocks.mp hd).2.2 hi hs
  have hh := sub_nonneg.mpr (hw.split hd hp h.toPieces)
  rw [potential_gap] at hh
  have hc : 0 < ∑ E ∈ blocks F, w E * signMass E x * splitCost G.card H.card := by
    refine lt_of_le_of_lt hh (sum_lt_sum ?_ ⟨D, hd, ?_⟩)
    · intro E he
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.bound (mem_blocks.mp he).2.1) (hw.cover.1.1 E)
    · rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (h.self (mem_blocks.mp hd).2.2) hp
  rw [← sum_mul, hw.cover.signed] at hc
  exact sub_pos.mp (pos_of_mul_pos_left hc h.split_pos.le)

theorem negative_pair (hw : Represents F w) (hn : form F w w < 0) :
    ∃ G ∈ blocks F, ∃ H ∈ blocks F, 0 < w G ∧ 0 < w H ∧ kernel G H < 0 := by
  by_contra! h
  apply hn.not_ge
  unfold form potential
  refine sum_nonneg fun G hg => ?_
  rcases (show 0 ≤ w G from hw.1.1 G).eq_or_lt with he | hp
  · rw [← he, zero_mul]
  refine mul_nonneg hp.le (sum_nonneg fun H hh => ?_)
  rcases (show 0 ≤ w H from hw.1.1 H).eq_or_lt with he | hq
  · rw [← he, zero_mul]
  exact mul_nonneg hq.le (h G hg H hh hp hq)

theorem active (hw : Represents F w) (hn : form F w w < 0) :
    ∃ D ∈ blocks F, 0 < w D ∧ ∃ x ∈ ground D, degree D x < D.card := by
  obtain ⟨G, hg, H, hh, hp, hq, hk⟩ := negative_pair hw hn
  have he : 1 < G.card ∨ 1 < H.card := by
    by_contra! he
    have hg' := card_pos.mpr (mem_blocks.mp hg).2.1
    have hh' := card_pos.mpr (mem_blocks.mp hh).2.1
    have hc := card_pos.mpr <| sups_nonempty.mpr
      ⟨(mem_blocks.mp hg).2.1, (mem_blocks.mp hh).2.1⟩
    unfold kernel at hk
    rw [show G.card = 1 by omega, show H.card = 1 by omega,
      Nat.cast_one, log_one, sub_zero, sub_zero] at hk
    exact hk.not_ge <| mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) <| log_nonneg <| Nat.one_le_cast.mpr hc)
  obtain ⟨D, hd, hpos, hn⟩ : ∃ D ∈ blocks F, 0 < w D ∧ 1 < D.card := by
    rcases he with he | he
    · exact ⟨G, hg, hp, he⟩
    exact ⟨H, hh, hq, he⟩
  refine ⟨D, hd, hpos, ?_⟩
  by_contra! h
  have hu (A : Finset α) (ha : A ∈ D) : A = ground D := by
    refine Subset.antisymm (mem_subset_ground ha) ?_
    intro x hx
    have he := eq_of_subset_of_card_le (filter_subset (fun A => x ∈ A) D) (h x hx)
    exact (mem_filter.mp (he.symm ▸ ha : A ∈ D.filter fun B => x ∈ B)).2
  exact hn.not_ge <| card_le_one.mpr fun A ha B hb => (hu _ ha).trans (hu _ hb).symm

theorem obstruction (hc : Counterexample F) :
    ∃ w, Minimum F w ∧ form F w w < 0 ∧
      (∃ D ∈ blocks F, 0 < w D ∧ ∃ x ∈ ground D, degree D x < D.card) ∧
      ∀ D ∈ blocks F, 0 < w D → ∀ x ∈ ground D, degree D x < D.card →
        2 * (degree F x : ℝ) < F.card ∧ (F.card : ℝ) < 2 * upperMass F w x := by
  obtain ⟨i, hi⟩ := hc.used
  obtain ⟨w, hw, hn⟩ := negative_minimum hc.closed hi (hc.small i)
  refine ⟨w, hw, hn, active hw.cover hn, fun D hd hp x hx hs => ⟨?_, hw.upper hd hp hx hs⟩⟩
  exact_mod_cast hc.small x

end Mixture

end Frankl
