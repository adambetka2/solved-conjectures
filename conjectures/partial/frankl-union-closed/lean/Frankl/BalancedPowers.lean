module

public import Frankl.Envelope

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

theorem Counterexample.with_empty (h : Counterexample F) :
    Counterexample (insert ∅ F) := by
  refine ⟨?_, h.used.mono (ground_mono (subset_insert _ _)), ?_⟩
  · intro A hA B hB
    change A ∪ B ∈ insert ∅ F
    rcases mem_insert.mp hA with rfl | ha
    · simpa using hB
    rcases mem_insert.mp hB with rfl | hb
    · simp [ha]
    · exact mem_insert_of_mem (h.closed ha hb)
  · intro x
    have he : degree (insert ∅ F) x = degree F x := by simp [degree, filter_insert]
    rw [he]
    exact lt_of_lt_of_le (h.small x) (card_le_card (subset_insert _ _))

theorem copies_empty (he : ∅ ∈ F) (n : ℕ) : ∅ ∈ copies F n := by
  refine mem_image.mpr ⟨fun _ => ∅, Fintype.mem_piFinset.mpr fun _ => he, ?_⟩
  ext ⟨i, x⟩
  simp

theorem Counterexample.large (h : Counterexample F) (n : ℕ) :
    n < (copies F n).card := by
  rw [copies_card]
  exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left h.size.le n)

theorem Counterexample.balanced_powers (h : Counterexample F) (he : ∅ ∈ F) :
    BalancedSequence.{u} := by
  obtain ⟨a, ha⟩ := h.fits
  let c := 2 ^ (2 * F.card.factorial)
  let t := 8 * F.card * c + 1
  let T := copies F t
  have hp := h.size
  have ht : 8 * F.card * c + 1 < T.card := h.large t
  have hn : 1 < T.card := by omega
  have hk : 0 < F.card := by omega
  refine ⟨2 * F.card, T.card ^ 2, by omega, Nat.pow_pos (by omega), ?_⟩
  intro n
  have hv := (ha.copies (n+1)).cover (Nat.factorial_pos _) (copies_closed h.closed)
    (h.margin.copies _) hk
  obtain ⟨hc, hm, hs, hb, hl, hu⟩ := hv.construct hk
    (show 8 * F.card * c ≤ T.card by omega) hn
    (copies_closed h.closed) (copies_empty he _) (h.margin.copies _)
  rw [card_image_of_injective _ double_inj] at hl
  have hd := lt_of_lt_of_le (h.large (n+1)) hl
  exact ⟨_, inferInstance, _, _, hc, ground_nonempty_of_card
    (lt_of_le_of_lt (by omega : 1 ≤ n + 1) hd), hm, hs, hb,
    (Nat.le_succ n).trans hd.le, hu⟩

theorem Counterexample.sequence (h : Counterexample F) : BalancedSequence.{u} :=
  h.with_empty.balanced_powers (mem_insert_self _ _)

theorem conjecture_iff_balanced : Conjecture.{u} ↔ ¬ BalancedSequence.{u} := by
  constructor
  · intro hc h
    exact h.refutes hc
  · intro hn
    apply conjecture_iff.mpr
    intro β _ G h
    exact hn h.toCounterexample.sequence

def DenseHalf (e : ℕ) : Prop :=
  ∀ (β : Type u) [DecidableEq β] (G B : Finset (Finset β)),
    SupClosed (↑G : Set (Finset β)) → (ground G).Nonempty →
    B ⊆ G → HalfOn B (ground G) → G.card ^ e ≤ B.card ^ (e + 1) →
    ∃ x, G.card ≤ 2 * degree G x

theorem conjecture_iff_dense (e : ℕ) : Conjecture.{u} ↔ DenseHalf.{u} e := by
  constructor
  · intro hc β _ G _ hg hn _ _ _
    by_contra! h
    exact (show Counterexample G from ⟨hg, hn, h⟩).refutes hc
  · intro hh
    apply conjecture_iff_balanced.mpr
    rintro ⟨k, c, hk, hp, hall⟩
    obtain ⟨β, inst, G, B, hc, hn, hm, hs, hb, hl, hu⟩ := hall (c ^ (e + 1))
    have hj : c ^ e ≤ B.card := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [← pow_succ']
      exact hl.trans hu
    have he : G.card ^ e ≤ B.card ^ (e+1) := by
      apply (Nat.pow_le_pow_left hu e).trans
      rw [Nat.mul_pow, pow_succ']
      exact Nat.mul_le_mul_right _ hj
    obtain ⟨x, hx⟩ := hh β G B hc hn hs hb he
    have ha := Nat.mul_le_mul_left k hx
    rw [← Nat.mul_assoc, Nat.mul_comm k 2] at ha
    have := hm x
    have hpos := Nat.pow_pos (n := e + 1) hp
    omega

end Frankl
