module

public import Frankl.AssemblySize
public import Frankl.SymmetricProducts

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

variable {Z : ι → ι → ι → Finset (Finset α)} {m n : ℕ}

theorem power_gap (hm : 2 ≤ m) (r : ℕ) :
    ∃ n : ℕ, r * (m - 1) ^ (n + 1) < m ^ n := by
  have hp : (0 : ℝ) < ↑(m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have he : (1 : ℝ) < m / ↑(m - 1 : ℕ) := by
    rw [lt_div_iff₀ hp, one_mul]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((r : ℝ) * ↑(m - 1 : ℕ)) he
  rw [div_pow, lt_div_iff₀ (pow_pos hp _)] at hn
  refine ⟨n, ?_⟩
  rw [pow_succ', ← Nat.mul_assoc]
  exact_mod_cast hn

def allowance (t : ℕ) : ℕ := (t + 2) * (t * t) + 2 * (t * (t * t))

theorem error_small {t d e b : ℕ} (hd : d ≤ t * (t * b)) (he : e ≤ t * (t * (t * b))) :
    t * d + 2 * (d + e) ≤ allowance t * b := by
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
    (Nat.mul_le_mul_left _ <| Nat.add_le_add hd he)) ?_
  unfold allowance
  exact le_of_eq (by ring)

theorem Separated.degree_gap (h : Separated C Z U m) (n : ℕ) (x : Fin (n + 1) × α) :
    2 * (∑ i, degree (copies (C i) (n+1)) x) + m ^ n ≤
      ∑ i, (copies (C i) (n+1)).card := by
  obtain ⟨a, y⟩ := x
  simp only [copies_card, copies_degree, h.size, Nat.add_sub_cancel, ← sum_mul,
    sum_const, card_univ, smul_eq_mul]
  rw [← Nat.mul_assoc, ← Nat.succ_mul, pow_succ', ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (h.small y)

theorem Separated.counterexample (h : Separated C Z U m) :
    ∃ n : ℕ, Counterexample (assembled (fun i => copies (C i) (n+1))
      (fun i j k => copies (Z i j k) (n+1))) := by
  obtain ⟨n, hn⟩ := power_gap h.two (allowance (Fintype.card ι))
  let D := fun i => copies (C i) (n+1)
  let E := fun i j k => copies (Z i j k) (n+1)
  have he : Fintype.card ι * (Phase.doubles D).card + 2 * ((Phase.doubles D).card + (Phase.triples E).card) <
      m ^ n := (error_small (h.doubles (n+1)) (h.triples (n+1))).trans_lt hn
  refine ⟨n, (h.toControl.power _).assembled_closed, ?_, ?_⟩
  · have hm := h.many
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    have hs : D i ⊆ assembled D E :=
      fun X hx => mem_assembled.mpr (.inl (.inl (mem_singles.mpr ⟨i, hx⟩)))
    refine ground_nonempty_of_card (lt_of_lt_of_le ?_ (card_le_card hs))
    rw [show D i = copies (C i) (n+1) by rfl, copies_card, h.size]
    exact lt_of_lt_of_le h.two (Nat.le_self_pow (by omega : n + 1 ≠ 0) m)
  · intro x
    have hu := assembled_size D E
    have hv := assembled_degree D E x
    have hg : 2 * (∑ i, degree (D i) x) + m ^ n ≤ ∑ i, (D i).card := h.degree_gap n x
    change 2 * degree (assembled D E) x < (assembled D E).card
    omega

theorem Buffered.refutes (h : Buffered C Z U) : ¬ Conjecture.{u} := by
  classical
  obtain ⟨m, hm⟩ := h.separate
  obtain ⟨n, hn⟩ := hm.counterexample
  exact hn.refutes

end Phase

end Frankl
