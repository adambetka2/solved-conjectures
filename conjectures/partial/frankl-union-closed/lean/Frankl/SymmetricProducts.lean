module

public import Frankl.SymmetricGaps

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

open Equiv

variable [DecidableEq ι]

def sym (C : ι → Finset (Finset α)) (i : ι) :=
  pack (fun σ : Perm ι => C (σ i))

def symCover (Z : ι → ι → ι → Finset (Finset α)) (i j k : ι) :=
  pack (fun σ : Perm ι => Z (σ i) (σ j) (σ k))

theorem Buffered.control (h : Buffered C Z U) :
    Control (sym C) (symCover Z) (pack fun _ : Perm ι => U) :=
  h.toControl.product (fun σ : Perm ι => σ)

theorem Buffered.equal (h : Buffered C Z U) (i j : ι) : (sym C i).card = (sym C j).card := by
  have he : log (sym C i).card = log (sym C j).card := by
    unfold sym
    rw [pack_log (fun σ : Perm ι => h.inhabited (σ i)), pack_log (fun σ : Perm ι => h.inhabited (σ j))]
    exact same_single (fun a => log (C a).card) i j
  have hi : (0 : ℝ) < (sym C i).card := Nat.cast_pos.mpr (card_pos.mpr (h.control.inhabited i))
  have hj : (0 : ℝ) < (sym C j).card := Nat.cast_pos.mpr (card_pos.mpr (h.control.inhabited j))
  exact Nat.cast_injective (R := ℝ) (log_injOn_pos hi hj he)

theorem Buffered.frequencies (h : Buffered C Z U) (a : ι) (x : Perm ι × α) :
    2 * ∑ i, degree (sym C i) x < Fintype.card ι * (sym C a).card := by
  obtain ⟨σ, x⟩ := x
  have he : 2 * ∑ i, frequency (sym C i) (σ, x) < Fintype.card ι := by
    have hg : ∀ i, frequency (sym C i) (σ, x) = frequency (C (σ i)) x :=
      fun i => pack_frequency (J := fun τ : Perm ι => C (τ i)) (fun τ => h.inhabited (τ i)) σ x
    simp only [hg, Equiv.sum_comp σ (fun i => frequency (C i) x)]
    exact h.small x
  unfold frequency at he
  rw [sum_congr rfl (g := fun i => (degree (sym C i) (σ, x) : ℝ) / (sym C a).card)
    (fun i _ => by rw [h.equal i a])] at he
  simp only [div_eq_mul_inv, ← sum_mul] at he
  rw [← div_eq_mul_inv, ← mul_div_assoc] at he
  have hh := (div_lt_iff₀ (Nat.cast_pos.mpr <| card_pos.mpr (h.control.inhabited a))).mp he
  exact_mod_cast hh

theorem Buffered.pairs (h : Buffered C Z U) (i j : ι) (hij : i ≠ j) :
    (sym C i ⊻ sym C j).card < (sym C i).card := by
  let D := fun σ : Perm ι => C (σ i) ⊻ C (σ j)
  have he : log (pack D).card < log (sym C i).card := by
    have hd : ∀ σ, (D σ).Nonempty :=
      fun σ => sups_nonempty.mpr ⟨h.inhabited (σ i), h.inhabited (σ j)⟩
    rw [pack_log hd, sym, pack_log (fun σ : Perm ι => h.inhabited (σ i))]
    exact pair_gap (fun a => log (C a).card) (fun a b => log (C a ⊻ C b).card)
      (fun a => by rw [Mixture.sups_id (h.closed a)]) h.gap hij
  refine lt_of_le_of_lt (card_le_card (pack_sups _ _)) ?_
  apply (Nat.cast_lt (α := ℝ)).mp
  exact (log_lt_log_iff (Nat.cast_pos.mpr <| card_pos.mpr <|
    pack_nonempty (J := D) fun _ => sups_nonempty.mpr ⟨h.inhabited _, h.inhabited _⟩)
    (Nat.cast_pos.mpr <| card_pos.mpr <| h.control.inhabited i)).mp he

theorem Buffered.triples (h : Buffered C Z U) (i j k : ι)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (symCover Z i j k).card < (sym C i).card := by
  have he : log (symCover Z i j k).card < log (sym C i).card := by
    rw [symCover, pack_log (fun σ : Perm ι => h.nonempty (σ i) (σ j) (σ k)),
      sym, pack_log (fun σ : Perm ι => h.inhabited (σ i))]
    exact triple_gap h.many (fun a => log (C a).card) (fun a b c => log (Z a b c).card)
      (fun a b c => log_nonneg (Nat.one_le_cast.mpr <| card_pos.mpr (h.nonempty a b c)))
      h.high hij hik hjk
  apply (Nat.cast_lt (α := ℝ)).mp
  exact (log_lt_log_iff (Nat.cast_pos.mpr <| card_pos.mpr <| h.control.nonempty i j k)
    (Nat.cast_pos.mpr <| card_pos.mpr <| h.control.inhabited i)).mp he

theorem Buffered.separate (h : Buffered C Z U) :
    ∃ m, Separated (sym C) (symCover Z) (pack fun _ : Perm ι => U) m := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι from by have := h.many; omega)
  exact ⟨(sym C a).card, h.control, h.many, fun i => h.equal i a, h.frequencies a,
    fun i j he => (h.pairs i j he).trans_eq (h.equal i a),
    fun i j k h₁ h₂ h₃ => (h.triples i j k h₁ h₂ h₃).trans_eq (h.equal i a)⟩

end Phase

end Frankl
