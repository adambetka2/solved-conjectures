module

public import Frankl.BalancedCover

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {r n : ℕ}

def labels (r : ℕ) := range r ×ˢ (univ : Finset Bool)

theorem labels_card (r : ℕ) : (labels r).card = 2 * r := by
  simp [labels, Nat.mul_comm]

def flag (r : ℕ) (s : ℕ × Bool) : Finset ℕ :=
  if s.2 then {s.1} else range (r + 1) \ {s.1}

theorem flag_subset {s : ℕ × Bool} (hs : s ∈ labels r) : flag r s ⊆ range (r + 1) := by
  have hj := mem_range.mp (mem_product.mp hs).1
  unfold flag
  split
  · exact singleton_subset_iff.mpr (mem_range.mpr (by omega))
  · exact sdiff_subset

theorem flag_inj : Set.InjOn (flag r) ↑(labels r) := by
  rintro ⟨i, b⟩ hi ⟨j, c⟩ hj he
  have hi' : i < r := mem_range.mp (mem_product.mp hi).1
  have hj' : j < r := mem_range.mp (mem_product.mp hj).1
  have he' := (congrArg (fun S => r ∈ S) he).to_iff
  have he'' := (congrArg (fun S => i ∈ S) he).to_iff
  cases b <;> cases c <;> simp [flag] at he' he'' ⊢ <;> omega

theorem flag_count {j : ℕ} (hj : j ∈ range (r + 1)) :
    ((labels r).filter (fun s => j ∈ flag r s)).card = r := by
  rw [labels, card_filter, sum_product]
  have he : ∀ i : ℕ, (∑ b : Bool, if j ∈ flag r (i, b) then 1 else 0) = (1 : ℕ) := by
    intro i
    by_cases h : j = i <;> simp [flag, hj, h]
  simp only [he]
  simp

theorem boost_count {a : ℕ} (ha : a ≤ r) (b : Bool) :
    ((labels r).filter (fun s => s.1 < a ∧ b = s.2)).card = a := by
  have he : (range r).filter (fun j => j < a) = range a := by
    ext j
    simp
    omega
  rw [labels, filter_product (fun j => j < a) (fun d => b = d), he, card_product, card_range]
  have hb : (univ.filter (fun d => b = d)) = {b} := by ext y; simp [eq_comm]
  rw [hb, card_singleton, Nat.mul_one]

def Fits (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) : Prop :=
  ∀ x ∈ ground F, a x ≤ r ∧
    2 * r * degree F x + a x * (F.card - degree F x) = r * F.card

theorem Counterexample.fits (h : Counterexample F) :
    ∃ a : α → ℕ, Fits F F.card.factorial a := by
  have hs : ∀ x, ∃ t, t ≤ F.card.factorial ∧
      2 * F.card.factorial * degree F x + t * (F.card - degree F x) =
        F.card.factorial * F.card := by
    intro x
    have hx := h.small x
    obtain ⟨u, hu⟩ := Nat.dvd_factorial (show 0 < F.card - degree F x by omega)
      (Nat.sub_le F.card (degree F x))
    refine ⟨(F.card - 2 * degree F x) * u, ?_, ?_⟩
    · rw [hu]
      exact Nat.mul_le_mul_right _ (by omega)
    · have he : (F.card - 2 * degree F x) * u * (F.card - degree F x) =
          F.card.factorial * (F.card - 2 * degree F x) := by rw [hu]; ring
      rw [he, Nat.mul_sub]
      have hp := Nat.mul_le_mul_left F.card.factorial hx.le
      rw [← Nat.mul_assoc F.card.factorial, Nat.mul_comm F.card.factorial 2] at hp ⊢
      omega
  choose a ha using hs
  exact ⟨a, fun x _ => ha x⟩

theorem Fits.copies {a : α → ℕ} (h : Fits F r a) (n : ℕ) :
    Fits (Frankl.copies F n) r (fun x => a x.2) := by
  rintro ⟨i, x⟩ hx
  rw [copies_ground] at hx
  obtain ⟨ha, he⟩ := h x (mem_product.mp hx).2
  refine ⟨ha, ?_⟩
  have hn : 1 ≤ n := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hc : F.card ^ n = F.card * F.card ^ (n - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel hn, pow_succ, Nat.mul_comm]
  rw [copies_card, copies_degree, hc, ← Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc,
    ← Nat.mul_assoc, ← Nat.add_mul, he]

end Frankl
