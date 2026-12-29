module

public import Frankl.SwappedPair

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

namespace Twin

variable {a b : α → ℕ} {u v : Bool}

def label (k : ℕ) (u : Bool) (i : ℕ) : Finset ℕ :=
  (range k).filter (fun j => if u then i ≤ j else i + j + 1 < k)

theorem label_mono (k : ℕ) (u : Bool) (h : i ≤ j) : label k u j ⊆ label k u i := by
  intro t ht
  simp only [label, mem_filter] at *
  split at ht <;> rename_i hh
  · rw [ite_eq_left hh]
    exact ⟨ht.1, h.trans ht.2⟩
  · rw [ite_eq_right hh]
    exact ⟨ht.1, by omega⟩

theorem label_inj (u : Bool) (hi : i < k) (hj : j < k) (he : label k u i = label k u j) :
    i = j := by
  have hc : ∀ t, t ∈ label k u i ↔ t ∈ label k u j := fun t => by rw [he]
  cases u
  · have h₁ := hc (k - (i+2))
    have h₂ := hc (k - (j+2))
    simp [label] at h₁ h₂
    omega
  · have h₁ := hc i
    have h₂ := hc j
    simp [label] at h₁ h₂
    omega

theorem label_count (hj : j < k) :
    ((range k).filter (fun i => j ∈ label k true i)).card +
    ((range k).filter (fun i => j ∈ label k false i)).card = k := by
  have ha : (range k).filter (fun i => j ∈ label k true i) = range (j+1) := by
    ext t
    simp [label]
    omega
  have hb : (range k).filter (fun i => j ∈ label k false i) = range (k-(j+1)) := by
    ext t
    simp [label]
    omega
  rw [ha, hb, card_range, card_range]
  omega

def addend (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) (i : ℕ) :
    Finset ((α × Bool) ⊕ ℕ) :=
  ((T.filter fun x => i < a x) ×ˢ {u}).disjSum (label k u i)

def shift (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) (p : Finset α × ℕ) :=
  double p.1 ∪ addend T k a u p.2

theorem payload : Sum.inl (x, v) ∈ shift T k a u (A, i) ↔
    x ∈ A ∨ (x ∈ T ∧ i < a x) ∧ v = u := by
  simp only [shift, double, addend, mem_union, inl_mem_disjSum, mem_product, mem_univ,
    and_true, mem_filter, mem_singleton]

theorem tag : Sum.inr j ∈ shift T k a u (A, i) ↔ j ∈ label k u i := by
  simp [shift, double, addend]

theorem shift_inj (F : Finset (Finset α)) (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) :
    Set.InjOn (shift T k a u) ↑(F ×ˢ range k) := by
  rintro ⟨A, i⟩ hi ⟨B, j⟩ hj he
  refine Prod.ext ?_ (label_inj u (mem_range.mp (mem_product.mp hi).2)
    (mem_range.mp (mem_product.mp hj).2) ?_)
  · ext x
    have hr := (congrArg (fun S => Sum.inl (x, !u) ∈ S) he).to_iff
    simpa [payload] using hr
  · ext t
    simpa only [tag] using (congrArg (fun S => Sum.inr t ∈ S) he).to_iff

end Twin

end Frankl
