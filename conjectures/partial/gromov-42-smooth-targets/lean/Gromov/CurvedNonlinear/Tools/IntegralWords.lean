module

public import Gromov.CurvedNonlinear.Tools.HorizontalCore

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q m : ℕ} {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Fin m → Derivation ℚ A A) (B : Subring A)

def wordRing : ℕ → Subring A
  | 0 => B
  | k+1 =>
      { carrier := {x | x ∈ wordRing k ∧ ∀ i, D i x ∈ wordRing k}
        zero_mem' := ⟨Subring.zero_mem _,fun i => by rw [map_zero]; exact Subring.zero_mem _⟩
        one_mem' := ⟨Subring.one_mem _,fun i => by rw [Derivation.map_one_eq_zero]; exact Subring.zero_mem _⟩
        add_mem' := fun {x y} hx hy =>
          ⟨Subring.add_mem _ hx.1 hy.1,fun i => by
            rw [map_add]; exact Subring.add_mem _ (hx.2 i) (hy.2 i)⟩
        neg_mem' := fun {x} hx => ⟨Subring.neg_mem _ hx.1,fun i => by
          rw [map_neg]; exact Subring.neg_mem _ (hx.2 i)⟩
        mul_mem' := fun {x y} hx hy =>
          ⟨Subring.mul_mem _ hx.1 hy.1,fun i => by
            rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
            exact Subring.add_mem _ (Subring.mul_mem _ hx.1 (hy.2 i))
              (Subring.mul_mem _ hy.1 (hx.2 i))⟩ }

lemma wordRing_succ (k : ℕ) {x : A} :
    x ∈ wordRing D B (k+1) ↔ x ∈ wordRing D B k ∧ ∀ i, D i x ∈ wordRing D B k := by
  rw [wordRing]
  rfl

theorem finite_words (k : ℕ) (x : A) :
    x ∈ wordRing D B k ↔ ∀ l, l.length ≤ k → repeatD D l x ∈ B := by
  induction k generalizing x with
  | zero =>
    rw [wordRing]
    constructor
    · intro h l hl; rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]; exact h
    intro h; exact h [] le_rfl
  | succ k ih =>
    rw [wordRing_succ]
    constructor
    · rintro ⟨hx,h⟩ l hl
      cases l with
      | nil => exact (ih _).mp hx [] (Nat.zero_le _)
      | cons i l => exact (ih _).mp (h i) l (Nat.le_of_succ_le_succ hl)
    intro h
    exact ⟨(ih _).mpr fun l hl => h l (hl.trans (Nat.le_succ _)),
      fun i => (ih _).mpr fun l hl => h (i::l) (Nat.succ_le_succ hl)⟩

def integralWords := ⨅ k, wordRing D B k

lemma all_words (x : A) : x ∈ integralWords D B ↔ ∀ l, repeatD D l x ∈ B := by
  rw [integralWords,Subring.mem_iInf]
  exact ⟨fun h l => (finite_words D B _ _).mp (h l.length) l le_rfl,
    fun h k => (finite_words D B _ _).mpr fun l _ => h l⟩

lemma words_closed (i : Fin m) {x : A} (h : x ∈ integralWords D B) :
    D i x ∈ integralWords D B :=
  (all_words _ _ _).mpr fun l => (all_words _ _ _).mp h (i::l)

lemma words_tracked {u : Pol n q →+* A} {w : Fin m → Fin n → A} (h : tracked D u w)
    (hu : ∀ f, u f ∈ B) (hw : ∀ i j, w i j ∈ integralWords D B) (f : Pol n q) :
    u f ∈ integralWords D B := by
  rw [integralWords,Subring.mem_iInf]
  intro k
  induction k generalizing f with
  | zero => rw [wordRing]; exact hu f
  | succ k ih =>
    rw [wordRing_succ]
    refine ⟨ih f,fun i => ?_⟩
    rw [h i f]
    exact Subring.sum_mem _ fun j _ =>
      Subring.mul_mem _ (Subring.mem_iInf.mp (hw i j) k) (ih _)

lemma words_horizontal {u : Pol m q →+* A} (h : ∀ i f, D i (u f) = u (horizontal q i f))
    (hu : ∀ f, u f ∈ B) (f : Pol m q) : u f ∈ integralWords D B := by
  rw [all_words]
  intro l
  induction l generalizing f with
  | nil => exact hu f
  | cons i l ih => rw [repeatD,h]; exact ih _

end Gromov.CurvedNonlinear.Characteristic.Simple
end
