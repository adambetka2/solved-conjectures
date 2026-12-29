module

public import Frankl.SplitCost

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

theorem lift_block (hd : D ∈ blocks F) (hg : G ∈ blocks D) : G ∈ blocks F := by
  obtain ⟨hl, hm⟩ := mem_blocks.mp hg
  exact mem_blocks.mpr ⟨hl.trans (mem_blocks.mp hd).1, hm⟩

noncomputable def replace (D G H : Finset (Finset α)) : Finset (Finset α) → ℝ :=
  atom G + atom H - atom D

theorem Pieces.loads (h : Pieces D G H) (hd : D ∈ blocks F) (A : Finset α) :
    loadAt F A (replace D G H) = 0 := by
  rw [replace, load_sub, load_add, load_atom (lift_block hd h.left),
    load_atom (lift_block hd h.right), load_atom hd, ← h.cover]
  by_cases hg : A ∈ G
  · simp [hg, disjoint_left.mp h.disjoint hg]
  simp [hg]

theorem Pieces.feasible (h : Pieces D G H) (hd : D ∈ blocks F)
    (hw : Represents F w) (hp : 0 < w D) : Admissible F w (replace D G H) := by
  have hg := lift_block hd h.left
  have hh := lift_block hd h.right
  refine ⟨w D, hp, fun t ht he => cover_of_loads ?_ ?_ ?_⟩
  · intro E
    have hn : 0 ≤ w E := hw.1.1 _
    have ha : 0 ≤ atom G E + atom H E := by
      unfold atom
      split <;> split <;> norm_num
    change 0 ≤ w E + t * (atom G E + atom H E - atom D E)
    by_cases h' : E = D
    · subst E
      rw [show atom D D = 1 by simp [atom]]
      nlinarith
    · rw [show atom D E = 0 by simp [atom, h']]
      exact add_nonneg hn (mul_nonneg ht.le (sub_nonneg.mpr ha))
  · intro E he
    have hl : E ≠ G := fun h' => he (h'.symm ▸ hg)
    have hr : E ≠ H := fun h' => he (h'.symm ▸ hh)
    have h' : E ≠ D := fun heq => he (heq.symm ▸ hd)
    simp only [replace, atom, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ite_eq_right hl,
      ite_eq_right hr, ite_eq_right h', add_zero, sub_zero, mul_zero]
    exact hw.1.2 E
  · intro A ha
    rw [load_add, load_smul, h.loads hd, hw.2 _ ha]
    ring

theorem Pieces.value (h : Pieces D G H) (hd : D ∈ blocks F)
    (w : Finset (Finset α) → ℝ) :
    form F (replace D G H) w = potential F w G + potential F w H - potential F w D := by
  rw [replace, form_sub, form_add, form_atom (lift_block hd h.left),
    form_atom (lift_block hd h.right), form_atom hd]

theorem Pieces.quadratic (h : Pieces D G H) (hd : D ∈ blocks F) :
    form F (replace D G H) (replace D G H) = 2 * (kernel G H - kernel G D - kernel H D) := by
  have hg := lift_block hd h.left
  have hh := lift_block hd h.right
  rw [replace, form_sub, form_add, form_comm F (atom G), form_comm F (atom H),
    form_comm F (atom D)]
  simp only [form_sub, form_add, form_pair hg hg, form_pair hg hh, form_pair hh hg,
    form_pair hh hh, form_pair hd hd, form_pair hg hd, form_pair hd hg, form_pair hh hd,
    form_pair hd hh, kernel_zero (mem_blocks.mp hd).2.2, kernel_zero (mem_blocks.mp hg).2.2,
    kernel_zero (mem_blocks.mp hh).2.2]
  rw [kernel_comm H G, kernel_comm D G, kernel_comm D H]
  ring

theorem Minimum.split (hw : Minimum F w) (hd : D ∈ blocks F) (hp : 0 < w D)
    (h : Pieces D G H) : potential F w D ≤ potential F w G + potential F w H := by
  have hh := hw.first (h.feasible hd hw.cover hp)
  rwa [h.value hd, sub_nonneg] at hh

end Mixture

end Frankl
