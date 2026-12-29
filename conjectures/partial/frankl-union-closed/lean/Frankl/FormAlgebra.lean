module

public import Frankl.UnionForm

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

theorem form_add (F : Finset (Finset α)) (u v w : Finset (Finset α) → ℝ) :
    form F (u + v) w = form F u w + form F v w := by
  simp only [form, Pi.add_apply, add_mul, sum_add_distrib]

theorem form_sub (F : Finset (Finset α)) (u v w : Finset (Finset α) → ℝ) :
    form F (u - v) w = form F u w - form F v w := by
  simp only [form, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem form_smul (F : Finset (Finset α)) (u v : Finset (Finset α) → ℝ) (t : ℝ) :
    form F (t • u) v = t * form F u v := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem expansion (F : Finset (Finset α)) (w v : Finset (Finset α) → ℝ) (t : ℝ) :
    form F (w + t • v) (w + t • v) =
      form F w w + 2 * t * form F v w + t ^ 2 * form F v v := by
  rw [form_add, form_smul, form_comm F w, form_comm F v, form_add, form_smul,
    form_add, form_smul, form_comm F w v]
  ring

theorem load_add (F : Finset (Finset α)) (A : Finset α) (u v : Finset (Finset α) → ℝ) :
    loadAt F A (u + v) = loadAt F A u + loadAt F A v := by
  simp only [loadAt, Pi.add_apply, sum_add_distrib]

theorem load_sub (F : Finset (Finset α)) (A : Finset α) (u v : Finset (Finset α) → ℝ) :
    loadAt F A (u - v) = loadAt F A u - loadAt F A v := by
  simp only [loadAt, Pi.sub_apply, sum_sub_distrib]

theorem load_smul (F : Finset (Finset α)) (A : Finset α) (u : Finset (Finset α) → ℝ)
    (t : ℝ) : loadAt F A (t • u) = t * loadAt F A u := by
  simp only [loadAt, Pi.smul_apply, smul_eq_mul, mul_sum]

noncomputable def atom (G H : Finset (Finset α)) : ℝ := if H = G then 1 else 0

theorem load_atom (hg : G ∈ blocks F) (A : Finset α) :
    loadAt F A (atom G) = if A ∈ G then 1 else 0 := by
  simp [loadAt, atom, sum_ite_eq', hg]

theorem form_atom (hg : G ∈ blocks F) (w : Finset (Finset α) → ℝ) :
    form F (atom G) w = potential F w G := by
  simp [form, atom, ite_mul, sum_ite_eq', hg]

theorem potential_atom (hg : G ∈ blocks F) (H : Finset (Finset α)) :
    potential F (atom G) H = kernel H G := by
  simp [potential, atom, ite_mul, sum_ite_eq', hg]

theorem form_pair (hg : G ∈ blocks F) (hh : H ∈ blocks F) :
    form F (atom G) (atom H) = kernel G H := by
  rw [form_atom hg, potential_atom hh]

theorem cover_of_loads (hn : ∀ G, 0 ≤ w G) (ho : ∀ G ∉ blocks F, w G ≤ 1)
    (he : ∀ A ∈ F, loadAt F A w = 1) : Represents F w := by
  refine ⟨⟨hn, ?_⟩, he⟩
  intro G
  by_cases hg : G ∈ blocks F
  · obtain ⟨hs, ⟨A, ha⟩, _⟩ := mem_blocks.mp hg
    change w G ≤ 1
    rw [← he _ (hs ha)]
    exact single_le_sum (f := w) (fun _ _ => hn _) (mem_filter.mpr ⟨hg, ha⟩)
  · exact ho _ hg

end Mixture

end Frankl
