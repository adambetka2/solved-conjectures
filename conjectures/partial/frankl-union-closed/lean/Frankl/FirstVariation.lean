module

public import Frankl.FormAlgebra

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

def Admissible (F : Finset (Finset α)) (w v : Finset (Finset α) → ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, 0 < t → t ≤ b → Represents F (w + t • v)

theorem Minimum.first (h : Minimum F w) (had : Admissible F w v) :
    0 ≤ form F v w := by
  obtain ⟨b, hb, had⟩ := had
  by_contra! hneg
  let c := |form F v v| + 1
  have hc : 0 < c := by unfold c; positivity
  let t := min b (-form F v w / c)
  have ht : 0 < t := lt_min hb (div_pos (neg_pos.mpr hneg) hc)
  have he : t * form F v v ≤ -form F v w := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) ((le_div_iff₀ hc).mp (min_le_right _ _))
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hv := h.minimal _ (had t ht (min_le_left _ _))
  rw [expansion] at hv
  have hx : 2 * form F v w + t * form F v v < 0 := by linarith
  nlinarith [mul_neg_of_pos_of_neg ht hx]

theorem Minimum.second (h : Minimum F w) (had : Admissible F w v)
    (he : form F v w = 0) : 0 ≤ form F v v := by
  obtain ⟨b, hb, had⟩ := had
  have hv := h.minimal _ (had b hb le_rfl)
  rw [expansion, he, mul_zero, add_zero, le_add_iff_nonneg_right] at hv
  exact nonneg_of_mul_nonneg_right hv (sq_pos_of_pos hb)

theorem Minimum.strict (h : Minimum F w) (had : Admissible F w v)
    (he : form F v v < 0) : 0 < form F v w := by
  exact lt_of_le_of_ne (h.first had) (fun hh => he.not_ge (h.second had hh.symm))

theorem Represents.segment (h : Represents F w) (h' : Represents F v) :
    Admissible F w (v - w) := by
  refine ⟨1, zero_lt_one, fun t ht he => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro G
    change 0 ≤ w G + t * (v G - w G)
    have h₁ : 0 ≤ w G := h.1.1 _
    have h₂ : 0 ≤ v G := h'.1.1 _
    nlinarith [mul_nonneg (sub_nonneg.mpr he) h₁]
  · intro G
    change w G + t * (v G - w G) ≤ 1
    have h₁ : w G ≤ 1 := h.1.2 _
    have h₂ : v G ≤ 1 := h'.1.2 _
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h₁)]
  · intro A ha
    rw [load_add, load_smul, load_sub, h.2 _ ha, h'.2 _ ha]
    ring

theorem Minimum.linear (h : Minimum F w) (hv : Represents F v) :
    form F w w ≤ form F v w := by
  have := h.first (h.cover.segment hv)
  rwa [form_sub, sub_nonneg] at this

end Mixture

end Frankl
