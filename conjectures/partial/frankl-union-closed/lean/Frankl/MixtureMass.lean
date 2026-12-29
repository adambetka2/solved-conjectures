module

public import Frankl.SplitExclusion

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

theorem Represents.sum (hw : Represents F w) (f : Finset α → ℝ) :
    ∑ G ∈ blocks F, w G * ∑ A ∈ G, f A = ∑ A ∈ F, f A := by
  have he (G) (hg : G ∈ blocks F) :
      ∑ A ∈ G, f A = ∑ A ∈ F, if A ∈ G then f A else 0 := by
    rw [← sum_filter]
    congr 1
    ext A
    exact ⟨fun h => mem_filter.mpr ⟨(mem_blocks.mp hg).1 h, h⟩, fun h => (mem_filter.mp h).2⟩
  refine Eq.trans (sum_congr rfl fun G hg => congrArg (w G * ·) (he G hg)) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => ?_
  have h := hw.2 A ha
  unfold loadAt at h
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, h, one_mul]

theorem Represents.total (hw : Represents F w) :
    ∑ G ∈ blocks F, w G * G.card = F.card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using hw.sum (fun _ => 1)

theorem Represents.degree (hw : Represents F w) (x : α) :
    ∑ G ∈ blocks F, w G * Frankl.degree G x = Frankl.degree F x := by
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Frankl.degree]
    using hw.sum (fun A => if x ∈ A then 1 else 0)

noncomputable def upperMass (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ)
    (x : α) : ℝ := ∑ G ∈ (blocks F).filter (x ∈ ground ·), w G * G.card

noncomputable def signMass (G : Finset (Finset α)) (x : α) : ℝ :=
  2 * (if x ∈ ground G then (G.card : ℝ) else 0) - G.card

theorem Represents.signed (hw : Represents F w) (x : α) :
    ∑ G ∈ blocks F, w G * signMass G x = 2 * upperMass F w x - F.card := by
  unfold signMass upperMass
  simp only [mul_sub, mul_left_comm (w _) 2, sum_sub_distrib, hw.total, mul_ite, mul_zero,
    ← mul_sum, ← sum_filter]

end Mixture

end Frankl
