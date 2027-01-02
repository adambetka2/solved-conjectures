module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace BlockingEnergy

lemma cube_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

lemma cube_add_sharp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 3 ≤ 2 * a ^ 3 + 12 * b ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - 2 * b)), mul_nonneg ha (sq_nonneg (a - 2 * b)),
    mul_nonneg hb (sq_nonneg (a - 2 * b)), mul_nonneg ha (sq_nonneg (a - 3 * b)),
    mul_nonneg hb (sq_nonneg (a - 3 * b)), pow_nonneg ha 3, pow_nonneg hb 3,
    mul_nonneg ha (sq_nonneg b), mul_nonneg hb (sq_nonneg a)]

section Transfer
variable {α β κ E : Type*} [DecidableEq β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def centre (I : Finset κ) (v : κ → E) : E := (I.card : ℝ)⁻¹ • ∑ i ∈ I, v i

lemma variance {I : Finset κ} (hI : I.Nonempty) (v : κ → E) :
    ∑ i ∈ I, ‖v i - centre I v‖ ^ 2 + I.card * ‖centre I v‖ ^ 2 = ∑ i ∈ I, ‖v i‖ ^ 2 := by
  have hc : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_ne_zero
  have s : ∑ i ∈ I, v i = (I.card : ℝ) • centre I v := by
    rw [centre, smul_smul, mul_inv_cancel₀ hc, one_smul]
  simp only [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  rw [← Finset.mul_sum, ← sum_inner, s, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

lemma regroup {Λ : Finset α} {I : Finset κ} {Ω : Finset β} {q : α → κ → β}
    (hq : ∀ P ∈ Λ, ∀ i ∈ I, q P i ∈ Ω) (f : β → ℝ) :
    ∑ P ∈ Λ, ∑ i ∈ I, f (q P i) =
      ∑ y ∈ Ω, (((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card : ℝ) * f y := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun z : α × κ => q z.1 z.2)
    (fun z hz => hq _ (Finset.mem_product.1 hz).1 _ (Finset.mem_product.1 hz).2)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2], Finset.sum_const,
    nsmul_eq_mul]

variable {Λ : Finset α} {I : Finset κ} {Ω : Finset β} {q : α → κ → β} {e : β → ℝ} {v : α → κ → E}
  {w : ℝ}

theorem square_transfer (hI : I.Nonempty) (hq : ∀ P ∈ Λ, ∀ i ∈ I, q P i ∈ Ω)
    (hv : ∀ P ∈ Λ, ∀ i ∈ I, ‖v P i‖ = e (q P i)) :
    ∑ P ∈ Λ, (w * I.card * ‖centre I (v P)‖ ^ 2 + w * ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2) +
      ∑ y ∈ Ω, (1 - w * ((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card) * e y ^ 2 =
        ∑ y ∈ Ω, e y ^ 2 := by
  have a : ∑ P ∈ Λ, (w * I.card * ‖centre I (v P)‖ ^ 2 +
      w * ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2) = w * ∑ P ∈ Λ, ∑ i ∈ I, e (q P i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP => ?_
    have s : ∑ i ∈ I, e (q P i) ^ 2 = ∑ i ∈ I, ‖v P i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [hv P hP i hi]
    have t := variance hI (v P)
    rw [s, ← t]
    ring
  rw [a, regroup hq fun y => e y ^ 2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

variable (hw : 0 ≤ w)
  (hm : ∀ y ∈ Ω, w * ((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card ≤ 1)
include hw hm

theorem square_le (hI : I.Nonempty) (hq : ∀ P ∈ Λ, ∀ i ∈ I, q P i ∈ Ω)
    (hv : ∀ P ∈ Λ, ∀ i ∈ I, ‖v P i‖ = e (q P i)) :
    ∑ P ∈ Λ, w * I.card * ‖centre I (v P)‖ ^ 2 ≤ ∑ y ∈ Ω, e y ^ 2 := by
  rw [← square_transfer (w := w) hI hq hv, Finset.sum_add_distrib, add_assoc]
  refine le_add_of_nonneg_right (add_nonneg (Finset.sum_nonneg fun P _ =>
    mul_nonneg hw (Finset.sum_nonneg fun i _ => sq_nonneg _)) (Finset.sum_nonneg fun y hy => ?_))
  exact mul_nonneg (by linarith [hm y hy]) (sq_nonneg _)

theorem cube_transfer {δ : ℝ} (hI : I.Nonempty) (hq : ∀ P ∈ Λ, ∀ i ∈ I, q P i ∈ Ω)
    (hv : ∀ P ∈ Λ, ∀ i ∈ I, ‖v P i‖ = e (q P i)) (he : ∀ y ∈ Ω, 0 ≤ e y) (hδ : ∀ y ∈ Ω, e y ≤ δ) :
    ∑ y ∈ Ω, e y ^ 3 ≤ ∑ P ∈ Λ, 4 * (w * I.card) * ‖centre I (v P)‖ ^ 3 +
      8 * δ * (∑ y ∈ Ω, e y ^ 2 - ∑ P ∈ Λ, w * I.card * ‖centre I (v P)‖ ^ 2) := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have a : ∑ y ∈ Ω, e y ^ 3 = w * ∑ P ∈ Λ, ∑ i ∈ I, e (q P i) ^ 3 +
      ∑ y ∈ Ω, (1 - w * ((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card) * e y ^ 3 := by
    rw [regroup hq fun y => e y ^ 3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have b : ∑ y ∈ Ω, (1 - w * ((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card) * e y ^ 3 ≤
      8 * δ * ∑ y ∈ Ω, (1 - w * ((Λ ×ˢ I).filter fun z => q z.1 z.2 = y).card) * e y ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have h₁ := hm y hy
    have h₂ := he y hy
    have h₃ := hδ y hy
    have h₄ : e y ^ 3 ≤ 8 * δ * e y ^ 2 := by nlinarith [sq_nonneg (e y)]
    nlinarith [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 h₁)]
  have c : ∀ P ∈ Λ, ∑ i ∈ I, e (q P i) ^ 3 ≤ 4 * I.card * ‖centre I (v P)‖ ^ 3 +
      8 * δ * ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2 := by
    intro P hP
    have n : ‖centre I (v P)‖ ≤ δ := by
      rw [centre, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
        (hv P hP i hi).le.trans (hδ _ (hq P hP i hi))).trans ?_)
      simp
    have d : ∀ i ∈ I, e (q P i) ^ 3 ≤ 4 * ‖centre I (v P)‖ ^ 3 +
        8 * δ * ‖v P i - centre I (v P)‖ ^ 2 := by
      intro i hi
      have h₁ : ‖v P i‖ ≤ ‖centre I (v P)‖ + ‖v P i - centre I (v P)‖ := by
        have := norm_add_le (centre I (v P)) (v P i - centre I (v P))
        rwa [add_sub_cancel] at this
      have h₂ : ‖v P i - centre I (v P)‖ ≤ 2 * δ := by
        have := norm_sub_le (v P i) (centre I (v P))
        have := hδ _ (hq P hP i hi)
        rw [← hv P hP i hi] at this
        linarith
      rw [← hv P hP i hi]
      have h₃ := (pow_le_pow_left₀ (norm_nonneg _) h₁ 3).trans
        (cube_add (norm_nonneg _) (norm_nonneg _))
      nlinarith [sq_nonneg ‖v P i - centre I (v P)‖, mul_le_mul_of_nonneg_right h₂
        (sq_nonneg ‖v P i - centre I (v P)‖)]
    refine (Finset.sum_le_sum d).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have f := square_transfer (w := w) hI hq hv
  rw [Finset.sum_add_distrib] at f
  have g := mul_le_mul_of_nonneg_left (Finset.sum_le_sum c) hw
  have g₂ : ∑ P ∈ Λ, 8 * δ * ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2 =
      8 * δ * ∑ P ∈ Λ, ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2 := by rw [Finset.mul_sum]
  rw [Finset.sum_add_distrib, g₂, mul_add] at g
  have h : w * ∑ P ∈ Λ, 4 * (I.card : ℝ) * ‖centre I (v P)‖ ^ 3 =
      ∑ P ∈ Λ, 4 * (w * I.card) * ‖centre I (v P)‖ ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun P _ => by ring
  have k : ∑ P ∈ Λ, w * ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2 =
      w * ∑ P ∈ Λ, ∑ i ∈ I, ‖v P i - centre I (v P)‖ ^ 2 := by rw [Finset.mul_sum]
  rw [h] at g
  rw [k] at f
  have f₂ := congrArg (fun z => 8 * δ * z) f
  simp only [mul_add] at f₂
  rw [a]
  linarith

end Transfer

theorem descent {X T D : ℕ → ℝ} {B δ ε : ℝ} {J : ℕ} (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hX : ∀ i, 0 ≤ X i) (hT : ∀ i, 0 ≤ T i) (hTX : ∀ i, T i ≤ δ * X i)
    (hD : ∀ i < J, 0 ≤ D i)
    (a : ∀ i < J, X (i + 1) + D i ≤ X i + B * T i)
    (b : ∀ i < J, T i ≤ 8 / 9 * T (i + 1) + ε * T i + 8 * δ * D i)
    (hε : ε ≤ 1 / 90) (hs : 320 * (B * δ) ≤ 1) :
    X J ≤ (1 + 200 * (B * δ)) * X 0 ∧ ∑ i ∈ Finset.range J, D i ≤ 2 * X 0 := by
  have s₁ : X J + ∑ i ∈ Finset.range J, D i ≤ X 0 + B * ∑ i ∈ Finset.range J, T i := by
    have h : ∀ n ≤ J, X n + ∑ i ∈ Finset.range n, D i ≤ X 0 + B * ∑ i ∈ Finset.range n, T i := by
      intro n
      induction n with
      | zero => intro; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith [ih (by omega), a n (by omega)]
    exact h J le_rfl
  have s₂ : ∑ i ∈ Finset.range J, T i ≤ 8 / 9 * ∑ i ∈ Finset.range J, T (i + 1) +
      ε * ∑ i ∈ Finset.range J, T i + 8 * δ * ∑ i ∈ Finset.range J, D i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => b i (Finset.mem_range.1 hi)
  have s₃ : ∑ i ∈ Finset.range J, T (i + 1) ≤ ∑ i ∈ Finset.range J, T i + T J := by
    have := Finset.sum_range_succ' T J
    rw [Finset.sum_range_succ] at this
    linarith [hT 0]
  set S := ∑ i ∈ Finset.range J, T i
  set Q := ∑ i ∈ Finset.range J, D i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hT i
  have t₁ : ε * S ≤ 1 / 90 * S := mul_le_mul_of_nonneg_right hε hS
  have t₂ : δ * Q ≤ δ * (X 0 - X J + B * S) := mul_le_mul_of_nonneg_left (by linarith) hδ
  have t₃ : B * δ * S ≤ 1 / 320 * S := mul_le_mul_of_nonneg_right (by linarith) hS
  have t₄ : 0 ≤ δ * X J := mul_nonneg hδ (hX J)
  have t₅ : S ≤ 20 * δ * (X J + 8 * X 0) := by nlinarith [hTX J, mul_nonneg hδ (hX 0)]
  have t₆ : B * S ≤ 20 * (B * δ) * (X J + 8 * X 0) := by
    calc B * S ≤ B * (20 * δ * (X J + 8 * X 0)) := mul_le_mul_of_nonneg_left t₅ hB
      _ = _ := by ring
  have t₇ : 20 * (B * δ) * (X J + 8 * X 0) ≤ 1 / 16 * (X J + 8 * X 0) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [hX J, hX 0])
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i hi => hD i (Finset.mem_range.1 hi)
  have t₈ : X J ≤ 2 * X 0 := by linarith [hX 0]
  refine ⟨?_, by linarith [hX J]⟩
  have t₉ : 20 * (B * δ) * (X J + 8 * X 0) ≤ 20 * (B * δ) * (10 * X 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end BlockingEnergy
