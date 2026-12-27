module

public import LangevinGap
public import SquareGap.FibreLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

section Vectors

lemma qnormSq_sub (u v : Fin 4 → ℝ) : qnormSq (u - v) = qnormSq u - 2 * qdot u v + qnormSq v := by
  unfold qnormSq qdot; simp only [Pi.sub_apply]; ring

lemma qdot_sum {ι : Type*} (s : Finset ι) (u : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    qdot u (∑ i ∈ s, f i) = ∑ i ∈ s, qdot u (f i) := by
  rw [← qdot_sum_right]; congr 1; funext k; exact Finset.sum_apply k s f

theorem field_budget {ι : Type*} [DecidableEq ι] {A B : Finset ι} (dis : Disjoint A B) (cA : A.card = 4) (cB : B.card = 2)
    (f : ι → Fin 4 → ℝ) {β l₀ l₁ t₀ t₁ : ℝ} (hf : ∀ i ∈ A ∪ B, qnormSq (f i) ≤ β ^ 2) (hl : 0 ≤ l₁)
    (ht : 0 ≤ t₁) (ratio : 5 * t₁ ≤ 7 * l₁) (hS : ∀ i ∈ A, qnormSq (∑ j ∈ A ∪ B, f j - f i) ≤ 25 * β ^ 2) :
    ∑ i ∈ A, (l₀ + l₁ * qnormSq (∑ j ∈ A ∪ B, f j - f i)) + ∑ i ∈ B, (t₀ - t₁ * qnormSq (∑ j ∈ A ∪ B, f j - f i)) ≤
      4 * (l₀ + 25 * l₁ * β ^ 2) + 2 * (t₀ - 25 * t₁ * β ^ 2) := by
  set S := ∑ j ∈ A ∪ B, f j
  set a := ∑ i ∈ A, (25 * β ^ 2 - qnormSq (S - f i))
  set b := ∑ i ∈ B, (25 * β ^ 2 - qnormSq (S - f i))
  have split : qnormSq S = ∑ i ∈ A, qdot S (f i) + ∑ i ∈ B, qdot S (f i) := by
    change qdot S S = _
    conv_lhs => rw [show qdot S S = qdot S (∑ j ∈ A ∪ B, f j) from rfl]
    rw [qdot_sum, sum_union dis]
  have a0 : 0 ≤ a := sum_nonneg fun i hi => sub_nonneg.mpr (hS i hi)
  have key : 7 / 5 * b ≤ a := by
    have e1 : a = 100 * β ^ 2 - 4 * qnormSq S + 2 * ∑ i ∈ A, qdot S (f i) - ∑ i ∈ A, qnormSq (f i) := by
      simp only [a, qnormSq_sub, sum_sub_distrib, sum_add_distrib, sum_const, cA, nsmul_eq_mul, mul_sum]
      push_cast; ring
    have e2 : b = 50 * β ^ 2 - 2 * qnormSq S + 2 * ∑ i ∈ B, qdot S (f i) - ∑ i ∈ B, qnormSq (f i) := by
      simp only [b, qnormSq_sub, sum_sub_distrib, sum_add_distrib, sum_const, cB, nsmul_eq_mul, mul_sum]
      push_cast; ring
    have h1 : ∑ i ∈ A, qnormSq (f i) ≤ 4 * β ^ 2 := by
      refine (sum_le_sum fun i hi => hf i (mem_union_left _ hi)).trans (le_of_eq ?_)
      rw [sum_const, cA, nsmul_eq_mul]; push_cast; ring
    have h2 : 0 ≤ ∑ i ∈ B, (2 / 5 * qnormSq (S - (6 : ℝ) • f i) + 13 * (β ^ 2 - qnormSq (f i))) := by
      refine sum_nonneg fun i hi => ?_
      have := hf i (mem_union_right _ hi)
      have := qnormSq_nonneg (S - (6 : ℝ) • f i)
      nlinarith
    have e3 : ∑ i ∈ B, (2 / 5 * qnormSq (S - (6 : ℝ) • f i) + 13 * (β ^ 2 - qnormSq (f i))) =
        4 / 5 * qnormSq S - 24 / 5 * ∑ i ∈ B, qdot S (f i) + 7 / 5 * ∑ i ∈ B, qnormSq (f i) + 26 * β ^ 2 := by
      have one : ∀ i, 2 / 5 * qnormSq (S - (6 : ℝ) • f i) + 13 * (β ^ 2 - qnormSq (f i)) =
          2 / 5 * qnormSq S - 24 / 5 * qdot S (f i) + 7 / 5 * qnormSq (f i) + 13 * β ^ 2 := fun i => by
        unfold qnormSq qdot; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [one, sum_sub_distrib, sum_add_distrib, sum_const, cB, nsmul_eq_mul, mul_sum]
      push_cast; ring
    rw [e3] at h2
    rw [e1, e2]
    linarith
  have total : ∑ i ∈ A, (l₀ + l₁ * qnormSq (S - f i)) + ∑ i ∈ B, (t₀ - t₁ * qnormSq (S - f i)) =
      4 * (l₀ + 25 * l₁ * β ^ 2) + 2 * (t₀ - 25 * t₁ * β ^ 2) - (l₁ * a - t₁ * b) := by
    simp only [a, b, sum_sub_distrib, sum_add_distrib, sum_const, cA, cB, nsmul_eq_mul, ← mul_sum]
    push_cast; ring
  rw [total]
  have fin : t₁ * b ≤ l₁ * a := by
    rcases le_total b 0 with h | h
    · nlinarith [mul_nonneg hl a0, mul_nonneg ht (neg_nonneg.mpr h)]
    · calc t₁ * b ≤ 7 / 5 * l₁ * b := mul_le_mul_of_nonneg_right (by linarith) h
        _ = l₁ * (7 / 5 * b) := by ring
        _ ≤ l₁ * a := mul_le_mul_of_nonneg_left key hl
  linarith

end Vectors

section Staples

variable {L T : ℕ} [NeZero L] [NeZero T]

def axis (k : Fin 4) : SU2 := ⟨Pi.single k 1, by fin_cases k <;> simp⟩

lemma qdot_axis (k : Fin 4) (v : Fin 4 → ℝ) : qdot (axis k).1 v = v k := by
  unfold qdot axis; fin_cases k <;> simp

def arm (w : Plaq L T → ℝ) (q : Plaq L T) (e : Link4 L T) (U : Config4 L T) : Fin 4 → ℝ := fun k =>
  if e ∈ edges q then w q * trace q (Function.update U e (axis k)) else 0

lemma continuous_arm (w : Plaq L T → ℝ) (q : Plaq L T) (e : Link4 L T) : Continuous (arm w q e) := by
  refine continuous_pi fun k => ?_
  unfold arm
  split_ifs
  · exact continuous_const.mul ((continuous_trace q).comp (continuous_id.update e continuous_const))
  · exact continuous_const

lemma arm_spec (hL : 2 ≤ L) (hT : 2 ≤ T) {w : Plaq L T → ℝ} {q : Plaq L T} (hq : q ∈ plaqs L T) {e : Link4 L T}
    (he : e ∈ edges q) (U : Config4 L T) : (∀ v : SU2, w q * trace q (Function.update U e v) = qdot v.1 (arm w q e U)) ∧
      qnormSq (arm w q e U) = w q ^ 2 := by
  obtain ⟨S, hS⟩ := trace_linear hL hT hq he U
  have e1 : arm w q e U = w q • S.1 := by
    funext k; unfold arm
    rw [ite_eq_left he, hS, qdot_axis]; rfl
  have scale : ∀ v : Fin 4 → ℝ, qdot v (w q • S.1) = w q * qdot v S.1 := fun v => by
    unfold qdot; simp only [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨fun v => by rw [hS, e1, scale], ?_⟩
  have : qnormSq (w q • S.1) = w q ^ 2 * qnormSq S.1 := by
    unfold qnormSq qdot; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, this, qnormSq_su2, mul_one]

lemma arm_out {w : Plaq L T → ℝ} {q : Plaq L T} {e : Link4 L T} (he : e ∉ edges q) (U : Config4 L T) : arm w q e U = 0 :=
  funext fun _ => ite_eq_right he

def field (w : Plaq L T → ℝ) (p : Plaq L T) (e : Link4 L T) (U : Config4 L T) : Fin 4 → ℝ :=
  ∑ q ∈ (plaqs L T).erase p, arm w q e U

lemma continuous_field (w : Plaq L T → ℝ) (p : Plaq L T) (e : Link4 L T) : Continuous (field w p e) :=
  continuous_finsetSum _ fun q _ => continuous_arm w q e

lemma extend_self {E I : Type*} (ι : I ↪ E) (V : E → SU2) : Function.extend ι (fun i => V (ι i)) V = V := by
  funext e
  by_cases he : ∃ i, ι i = e
  · obtain ⟨i, rfl⟩ := he; exact ι.injective.extend_apply _ _ _
  · exact Function.extend_apply' _ _ _ he

theorem fibre_field (hL : 3 ≤ L) (hT : 3 ≤ T) {β : ℝ} {w : Plaq L T → ℝ} (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β)
    {p : Plaq L T} (hp : p ∈ plaqs L T) (W : Config4 L T) :
    (∀ i, √(qnormSq (field w p (corner (by omega) (by omega) p hp i) W)) ≤ 5 * β) ∧
    (∀ u i, field w p (corner (by omega) (by omega) p hp i) (Function.extend (corner (by omega) (by omega) p hp) u W) =
      field w p (corner (by omega) (by omega) p hp i) W) ∧
    ∃ c, ∀ u, fibre (action w) (corner (by omega) (by omega) p hp) W u =
      squareAction (w p) (fun i => field w p (corner (by omega) (by omega) p hp i) W) u + c := by
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  obtain ⟨h, c, bound, eq⟩ := fibre_action hL hT hw0 hw1 hp W
  set ι := corner hL2 hT2 p hp
  have key : ∀ u i, field w p (ι i) (Function.extend ι u W) = h i := by
    intro u i
    set X := Function.extend ι u W
    set C := ∑ q ∈ (plaqs L T).erase p, if ι i ∈ edges q then 0 else w q * trace q X
    set D := ∑ j ∈ univ.erase i, qdot (u j).1 (h j) + c
    have line : ∀ v : SU2, qdot v.1 (field w p (ι i) X) + C = qdot v.1 (h i) + D := by
      intro v
      have h1 := eq (Function.update u i v)
      have h2 : fibre (action w) ι W (Function.update u i v) = action w (Function.update X (ι i) v) := by
        change action w _ = _
        rw [← extend_update]
      have h3 : action w (Function.update X (ι i) v) = w p * trace p (Function.update X (ι i) v) +
          (qdot v.1 (field w p (ι i) X) + C) := by
        rw [action_apply, ← add_sum_erase _ _ hp]
        congr 1
        unfold field
        rw [qdot_sum, ← sum_add_distrib]
        refine sum_congr rfl fun q hq => ?_
        by_cases he : ι i ∈ edges q
        · rw [ite_eq_left he, add_zero, (arm_spec hL2 hT2 (mem_of_mem_erase hq) he X).1 v]
        · rw [ite_eq_right he, arm_out he]
          have : trace q (Function.update X (ι i) v) = trace q X := trace_congr fun l hl =>
            Function.update_of_ne (fun hh => he (by rw [← hh]; exact hl)) _ _
          rw [this]; simp [qdot]
      have h4 : trace p (Function.update X (ι i) v) = SU2.normTrace (square (Function.update u i v)) := by
        rw [trace_eq_square hL2 hT2 p hp]
        congr 2
        funext j
        change Function.update X (ι i) v (ι j) = _
        simp only [X]
        rw [extend_update, ι.injective.extend_apply]
      have h5 : squareAction (w p) h (Function.update u i v) = w p * SU2.normTrace (square (Function.update u i v)) +
          (qdot v.1 (h i) + ∑ j ∈ univ.erase i, qdot (u j).1 (h j)) := by
        change w p * SU2.normTrace (square (Function.update u i v)) + ∑ j, qdot (Function.update u i v j).1 (h j) = _
        rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
        congr 2
        exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [h2, h3, h4, h5] at h1
      simp only [D]; linarith
    funext k
    have h1 := line (axis k)
    have h2 := line (SU2.negOne * axis k)
    have neg : ∀ v : Fin 4 → ℝ, qdot (SU2.negOne * axis k).1 v = -v k := fun v => by
      rw [← qdot_axis k v]; unfold qdot; simp only [SU2.negOne_mul_coord]; ring
    rw [qdot_axis, qdot_axis] at h1
    rw [neg, neg] at h2
    linarith
  have base : ∀ i, field w p (ι i) W = h i := fun i => by
    have := key (fun j => W (ι j)) i
    rwa [extend_self] at this
  refine ⟨fun i => by rw [base]; exact bound i, fun u i => by rw [key, base], c, fun u => ?_⟩
  rw [eq, show h = fun i => field w p (ι i) W from funext fun i => (base i).symm]

end Staples

end Results.YMSquareBound
