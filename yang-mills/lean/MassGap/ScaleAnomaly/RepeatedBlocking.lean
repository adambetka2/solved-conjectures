module

public import MassGap.ScaleAnomaly.BlockedPlaquettes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open MeasureTheory
open YMMassGap

namespace YMMassGap.ScaleAnomaly

section RepeatedBlocking

lemma tiltCost_half {β : ℝ} (hβ : 0 < β) : tiltCost (β / 2) β = 3 * √3 := by
  have h2 : √(β / 2 + β) = √3 * √(β / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have h3 : 0 < √(β / 2) := Real.sqrt_pos.mpr (by linarith)
  unfold tiltCost
  rw [h2]
  field_simp
  ring

theorem wilson4D_defectMoments (K : ℕ) (hK : 2 ≤ K) [NeZero (2 * K)] {β : ℝ} (hβ : 0 < β) :
    DefectMoments (wilsonMeasure4 (2 * K) (2 * K) β) (β / 2) (3 * √3) := fun A => by
  have h := wilson4D_defect_moment K hK hβ.le (half_pos hβ) A
  rwa [tiltCost_half hβ, show β - β / 2 = β / 2 by ring] at h

theorem wilson4D_blocked_rough_rare (L : ℕ) (hL : 2 ≤ L) [NeZero L] {β lam : ℝ} (hβ : 0 < β)
    (hlam : 12 * β ≤ lam) (η : ℝ) (A : Finset (Plaq4 L L)) :
    (blockedField lam (wilsonMeasure4 (2 * L) (2 * L) β)).real (⋂ a ∈ A, roughSet η a) ≤
      (1458 * Real.exp (-(β * η / 12))) ^ A.card := by
  have h := blocked_defectMoments hL hL (b := β / 12) (by positivity) (by linarith) (by linarith)
    (by have h1 := wilson4D_defectMoments L hL hβ
        rwa [show β / 2 = 6 * (β / 12) by ring] at h1)
  have h2 := rare_of_defectMoments (by positivity) h η A
  have h3 : (2 : ℝ) * (3 * √3) ^ 4 = 1458 := by
    rw [mul_pow, show (√3 : ℝ) ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rwa [h3, show β / 12 * η = β * η / 12 by ring] at h2

theorem wilson4D_blocked_rough_tenth (L : ℕ) (hL : 2 ≤ L) [NeZero L] {β lam : ℝ} (hβ : 77 ≤ β)
    (hlam : 12 * β ≤ lam) (A : Finset (Plaq4 L L)) :
    (blockedField lam (wilsonMeasure4 (2 * L) (2 * L) β)).real (⋂ a ∈ A, roughSet (3 / 2) a) ≤
      (1 / 10 : ℝ) ^ A.card := by
  refine (wilson4D_blocked_rough_rare L hL (by linarith) hlam (3 / 2) A).trans
    (pow_le_pow_left₀ (by positivity) ?_ _)
  have h1 : (14580 : ℝ) ≤ Real.exp (77 / 8) := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (Real.exp_pos _).le ?_
    rw [← Real.exp_natCast_mul, show ((8 : ℕ) : ℝ) * (77 / 8) = ((77 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 77)
  have h2 : Real.exp (-(β * (3 / 2) / 12)) ≤ (Real.exp (77 / 8))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have h3 := h2.trans (inv_anti₀ (by norm_num) h1)
  norm_num at h3 ⊢
  linarith

def fineSide (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => 2 * fineSide L k

instance neZero_fineSide (L : ℕ) [NeZero L] (k : ℕ) : NeZero (fineSide L k) := by
  induction k with
  | zero => exact inferInstanceAs (NeZero L)
  | succ k ih => exact inferInstanceAs (NeZero (2 * fineSide L k))

lemma le_fineSide (L k : ℕ) : L ≤ fineSide L k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => change L ≤ 2 * fineSide L k; omega

def blockedTimes {L : ℕ} [NeZero L] (lam : ℕ → ℝ) :
    ∀ k, Measure (Config4 (fineSide L k) (fineSide L k)) → Measure (Config4 L L)
  | 0, μ => μ
  | k + 1, μ => blockedTimes lam k (blockedField (L := fineSide L k) (T := fineSide L k) (lam k) μ)

def stepCost (G : ℝ) : ℝ := 2 * G ^ 4

lemma blockedTimes_moments {L : ℕ} (hL : 2 ≤ L) [NeZero L] {b : ℝ} (hb : 0 ≤ b) {lam : ℕ → ℝ}
    (hpos : ∀ k, 0 < lam k) (k : ℕ) : ∀ {G : ℝ} (μ : Measure (Config4 (fineSide L k) (fineSide L k)))
      [IsProbabilityMeasure μ], (∀ j < k, 144 * (6 ^ j * b) ≤ lam j) → DefectMoments μ (6 ^ k * b) G →
      IsProbabilityMeasure (blockedTimes lam k μ) ∧ DefectMoments (blockedTimes lam k μ) b (stepCost^[k] G) := by
  induction k with
  | zero =>
    intro G μ hμ _ h
    rw [pow_zero, one_mul] at h
    exact ⟨hμ, h⟩
  | succ k ih =>
    intro G μ hμ hlam h
    have h2 : 2 ≤ fineSide L k := hL.trans (le_fineSide L k)
    let ν : Measure (Config4 (2 * fineSide L k) (2 * fineSide L k)) := μ
    have hν : IsProbabilityMeasure ν := hμ
    have h3 := blocked_defectMoments (L := fineSide L k) (T := fineSide L k) h2 h2 (μ := ν) (b := 6 ^ k * b)
      (by positivity) (hpos k) (hlam k (Nat.lt_succ_self k))
      (by rw [show 6 * (6 ^ k * b) = 6 ^ (k + 1) * b by ring]; exact h)
    rw [Function.iterate_succ_apply]
    exact ih (blockedField (L := fineSide L k) (T := fineSide L k) (lam k) ν)
      (fun j hj => hlam j (hj.trans (Nat.lt_succ_self k))) h3

lemma stepCost_iterate_le (k : ℕ) : 0 ≤ stepCost^[k] (3 * √3) ∧ stepCost^[k] (3 * √3) ≤ 7 ^ 4 ^ k := by
  have key : ∀ k : ℕ, 0 ≤ stepCost^[k] (3 * √3) ∧ 2 * stepCost^[k] (3 * √3) ^ 3 ≤ (7 ^ 4 ^ k) ^ 3 := by
    intro k
    induction k with
    | zero =>
      have h3 : √3 ≤ 1.7321 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have h4 : (3 * √3) ^ 3 = 81 * √3 := by
        rw [mul_pow, show (√3 : ℝ) ^ 3 = √3 ^ 2 * √3 by ring, Real.sq_sqrt (by norm_num)]; ring
      refine ⟨by simp only [Function.iterate_zero, id_eq]; positivity, ?_⟩
      simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
      rw [h4]; norm_num; linarith
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set x := stepCost^[k] (3 * √3)
      refine ⟨by unfold stepCost; have := ih.1; positivity, ?_⟩
      have h1 := pow_le_pow_left₀ (by have := ih.1; positivity) ih.2 4
      calc 2 * stepCost x ^ 3 = (2 * x ^ 3) ^ 4 := by unfold stepCost; ring
        _ ≤ ((7 ^ 4 ^ k) ^ 3) ^ 4 := h1
        _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  obtain ⟨h0, h1⟩ := key k
  refine ⟨h0, le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_⟩
  nlinarith [pow_nonneg h0 3]

theorem wilson4D_repeated_rough_rare (L : ℕ) (hL : 2 ≤ L) [NeZero L] (k : ℕ) {β : ℝ} (hβ : 0 < β)
    {lam : ℕ → ℝ} (hlam : ∀ j, 12 * β ≤ lam j) (η : ℝ) (A : Finset (Plaq4 L L)) :
    (blockedTimes lam (k + 1) (wilsonMeasure4 (fineSide L (k + 1)) (fineSide L (k + 1)) β)).real
        (⋂ a ∈ A, roughSet η a) ≤
      (7 ^ 4 ^ (k + 1) * Real.exp (-(β * η / (2 * 6 ^ (k + 1))))) ^ A.card := by
  have h2 : 2 ≤ fineSide L k := hL.trans (le_fineSide L k)
  let b : ℝ := β / (2 * 6 ^ (k + 1))
  have hb : 0 < b := by positivity
  have h1 : DefectMoments (wilsonMeasure4 (fineSide L (k + 1)) (fineSide L (k + 1)) β) (6 ^ (k + 1) * b) (3 * √3) := by
    have h := wilson4D_defectMoments (fineSide L k) h2 hβ
    rwa [show β / 2 = 6 ^ (k + 1) * b by simp only [b]; field_simp] at h
  have hstep : ∀ j < k + 1, 144 * (6 ^ j * b) ≤ lam j := fun j hj => by
    refine le_trans ?_ (hlam j)
    have h3 : (6 : ℝ) ^ j * 6 ≤ 6 ^ (k + 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hj
    have h4 : 6 ^ (k + 1) * b = β / 2 := by simp only [b]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right h3 hb.le]
  obtain ⟨hp, hm⟩ := blockedTimes_moments hL hb.le (fun j => lt_of_lt_of_le (by positivity) (hlam j)) (k + 1)
    (wilsonMeasure4 (fineSide L (k + 1)) (fineSide L (k + 1)) β) hstep h1
  have h5 := rare_of_defectMoments hb.le hm η A
  have hc := stepCost_iterate_le (k + 1)
  refine h5.trans (pow_le_pow_left₀ (mul_nonneg hc.1 (Real.exp_pos _).le) ?_ _)
  rw [show b * η = β * η / (2 * 6 ^ (k + 1)) by simp only [b]; ring]
  exact mul_le_mul_of_nonneg_right hc.2 (Real.exp_pos _).le

end RepeatedBlocking

end YMMassGap.ScaleAnomaly
