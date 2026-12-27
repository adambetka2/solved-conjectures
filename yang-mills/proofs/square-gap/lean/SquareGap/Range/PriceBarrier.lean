module

public import SquareGap.Range.ProbeEnergy

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound.Range

namespace Pin

lemma test_point {m h : ℝ} (hm : 21 / 100 ≤ m) (hh : 17 / 25 ≤ h) :
    freeCost m h (7 / 50) / (1 - 113 / 800) + pinCost m h (7 / 50) (3 / 4) / (1 - 1 / 4) <
      trialNorm m h (7 / 50) := by
  have ph : 0 ≤ h := by linarith
  have m2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 100) hm 2
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 25) hh 2
  unfold freeCost pinCost trialNorm normPrice crossPrice mixedPrice
  norm_num
  linarith only [hm, hh, m2, h2, mul_le_mul_of_nonneg_right hm ph,
    mul_le_mul_of_nonneg_right hm (sq_nonneg h), mul_le_mul_of_nonneg_right m2 (sq_nonneg h)]

theorem obstruction : Obstruction := by
  intro loss
  have b := mean_bounds (by norm_num : (0 : ℝ) ≤ 87 / 100)
  have r := (mean_bounds (by norm_num : (0 : ℝ) ≤ 87 / 20)).1
  norm_num [lowMean, highMean] at b r
  have ms : 21 / 100 ≤ su2Mean (87 / 100) := by linarith [b.1]
  have hs : 17 / 25 ≤ su2Mean (87 / 20) := by linarith
  have hm : su2Mean (87 / 100) ^ 2 < 1 := by nlinarith [b.2]
  exact (test_point ms hs).not_ge (necessary (by norm_num) (by norm_num) hm loss (7 / 50) (3 / 4))

lemma limit {β l₀ l₁ t₀ t₁ : ℝ} (h : 87 / 100 ≤ β) (p : Prices β l₀ l₁ t₀ t₁) :
    l₀ ≤ 113 / 800 ∧ l₀ + l₁ * (87 / 20) ^ 2 ≤ 1 / 4 := by
  have a := p.time (87 / 100) 0 (by norm_num) h le_rfl (by linarith)
  have b := p.time 0 (5 * β) le_rfl p.β0 (by linarith) le_rfl
  norm_num [cap_zero] at a
  rw [zero_mul] at b
  constructor
  · have c : 0 ≤ 4 * l₁ - 2 * t₁ := by linarith [p.ratio, p.l₁0]
    linarith only [p.total, a, mul_nonneg c (sq_nonneg β)]
  · have z : (87 / 20 : ℝ) ^ 2 ≤ (5 * β) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith only [p.total, b, mul_le_mul_of_nonneg_left z p.l₁0]

theorem price_obstruction : PriceObstruction := by
  intro β l₀ l₁ t₀ t₁ h p
  apply obstruction
  have d (i : Fin 4) : qnormSq (fields (87 / 20) i) = (![0, (87 / 20 : ℝ) ^ 2, (87 / 20) ^ 2, 0]) i := by
    fin_cases i <;> norm_num [qnormSq, qdot, fields, e0Vec]
  have ok (i : Fin 4) : √(qnormSq (fields (87 / 20) i)) ≤ 5 * β := by
    rw [d]
    apply Real.sqrt_le_iff.mpr
    have e : (87 / 20 : ℝ) ^ 2 ≤ (5 * β) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    refine ⟨by linarith, ?_⟩
    fin_cases i <;> norm_num <;> first | exact sq_nonneg _ | linarith
  have cost := limit h p
  refine HasLoss.mono (p.square _ _ (by norm_num : (0 : ℝ) ≤ 87 / 100) h ok) fun i => ?_
  rw [d]
  fin_cases i <;> norm_num [toll] <;> linarith [cost.1, cost.2]

end Pin

end Results.YMSquareBound.Range
