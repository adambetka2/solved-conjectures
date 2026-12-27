module

public import SquareGap.Range.SmoothingBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
open Sheet (dot density)

variable {r s t b m x : ℝ}

lemma low_error (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (hx : |x| ≤ 1) {v : ℝ}
    (hv : 8/27 * m^2 ≤ v) (hw : v ≤ 12/25 * m^2)
    (hb : 0 ≤ b) (hu : b ≤ 13/20) :
    lowTerms b (su2Mean (4*m)) (su2WilsonRatio (4*m) 2) x - lowTerms b m v x ≤
      1/6 * m^2 := by
  obtain ⟨_,u,f⟩ := smoothed_bessel hm hb hu
  obtain ⟨l,g⟩ := smooth_two hm
  obtain ⟨_,h,_⟩ := smooth_one hm
  have p := ratio_nn hb 2
  have a : chebyshevU 2 x ≤ 3 := by
    have := (le_abs_self _).trans (abs_chebyshevU_le_of_abs_le_one 2 hx)
    norm_num at this
    exact this
  have e : su2WilsonRatio (4*m) 2 - v ≤ 10/27 * m^2 := by linarith
  have k := mul_le_mul u e (sub_nonneg.mpr (hw.trans l)) (by norm_num : (0:ℝ) ≤ 9/500)
  have f1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1
    (mul_nonneg (mean_nn hb) (sub_nonneg.mpr h))
  have g1 := mul_le_mul_of_nonneg_left a (mul_nonneg p (sub_nonneg.mpr (hw.trans l)))
  unfold lowTerms
  linarith only [f,g1,f1,k,sq_nonneg m]

lemma low_floor (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (hx : |x| ≤ 1)
    (hb : 0 ≤ b) (hu : b ≤ 13/20) :
    4/5 + m^2/60 ≤ lowTerms b (su2Mean (4*m)) (su2WilsonRatio (4*m) 2) x := by
  obtain ⟨u,v,_⟩ := smoothed_bessel hm hb hu
  obtain ⟨p,h,_⟩ := smooth_one hm
  have q : 0 ≤ 4*m := mul_nonneg (by norm_num) hm.1
  have e := (smooth_two hm).2
  have w := ratio_nn q 2
  have y := small_size hm
  have g := mul_le_mul u (h.trans hm.2) p (by norm_num : (0:ℝ) ≤ 13/80)
  have k := mul_le_mul v e w (by norm_num : (0:ℝ) ≤ 9/500)
  have a : -3 ≤ chebyshevU 2 x := by
    have := (abs_le.mp (abs_chebyshevU_le_of_abs_le_one 2 hx)).1
    norm_num at this
    exact this
  have f1 := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (mul_nonneg (mean_nn hb) p)
  have g1 := mul_le_mul_of_nonneg_left a (mul_nonneg (ratio_nn hb 2) w)
  unfold lowTerms
  linarith only [f1,g1,g,k,y]

lemma smooth_reference (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (hb : 0 ≤ b) (hu : b ≤ 13/20)
    (x y : SU2) :
    |smear b (density (4*m)) x y -
      lowTerms b (su2Mean (4*m)) (su2WilsonRatio (4*m) 2) (dot x y)| ≤ m^2 / 60 := by
  have p := hm.1
  have q : 0 ≤ 4*m := by positivity
  obtain ⟨a,u,_⟩ := smooth_one hm
  have h := (char_scale q le_rfl 3).2.2.trans (pow_le_pow_left₀ a u 3)
  rw [← first_coeff (4*m)]
  refine smooth_terms (density_expansion q) hm (su2WilsonRatio_zero _) h ?_ hb hu x y
  intro n _
  rw [step_mul n q]
  exact mul_le_mul_of_nonneg_left ((step_decreasing q (Nat.zero_le n)).trans
    ((step_first q).le.trans u)) (ratio_nn q _)

lemma smooth_product (hr : PinSize r) (hs : PinSize s) (ht : PinSize t)
    (hb : 0 ≤ b) (hu : b ≤ 13/20) (x y : SU2) :
    |smear b (tripleDensity r s t) x y -
      lowTerms b (averageSize r s t) (weight3 r s t 2) (dot x y)| ≤ averageSize r s t ^ 2 / 60 := by
  have hm := pin_range hr hs ht
  have h : weight3 r s t 3 ≤ averageSize r s t ^ 3 :=
    (weight3_third hr hs ht).trans (by linarith only [pow_nonneg hm.1 3])
  have k (n : ℕ) (_hn : 3 ≤ n) : weight3 r s t (n+1) ≤ weight3 r s t n * averageSize r s t := by
    have f := triple_le hr hs ht n (c := 1) (fun u =>
      (step_decreasing u.1 (Nat.zero_le n)).trans_eq ((step_first u.1).trans (one_mul _).symm))
    simpa using f
  simpa only [weight3_one] using smooth_terms (triple_expansion hr hs ht) hm
    (weight3_zero _ _ _) h k hb hu x y

theorem triple_lower : TripleLower := by
  intro r s t hr hs ht b hb hu x y m
  have h := pin_range hr hs ht
  have q := Sheet.dot_bound x y
  obtain ⟨l,u⟩ := weight3_second hr hs ht
  have a := abs_le.mp (smooth_reference h hb hu x y)
  have g := abs_le.mp (smooth_product hr hs ht hb hu x y)
  have c := low_error h q l u hb hu
  have k : 4/5 ≤ smear b (density (4*m)) x y := by
    unfold m
    linarith only [a.1, low_floor h q hb hu]
  have z := mul_le_mul_of_nonneg_left k (sq_nonneg m)
  unfold m at z ⊢
  linarith only [g.1,a.2,c,z]

end Results.YMSquareBound.Range.Ball
