module

public import SquareGap.Range.ReferenceVariance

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
open scoped RealInnerProductSpace
open Layers
open Sheet (dot density)

variable {a b r s t : ℝ} {K : SU2 → SU2 → ℝ} {c : SU2}

lemma left_test (a b : ℝ) (u : SU2) (f : Obs) (hk : Continuous (fun y => K y c)) :
    jointTest a b u (fun y => K y c) (fun x _ => f x ^2) =
      ∫ x, f x ^2 * density a u x * smear b K x c ∂su2Haar := by
  have hc : Continuous (fun p : SU2 × SU2 =>
      f p.2 ^2 * density b p.1 p.2 * density a u p.2 * K p.1 c) :=
    ((((f.continuous.comp continuous_snd).pow 2).mul (Sheet.density_cont b)).mul
      ((Sheet.density_fixed a u).comp continuous_snd)).mul (hk.comp continuous_fst)
  unfold jointTest linkRow smear
  simp_rw [← integral_mul_const,← integral_const_mul]
  rw [integral_integral_swap (ci hc)]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [Sheet.density_symm b y x]
  ring

lemma triple_cont (r s t : ℝ) (c : SU2) :
    Continuous (fun y => tripleDensity r s t y c) :=
  smear_cont r (K := smear s (density t)) (smear_cont s (K := density t) (column_cont t c))

lemma left_compare (a : ℝ) (u c : SU2) (f : Obs) (hr : PinSize r)
    (hs : PinSize s) (ht : PinSize t) (hb : 0 ≤ b) (hu : b ≤ 13/20) :
    let m := averageSize r s t
    (1-m^2/4) * jointTest a b u (fun y => density (4*m) y c) (fun x _ => f x ^2) ≤
      jointTest a b u (fun y => tripleDensity r s t y c) (fun x _ => f x ^2) := by
  intro m
  rw [left_test a b u f (K := density (4*m)) (column_cont _ c),
    left_test a b u f (K := tripleDensity r s t) (triple_cont _ _ _ c),← integral_const_mul]
  have hw := (f.continuous.pow 2).mul (Sheet.density_fixed a u)
  refine integral_mono (ci (continuous_const.mul
    (hw.mul (smear_cont b (K := density (4*m)) (column_cont _ c)))))
    (ci (hw.mul (smear_cont b (K := tripleDensity r s t) (triple_cont _ _ _ c)))) (fun x => ?_)
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (triple_lower hr hs ht hb hu x c)
    (mul_nonneg (sq_nonneg _) (weight_pos _ _ _).le)

lemma right_compare (a b : ℝ) (u c : SU2) {g : SU2 → ℝ} (hg : Continuous g)
    (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    let m := averageSize r s t
    jointTest a b u (fun y => tripleDensity r s t y c) (fun _ y => g y^2) ≤
      (1+3*m^2/2) * jointTest a b u (fun y => density (4*m) y c) (fun _ y => g y^2) := by
  intro m
  have hw := linkRow_cont a b u (F := fun _ y => g y^2) ((hg.pow 2).comp continuous_snd)
  unfold jointTest
  rw [← integral_const_mul]
  refine integral_mono (ci (hw.mul (triple_cont _ _ _ c)))
    (ci (continuous_const.mul (hw.mul (column_cont _ c)))) (fun y => ?_)
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (triple_upper hr hs ht y c)
    (integral_nonneg (fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (weight_pos _ _ _).le)
      (weight_pos _ _ _).le))

lemma three_pin_bound (ha : 0 ≤ a) (u c : SU2) (f : Obs) (hr : PinSize r)
    (hs : PinSize s) (ht : PinSize t) (hb : 0 ≤ b) (hu : b ≤ 13/20) :
    let m := averageSize r s t
    let K := fun y => tripleDensity r s t y c
    ∃ z, jointTest a b u K (fun _ y => (regression a b u f y - z)^2) ≤
      aggregateRate b a m * jointTest a b u K (fun x _ => f x ^2) := by
  intro m K
  let D (y : SU2) := density (4*m) y c
  obtain ⟨_,_,q,hc,law,link,hq⟩ := reference_pair ha hb (by linarith) (4*m) u c
  obtain ⟨z,hz⟩ := regression_bound law hc link f
  have hc' := right_compare a b u c
    ((regression a b u f).continuous.sub (continuous_const (y := z))) hr hs ht
  have hv := left_compare a u c f hr hs ht hb hu
  have p := pin_range hr hs ht
  have pm : m^2 ≤ 1/20 := by
    unfold m
    nlinarith only [p.1,p.2]
  have k : 1 + 3*m^2/2 ≤ (1 + 9/5*m^2)*(1-m^2/4) := by
    nlinarith only [sq_nonneg m, mul_le_mul_of_nonneg_left pm (sq_nonneg m)]
  have hn : 0 ≤ jointTest a b u D (fun x _ => f x ^2) :=
    integral_nonneg (fun _ => mul_nonneg
      (integral_nonneg (fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (weight_pos _ _ _).le)
        (weight_pos _ _ _).le)) (weight_pos _ _ _).le)
  refine ⟨z,hc'.trans ?_⟩
  calc
    _ ≤ (1+3*m^2/2) * (q^2 * jointTest a b u D (fun x _ => f x ^2)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ ((1+9/5*m^2)*(1-m^2/4)) * (q^2 * jointTest a b u D (fun x _ => f x ^2)) :=
      mul_le_mul_of_nonneg_right k (mul_nonneg (sq_nonneg q) hn)
    _ = ((1+9/5*m^2)*q^2) * ((1-m^2/4)*jointTest a b u D (fun x _ => f x ^2)) := by ring
    _ ≤ ((1+9/5*m^2)*q^2) * jointTest a b u K (fun x _ => f x ^2) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by rw [hq,aggregateRate]; ring

end Results.YMSquareBound.Range.Ball
