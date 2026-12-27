module

public import SquareGap.Range.PinnedProducts
public import SquareGap.Range.LossDuality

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

variable {S : Scalar} {p q : Word} {b r t : ℝ} {i : Fin 4} {x y : Vector}

def energy (S : Scalar) (i : Fin 4) (x : Vector) := ∑ j, (heatBath S).energy i (x j)

def Invariant (S : Scalar) (i : Fin 4) (x : Vector) : Prop :=
  ∀ j, (heatBath S).avg i (x j) = x j

lemma Fixed.invariant (h : Fixed i p) (S : Scalar) : Invariant S i (vec p) := h.const S

lemma Invariant.add (h : Invariant S i x) (g : Invariant S i y) : Invariant S i (x + y) := fun j => by
  rw [Pi.add_apply, map_add, h, g]

lemma Invariant.smul (h : Invariant S i x) (a : ℝ) : Invariant S i (a • x) := fun j => by
  rw [Pi.smul_apply, map_smul, h]

lemma Invariant.probe (hx : Fixed i X) (hy : Fixed i Y) (hp : Fixed i p) : Invariant S i (Pin.probe p) :=
  ((hx.mul hp).invariant _).add ((hy.mul hp.inv).invariant _)

lemma energy_sum (h : Invariant S i y) (x : Vector) : energy S i (x + y) = energy S i x := by
  unfold energy HeatBath.energy
  exact sum_congr rfl fun j _ => by rw [Pi.add_apply, map_add,
    show (heatBath S).rest i (y j) = 0 by rw [HeatBath.rest_apply, h, sub_self], add_zero]

lemma energy_scale (S : Scalar) (i : Fin 4) (t : ℝ) (x : Vector) :
    energy S i (t • x) = t ^ 2 * energy S i x := by
  unfold energy HeatBath.energy
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [Pi.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

lemma energy_le (S : Scalar) (i : Fin 4) (x : Vector) : energy S i x ≤ sumForm S x x := by
  rw [sumForm_apply]
  exact sum_le_sum fun j _ => (heatBath S).energy_le i (x j)

lemma energy_eq (h : ∀ j, (heatBath S).avg i (x j) = y j) :
    energy S i x = sumForm S x x - sumForm S y y := by
  rw [sumForm_apply, sumForm_apply, ← sum_sub_distrib]
  unfold energy HeatBath.energy
  refine sum_congr rfl fun j _ => ?_
  set L := heatBath S
  have orth : L.form (y j) (x j) = L.form (y j) (y j) := by
    rw [← h, ← L.avg_symm, L.avg_idem]
  rw [← L.form_rest, HeatBath.rest_apply, map_sub, LinearMap.sub_apply, h, orth]

def mix (p q : Word) (t : ℝ) : Vector := vec (p * 1) + t • vec (p * q)

lemma mix_norm (S : Scalar) (p q : Word) (t : ℝ) :
    sumForm S (mix p q t) (mix p q t) = 1 + t ^ 2 + 2 * t * gram S q 1 := by
  unfold mix
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, vector_gram,
    gram_left, gram_diag]
  rw [gram_symm S 1 q]
  ring

lemma Linear.energy (h : Linear S i b p) (hb : 0 ≤ b) (hq : Fixed i q) (t : ℝ) :
    Pin.energy S i (mix (edge i) q t) = (1 - su2Mean b ^ 2) * (1 + t ^ 2 + 2 * t * gram S q 1) := by
  have v (j) : (heatBath S).avg i (mix (edge i) q t j) = (su2Mean b • mix p q t) j := by
    simp only [mix, Pi.add_apply, Pi.smul_apply, map_add, map_smul, h.avg hb hq, h.avg hb (fixed_one i)]
    rw [smul_add, smul_comm t]
  rw [energy_eq v, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mix_norm, mix_norm]
  ring

def trial (t : ℝ) : Vector := probe 1 + t • probe D

lemma trial_eq (t : ℝ) : trial t = mix X D t + mix Y D⁻¹ t := by
  unfold trial probe mix
  rw [inv_one, smul_add]
  abel

def freeCost (m h t : ℝ) := (1 - m ^ 2) * (1 + t ^ 2 + 2 * t * h ^ 2)

lemma energy_X (hb : 0 ≤ b) (hr : 0 ≤ r) (t : ℝ) :
    energy (action b r) 0 (trial t) = freeCost (su2Mean b) (su2Mean r) t := by
  have hy : Fixed 0 Y := fixed_edge (by decide)
  have f : Invariant (action b r) 0 (mix Y D⁻¹ t) :=
    ((hy.mul (fixed_one _)).invariant _).add (((hy.mul fixedD.inv).invariant _).smul _)
  rw [trial_eq, energy_sum f, free_first.energy hb fixedD, gram_D b hr]
  rfl

lemma energy_Y (hb : 0 ≤ b) (hr : 0 ≤ r) (t : ℝ) :
    energy (action b r) 3 (trial t) = freeCost (su2Mean b) (su2Mean r) t := by
  have hx : Fixed 3 X := fixed_edge (by decide)
  have f : Invariant (action b r) 3 (mix X D t) :=
    ((hx.mul (fixed_one _)).invariant _).add (((hx.mul fixedD').invariant _).smul _)
  rw [trial_eq, add_comm, energy_sum f, free_last.energy hb fixedD'.inv, gram_inv_one, gram_D b hr]
  rfl

def pinCost (m h t c : ℝ) :=
  2 * t ^ 2 * ((1 + c ^ 2) * normPrice m h - 2 * c * mixedPrice m h)

lemma energy_aux {m h : ℝ} (t c : ℝ) (hx : Fixed i X) (hy : Fixed i Y) (hp : Fixed i p)
    (nD : sumForm S (probe D) (probe D) = 2 * normPrice m h)
    (np : sumForm S (probe p) (probe p) = 2 * normPrice m h)
    (mix : sumForm S (probe D) (probe p) = 2 * mixedPrice m h) :
    energy S i (trial t) ≤ pinCost m h t c := by
  have inv : Invariant S i (probe 1 + t • c • probe p) :=
    (Invariant.probe hx hy (fixed_one i)).add (((Invariant.probe hx hy hp).smul c).smul t)
  have e : trial t = t • (probe D - c • probe p) + (probe 1 + t • c • probe p) := by
    unfold trial
    rw [smul_sub]
    abel
  rw [e, energy_sum inv, energy_scale]
  apply le_trans (mul_le_mul_of_nonneg_left (energy_le _ _ _) (sq_nonneg _))
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, nD, np, mix,
    swap S (probe p) (probe D)]
  unfold pinCost
  exact le_of_eq (by ring)

lemma energy_A (hb : 0 ≤ b) (hr : 0 ≤ r) (t c : ℝ) :
    energy (action b r) 1 (trial t) ≤ pinCost (su2Mean b) (su2Mean r) t c :=
  energy_aux t c (fixed_edge (by decide)) (fixed_edge (by decide)) (fixed_edge (by decide)).inv
    (probe_D hb hr) (probe_B hb hr) (probe_right hb hr)

lemma energy_B (hb : 0 ≤ b) (hr : 0 ≤ r) (t c : ℝ) :
    energy (action b r) 2 (trial t) ≤ pinCost (su2Mean b) (su2Mean r) t c :=
  energy_aux t c (fixed_edge (by decide)) (fixed_edge (by decide)) (fixed_edge (by decide))
    (probe_D hb hr) (probe_A hb hr) (probe_left hb hr)

def trialNorm (m h t : ℝ) := (1 + t ^ 2) * normPrice m h + 2 * t * crossPrice m h

lemma trial_norm (hb : 0 ≤ b) (hr : 0 ≤ r) (t : ℝ) :
    sumForm (action b r) (trial t) (trial t) = 2 * trialNorm (su2Mean b) (su2Mean r) t := by
  simp only [trial, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    probe_one hb hr, probe_D hb hr, probe_cross hb hr, swap (action b r) (probe 1) (probe D)]
  unfold trialNorm
  ring

theorem necessary (hb : 0 ≤ b) (hr : 0 ≤ r) (hm : su2Mean b ^ 2 < 1)
    (loss : HasLoss (action b r) toll) (t c : ℝ) :
    trialNorm (su2Mean b) (su2Mean r) t ≤ freeCost (su2Mean b) (su2Mean r) t / (1 - 113 / 800) +
      pinCost (su2Mean b) (su2Mean r) t c / (1 - 1 / 4) := by
  have cost : ∀ i, toll i < 1 := by intro i; fin_cases i <;> norm_num [toll]
  have z : Centre (action b r) (trial t) :=
    (probe_centre hb hm r (fixed_one _) (fixed_one _)).add ((probe_centre hb hm r fixedD fixedD').smul _)
  have d : sumForm (action b r) (trial t) (trial t) ≤
      ∑ i, energy (action b r) i (trial t) / (1 - toll i) := by
    unfold energy
    rw [sumForm_apply]
    simp_rw [sum_div]
    rw [sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset (Fin 4)))
      (f := fun i j => (heatBath (action b r)).energy i (trial t j) / (1 - toll i))]
    exact sum_le_sum fun j _ => variance_bound loss cost _ (z j)
  rw [trial_norm hb hr, Fin.sum_univ_four, energy_X hb hr, energy_Y hb hr] at d
  rw [show toll 0 = 113 / 800 from rfl, show toll 1 = 1 / 4 from rfl, show toll 2 = 1 / 4 from rfl,
    show toll 3 = 113 / 800 from rfl] at d
  norm_num at d ⊢
  linarith only [d, energy_A hb hr t c, energy_B hb hr t c]

end Pin

end Results.YMSquareBound.Range
