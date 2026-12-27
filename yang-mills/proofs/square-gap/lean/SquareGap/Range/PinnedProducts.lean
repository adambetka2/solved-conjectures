module

public import SquareGap.Range.PinnedMean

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

variable {p q : Word} {b r : ℝ}

lemma fixedD : Fixed 0 D := (fixed_edge (by decide : (1 : Fin 4) ≠ 0)).mul
  (fixed_edge (by decide : (2 : Fin 4) ≠ 0)).inv

lemma fixedD' : Fixed 3 D := (fixed_edge (by decide : (1 : Fin 4) ≠ 3)).mul
  (fixed_edge (by decide : (2 : Fin 4) ≠ 3)).inv

lemma gram_A (b : ℝ) (hr : 0 ≤ r) : gram (action b r) A 1 = su2Mean r := by
  rw [gram_erase b r (fixed_edge (by decide)) (fixed_one _), pin_first.first hr (fixed_one _), gram_diag, mul_one]

lemma gram_B (b : ℝ) (hr : 0 ≤ r) : gram (action b r) B 1 = su2Mean r := by
  rw [gram_erase b r (fixed_edge (by decide)) (fixed_one _), pin_last.first hr (fixed_one _), gram_diag, mul_one]

lemma gram_inv_one (S : Scalar) (p : Word) : gram S p⁻¹ 1 = gram S p 1 := by
  simpa only [inv_one] using gram_inv S p 1

lemma gram_AB (b : ℝ) (hr : 0 ≤ r) : gram (action b r) A B⁻¹ = su2Mean r ^ 2 := by
  rw [gram_erase b r (fixed_edge (by decide)) (fixed_edge (by decide)).inv,
    pin_first.first hr (fixed_edge (by decide)).inv, gram_symm, gram_inv_one,
    pin_last.first hr (fixed_one _), gram_diag, mul_one, pow_two]

lemma gram_D (b : ℝ) (hr : 0 ≤ r) : gram (action b r) D 1 = su2Mean r ^ 2 := by
  have e : gram (action b r) D 1 = gram (action b r) A B := by
    simpa only [D, mul_inv_cancel] using gram_right (action b r) A B B⁻¹
  rw [e, gram_erase b r (fixed_edge (by decide)) (fixed_edge (by decide)),
    pin_first.first hr (fixed_edge (by decide)), gram_symm, pin_last.first hr (fixed_one _),
    gram_diag, mul_one, pow_two]

def probe (p : Word) : Vector := vec (X * p) + vec (Y * p⁻¹)

lemma centred (hb : 0 ≤ b) (hm : su2Mean b ^ 2 < 1) (r : ℝ) (h0 : Fixed 0 p) (h3 : Fixed 3 p) :
    Centre (action b r) (vec (X * p)) ∧ Centre (action b r) (vec (Y * p)) := by
  have mid (q : Word) (k0 : Fixed 0 q) (k3 : Fixed 3 q) : Centre (action b r) (vec (X * q)) := by
    intro j
    have e := (free_first (r := r)).move hb k0 j
    rw [mul_assoc, free_last.move hb (fixedD'.inv.mul k3), mul_assoc, mul_inv_cancel_left] at e
    apply (mul_eq_zero.mp (show (1 - su2Mean b ^ 2) *
      (heatBath (action b r)).form (vec (X * q) j) (heatBath (action b r)).one = 0 by linarith only [e])).resolve_left
    exact (sub_pos.mpr hm).ne'
  refine ⟨mid p h0 h3, fun j => ?_⟩
  rw [free_last.move hb h3, mul_assoc, mid (D * p) (fixedD.mul h0) (fixedD'.mul h3), mul_zero]

lemma probe_centre (hb : 0 ≤ b) (hm : su2Mean b ^ 2 < 1) (r : ℝ) (h0 : Fixed 0 p) (h3 : Fixed 3 p) :
    Centre (action b r) (probe p) :=
  (centred hb hm r h0 h3).1.add (centred hb hm r h0.inv h3.inv).2

lemma cross (hb : 0 ≤ b) (r : ℝ) (hp : Fixed 0 p) (hq : Fixed 0 q) :
    gram (action b r) (X * p) (Y * q⁻¹) = su2Mean b * gram (action b r) p (D * q⁻¹) := by
  rw [free_first.product hb hp ((fixed_edge (by decide : (3 : Fin 4) ≠ 0)).mul hq.inv),
    mul_assoc, gram_left]
  congr 1
  simpa only [inv_mul_cancel_left] using (gram_left (action b r) D⁻¹ p (D * q⁻¹))

lemma vector_gram (S : Scalar) (x y : Word) : sumForm S (vec x) (vec y) = gram S x y := rfl

lemma probe_product (hb : 0 ≤ b) (r : ℝ) (hp : Fixed 0 p) (hq : Fixed 0 q) :
    sumForm (action b r) (probe p) (probe q) = 2 * gram (action b r) p q + su2Mean b *
      (gram (action b r) p (D * q⁻¹) + gram (action b r) q (D * p⁻¹)) := by
  unfold probe
  simp only [map_add, LinearMap.add_apply, vector_gram]
  rw [gram_left, gram_left, gram_inv, gram_symm _ (Y * p⁻¹) (X * q), cross hb r hp hq, cross hb r hq hp]
  ring

def normPrice (m h : ℝ) := 1 + m * h ^ 2
def crossPrice (m h : ℝ) := m + h ^ 2
def mixedPrice (m h : ℝ) := h * (1 + m)

lemma probe_diag (hb : 0 ≤ b) (hp : Fixed 0 p)
    (test : gram (action b r) p (D * p⁻¹) = su2Mean r ^ 2) :
    sumForm (action b r) (probe p) (probe p) = 2 * normPrice (su2Mean b) (su2Mean r) := by
  rw [probe_product hb r hp hp, gram_diag, test]
  unfold normPrice
  ring

lemma probe_one (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe 1) (probe 1) = 2 * normPrice (su2Mean b) (su2Mean r) := by
  refine probe_diag hb (r := r) (fixed_one _) ?_
  rw [inv_one, mul_one, gram_symm, gram_D b hr]

lemma probe_D (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe D) (probe D) = 2 * normPrice (su2Mean b) (su2Mean r) := by
  refine probe_diag hb (r := r) fixedD ?_
  rw [mul_inv_cancel, gram_D b hr]

lemma probe_A (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe A) (probe A) = 2 * normPrice (su2Mean b) (su2Mean r) := by
  refine probe_diag hb (r := r) (fixed_edge (by decide)) ?_
  rw [D, mul_assoc]
  rw [← gram_left _ A⁻¹ A (A * (B⁻¹ * A⁻¹)), inv_mul_cancel, inv_mul_cancel_left, gram_symm]
  rw [← gram_right _ (B⁻¹ * A⁻¹) 1 A, inv_mul_cancel_right, one_mul, gram_symm, gram_AB b hr]

lemma probe_B (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe B⁻¹) (probe B⁻¹) = 2 * normPrice (su2Mean b) (su2Mean r) := by
  refine probe_diag hb (r := r) (fixed_edge (by decide)).inv ?_
  rw [D, inv_inv, inv_mul_cancel_right, gram_symm, gram_AB b hr]

lemma probe_pair (hb : 0 ≤ b) (r : ℝ) (hp : Fixed 0 p) :
    sumForm (action b r) (probe D) (probe p) =
      2 * gram (action b r) D p + 2 * su2Mean b * gram (action b r) p 1 := by
  have h : gram (action b r) D (D * p⁻¹) = gram (action b r) p 1 := by
    have d := gram_left (action b r) D 1 p⁻¹
    rw [mul_one, gram_symm _ 1, gram_inv_one] at d
    exact d
  rw [probe_product hb r fixedD hp, mul_inv_cancel, h]
  ring

lemma probe_cross (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe D) (probe 1) = 2 * crossPrice (su2Mean b) (su2Mean r) := by
  rw [probe_pair hb r (fixed_one _), gram_D b hr, gram_diag]
  unfold crossPrice
  ring

lemma probe_left (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe D) (probe A) = 2 * mixedPrice (su2Mean b) (su2Mean r) := by
  have e := gram_left (action b r) A B⁻¹ 1
  rw [mul_one, gram_inv_one, gram_B b hr] at e
  rw [probe_pair hb r (fixed_edge (by decide)), gram_A b hr, D, e]
  unfold mixedPrice
  ring

lemma probe_right (hb : 0 ≤ b) (hr : 0 ≤ r) :
    sumForm (action b r) (probe D) (probe B⁻¹) = 2 * mixedPrice (su2Mean b) (su2Mean r) := by
  have e := gram_right (action b r) A 1 B⁻¹
  rw [one_mul, gram_A b hr] at e
  rw [probe_pair hb r (fixed_edge (by decide)).inv, gram_inv_one, gram_B b hr, D, e]
  unfold mixedPrice
  ring

end Pin

end Results.YMSquareBound.Range
