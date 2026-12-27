module

public import SquareGap.Range.PinnedSquare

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

abbrev U := Fin 4 → SU2
abbrev Word := C(U, SU2)
abbrev Scalar := Fun (Fin 4)
abbrev Vector := Fin 4 → Scalar

def edge (i : Fin 4) : Word := ⟨fun u => u i, continuous_apply i⟩

def vec (w : Word) : Vector :=
  fun j => ⟨fun u => (w u).1 j, (continuous_su2_coord j).comp w.continuous⟩

def Fixed (i : Fin 4) (p : Word) : Prop := ∀ u v, p (Function.update u i v) = p u

variable {i : Fin 4} {p q : Word} {b r : ℝ} {S : Scalar}

lemma fixed_edge {j : Fin 4} (h : j ≠ i) : Fixed i (edge j) := fun _ _ => Function.update_of_ne h _ _

lemma fixed_one (i : Fin 4) : Fixed i 1 := fun _ _ => rfl

lemma Fixed.mul (h : Fixed i p) (k : Fixed i q) : Fixed i (p * q) := fun u v => by
  simp only [mul_apply, h u v, k u v]

lemma Fixed.inv (h : Fixed i p) : Fixed i p⁻¹ := fun u v => by
  simp only [inv_apply, h u v]

lemma Fixed.const (h : Fixed i p) (S : Scalar) (j : Fin 4) :
    (heatBath S).avg i (vec p j) = vec p j :=
  avg_of_indep S fun u v => by simp only [vec, ContinuousMap.coe_mk, h u v]

def sumForm (S : Scalar) : Vector →ₗ[ℝ] Vector →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ j, (heatBath S).form (x j) (y j))
    (by intros; simp only [Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum])
    (by intros; simp only [Pi.add_apply, map_add, sum_add_distrib])
    (by intros; simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_sum])

lemma sumForm_apply (S : Scalar) (x y : Vector) :
    sumForm S x y = ∑ j, (heatBath S).form (x j) (y j) := rfl

lemma swap (S : Scalar) (x y : Vector) : sumForm S x y = sumForm S y x := by
  rw [sumForm_apply, sumForm_apply]
  exact sum_congr rfl fun j _ => (heatBath S).symm (x j) (y j)

def gram (S : Scalar) (p q : Word) : ℝ := sumForm S (vec p) (vec q)

lemma gram_symm (S : Scalar) (p q : Word) : gram S p q = gram S q p := swap _ _ _

def product (p q : Word) : Scalar := ∑ j, vec p j * vec q j

lemma product_apply (p q : Word) (u : U) : product p q u = qdot (p u).1 (q u).1 := by
  simp only [product, Fin.sum_univ_four, add_apply, mul_apply,
    vec, ContinuousMap.coe_mk]
  rfl

lemma gram_eq (S : Scalar) (p q : Word) : gram S p q = (heatBath S).form (product p q) 1 := by
  unfold product gram
  rw [map_sum, LinearMap.sum_apply, sumForm_apply]
  refine sum_congr rfl fun i _ => ?_
  change gibbsExpect S _ = gibbsExpect S _
  exact congrArg (gibbsExpect S) (funext fun u => (mul_one _).symm)

lemma gram_diag (S : Scalar) (p : Word) : gram S p p = 1 := by
  have h : product p p = 1 := by ext u; rw [product_apply]; exact qnormSq_su2 (p u)
  rw [gram_eq, h]
  exact (heatBath S).form_one

lemma gram_inv (S : Scalar) (p q : Word) : gram S p⁻¹ q⁻¹ = gram S p q := by
  have h : product p⁻¹ q⁻¹ = product p q := by
    ext u
    rw [product_apply, product_apply, inv_apply, inv_apply]
    change qdot (SU2.qconj (p u).1) (SU2.qconj (q u).1) = _
    simp [qdot, SU2.qconj]
  rw [gram_eq, gram_eq, h]

lemma gram_right (S : Scalar) (p q w : Word) : gram S (p * w) (q * w) = gram S p q := by
  have h : product (p * w) (q * w) = product p q := by
    ext u
    rw [product_apply, product_apply, mul_apply, mul_apply,
      qdot_su2_eq_normTrace_mul_inv, qdot_su2_eq_normTrace_mul_inv]
    simp [mul_assoc]
  rw [gram_eq, gram_eq, h]

lemma gram_left (S : Scalar) (w p q : Word) : gram S (w * p) (w * q) = gram S p q := by
  rw [← gram_inv, mul_inv_rev, mul_inv_rev, gram_right, gram_inv]

def Centre (S : Scalar) (x : Vector) : Prop := ∀ j, (heatBath S).form (x j) (heatBath S).one = 0

lemma Centre.add {x y : Vector} (h : Centre S x) (g : Centre S y) : Centre S (x + y) := fun j => by
  rw [Pi.add_apply, map_add, LinearMap.add_apply, h, g, zero_add]

lemma Centre.smul {x : Vector} (h : Centre S x) (t : ℝ) : Centre S (t • x) := fun j => by
  rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, h, smul_zero]

end Pin

end Results.YMSquareBound.Range
