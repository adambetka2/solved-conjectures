module

public import SquareGap.Range.LinkVectors
public import SquareGap.LinkIntegral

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

def axis (j : Fin 4) : SU2 :=
  ⟨fun i => if i = j then 1 else 0, by fin_cases j <;> norm_num⟩

lemma dot_axis (u : SU2) (j : Fin 4) : qdot u.1 (axis j).1 = u.1 j := by
  fin_cases j <;> simp [qdot, axis]

lemma coord_mul (u v : SU2) (j : Fin 4) : (u * v).1 j = qdot u.1 (axis j * v⁻¹).1 := by
  rw [← dot_axis, qdot_su2_eq_normTrace_mul_inv, qdot_su2_eq_normTrace_mul_inv, mul_inv_rev, inv_inv, mul_assoc]

lemma vmf_mean {b : ℝ} (hb : 0 ≤ b) (p q : SU2) (j : Fin 4) :
    su2Expect (fun a => b * p.1 a) (fun u => (u * q).1 j) = su2Mean b * (p * q).1 j := by
  have n : qnormSq (fun a => b * p.1 a) = b ^ 2 := by
    have d := qnormSq_su2 p
    unfold qnormSq qdot at d ⊢
    linear_combination b ^ 2 * d
  simp_rw [coord_mul]
  have e := su2_vmf_mean_qdot_eq (fun a => b * p.1 a) (axis j * q⁻¹).1
  dsimp only at e
  rw [n, Real.sqrt_sq hb] at e
  rw [e]
  split_ifs with h
  · rw [h, mean_eq_zero, zero_mul]
  · have f : qdot (fun a => b * p.1 a) (axis j * q⁻¹).1 = b * qdot p.1 (axis j * q⁻¹).1 := by
      unfold qdot
      ring
    rw [f]
    field_simp

def Linear (S : Scalar) (i : Fin 4) (b : ℝ) (p : Word) : Prop :=
  ∀ u, ∃ d : ℝ, ∀ v, S (Function.update u i v) = qdot v.1 (fun a => b * (p u).1 a) + d

variable {b r : ℝ} {S : Scalar} {p q w : Word} {i : Fin 4}

theorem Linear.avg (l : Linear S i b p) (hb : 0 ≤ b) (hq : Fixed i q) (j : Fin 4) :
    (heatBath S).avg i (vec (edge i * q) j) = su2Mean b • vec (p * q) j := by
  ext u
  obtain ⟨d, h⟩ := l u
  change singleLinkCond S i (vec (edge i * q) j) u = su2Mean b * ((p u) * (q u)).1 j
  have f (v : SU2) : vec (edge i * q) j (Function.update u i v) = (v * q u).1 j := by
    simp only [vec, edge, ContinuousMap.coe_mk, mul_apply, Function.update_self, hq u v]
  unfold singleLinkCond singleLinkZ
  simp_rw [h, f, Real.exp_add, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const, ← div_eq_inv_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  exact vmf_mean hb (p u) (q u) j

lemma Linear.product (l : Linear S i b p) (hb : 0 ≤ b) (hq : Fixed i q) (hw : Fixed i w) :
    gram S (edge i * q) w = su2Mean b * gram S (p * q) w := by
  unfold gram
  rw [sumForm_apply, sumForm_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e := (heatBath S).avg_symm i (vec (edge i * q) j) (vec w j)
  rw [l.avg hb hq, hw.const, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  exact e.symm

lemma Linear.first (l : Linear S i b p) (hb : 0 ≤ b) (hw : Fixed i w) :
    gram S (edge i) w = su2Mean b * gram S p w := by
  simpa only [mul_one] using l.product hb (fixed_one i) hw

lemma Linear.move (l : Linear S i b p) (hb : 0 ≤ b) (hq : Fixed i q) (j : Fin 4) :
    (heatBath S).form (vec (edge i * q) j) (heatBath S).one =
      su2Mean b * (heatBath S).form (vec (p * q) j) (heatBath S).one := by
  have e := (heatBath S).avg_symm i (vec (edge i * q) j) (heatBath S).one
  rw [l.avg hb hq, HeatBath.avg_one, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  exact e.symm

abbrev X := edge 0
abbrev A := edge 1
abbrev B := edge 2
abbrev Y := edge 3
def D := A * B⁻¹

lemma free_first : Linear (action b r) 0 b (Y * D⁻¹) := by
  intro u
  refine ⟨outer (fields r) 0 u, fun v => ?_⟩
  have h : staple 0 u = (Y * D⁻¹) u := by
    change (u 1 * (u 2)⁻¹ * (u 3)⁻¹)⁻¹ = u 3 * (u 1 * (u 2)⁻¹)⁻¹
    rw [mul_inv_rev, inv_inv]
  rw [action, square_update, h]
  simp [fields]

lemma free_last : Linear (action b r) 3 b (X * D) := by
  intro u
  refine ⟨outer (fields r) 3 u, fun v => ?_⟩
  have h : staple 3 u = (X * D) u := by
    change (u 2 * (u 1)⁻¹ * (u 0)⁻¹)⁻¹ = u 0 * (u 1 * (u 2)⁻¹)
    simp
  rw [action, square_update, h]
  simp [fields]

def unpinned (r : ℝ) : Scalar := squareAction 0 (fields r)

lemma erase (b r : ℝ) (u : U) : marg (action b r) 0 u = unpinned r u + psiSU2 (b ^ 2) := by
  have a : ∀ t : ℝ, marg (action t r) 0 u = psiSU2 (t ^ 2) + outer (fields r) 0 u := by
    intro t
    rw [action, marg_square]
    congr 2
    have d := qnormSq_su2 (staple 0 u)
    change qnormSq (fun j => (0 : ℝ) + t * (staple 0 u).1 j) = t ^ 2
    simp only [zero_add]
    unfold qnormSq qdot at d ⊢
    linear_combination t ^ 2 * d
  rw [a, add_comm]
  congr 1
  unfold outer unpinned
  change _ = 0 * SU2.normTrace (square u) + ∑ j, qdot (u j).1 (fields r j)
  rw [zero_mul, zero_add, ← add_sum_erase _ _ (mem_univ 0)]
  simp [fields, qdot]

lemma pin_first : Linear (unpinned r) 1 r 1 := by
  intro u
  refine ⟨outer (fields r) 1 u, fun v => ?_⟩
  rw [unpinned, square_update]
  simp [fields]
  rfl

lemma pin_last : Linear (unpinned r) 2 r 1 := by
  intro u
  refine ⟨outer (fields r) 2 u, fun v => ?_⟩
  rw [unpinned, square_update]
  simp [fields]
  rfl

lemma gram_erase (b r : ℝ) (hp : Fixed 0 p) (hq : Fixed 0 q) :
    gram (action b r) p q = gram (unpinned r) p q := by
  have off : ∀ u v, product p q (Function.update u 0 v) = product p q u := by
    intro u v
    rw [product_apply, product_apply, hp u v, hq u v]
  rw [gram_eq, gram_eq]
  have aux (S : Scalar) : (heatBath S).form (product p q) 1 = gibbsExpect S (product p q) := by
    rw [heatBath_form]
    exact congrArg (gibbsExpect S) (funext fun u => mul_one _)
  rw [aux, aux]
  exact ((expect_marg _ _ (F := product p q) off).symm.trans (expect_shift (erase b r) _))

end Pin

end Results.YMSquareBound.Range
