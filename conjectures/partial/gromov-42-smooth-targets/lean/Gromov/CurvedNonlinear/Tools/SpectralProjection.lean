module

public import Gromov.CurvedNonlinear.Tools.RowFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix Polynomial
open scoped Classical

variable {d : ℕ} {K : Type} [Field K]

lemma trace_adjoin {A : Square d K} (f : Square d K →ₗ[K] K) (h : ∀ i : ℕ, f (A^i) = 0)
    {C : Square d K} (hc : C ∈ Algebra.adjoin K ({A} : Set (Square d K))) : f C = 0 := by
  obtain ⟨P,rfl⟩ := Algebra.adjoin_mem_exists_aeval K A hc
  clear hc
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,map_smul,h,smul_zero]

def traceProduct (A B : Square d K) : Square d K →ₗ[K] K where
  toFun X := trace (A * X * B)
  map_add' X Y := by rw [mul_add,add_mul,trace_add]
  map_smul' a X := by rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul];rfl

theorem trace_projected {A B O X Y : Square d K}
    (h : ∀ a b : ℕ, trace (A^a * B^b * O) = 0)
    (hx : X ∈ Algebra.adjoin K ({A} : Set (Square d K)))
    (hy : Y ∈ Algebra.adjoin K ({B} : Set (Square d K))) :
    trace (X * Y * O) = 0 := by
  apply trace_adjoin (traceProduct X O) _ hy
  intro b
  change trace (X * B^b * O) = 0
  rw [Matrix.mul_assoc,← one_mul X]
  apply trace_adjoin (traceProduct 1 (B^b * O)) _ hx
  intro a
  change trace (1 * A^a * (B^b * O)) = 0
  rw [one_mul,← Matrix.mul_assoc,h]

lemma partial_inverse (T : Square d K) :
    ∃ (k : ℕ) (G : Square d K), G ∈ Algebra.adjoin K ({T} : Set (Square d K)) ∧
      T^k * (T * G) = T^k := by
  let k := rootMultiplicity 0 T.charpoly
  obtain ⟨Q,hq,hn⟩ := T.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    T.charpoly_monic.ne_zero 0
  rw [map_zero,sub_zero] at hq hn
  have hc : Q.coeff 0 ≠ 0 := mt X_dvd_iff.mpr hn
  have hh := T.aeval_self_charpoly
  rw [hq,map_mul,map_pow,aeval_X] at hh
  have hg := congrArg (aeval T) (X_mul_divX_add Q)
  rw [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at hg
  rw [← hg,mul_add,Matrix.mul_smul,mul_one] at hh
  refine ⟨k,-(Q.coeff 0)⁻¹ • aeval T Q.divX,
    Subalgebra.smul_mem _ (aeval_mem_adjoin_singleton K T) _,?_⟩
  rw [Matrix.mul_smul,Matrix.mul_smul,eq_neg_of_add_eq_zero_left hh,
    neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hc]

lemma spectral_projector (T : Square d K) {v : Column d K} (hv : v ᵥ* T = 0) :
    ∃ e ∈ Algebra.adjoin K ({T} : Set (Square d K)), IsIdempotentElem e ∧
      IsNilpotent (e * T) ∧ v ᵥ* e = v := by
  obtain ⟨k,G,hG,ht⟩ := partial_inverse T
  let P := T * G
  let e := 1 - P^(k+1)
  let S := Algebra.adjoin K ({T} : Set (Square d K))
  have hm : e ∈ S := S.sub_mem S.one_mem
    (S.pow_mem (S.mul_mem (Algebra.subset_adjoin rfl) hG) _)
  have hc := Algebra.commute_of_mem_adjoin_self hm
  have hp (m : ℕ) : T^k * P^m = T^k := by
    induction m with
    | zero => rw [pow_zero,mul_one]
    | succ m ih => rw [pow_succ,← Matrix.mul_assoc,ih];exact ht
  have he : T^k * e = 0 := by rw [show e = _ from rfl,mul_sub,mul_one,hp,sub_self]
  have hg : e * T^k = 0 := (hc.symm.pow_right _).eq.trans he
  refine ⟨e,hm,?_,⟨k+1,?_⟩,?_⟩
  · have hx : e * P^(k+1) = 0 := by
      unfold P
      rw [(Algebra.commute_of_mem_adjoin_self hG).mul_pow,pow_succ,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,hg,zero_mul,zero_mul]
    change e * (1 - P^(k+1)) = e
    rw [mul_sub,mul_one,hx,sub_zero]
  · rw [hc.symm.mul_pow,pow_succ e,pow_succ T,← Matrix.mul_assoc,Matrix.mul_assoc _ e,hg,
      mul_zero,zero_mul]
  change v ᵥ* (1 - (T * G)^(k+1)) = v
  rw [vecMul_sub,vecMul_one,pow_succ',← vecMul_vecMul,← vecMul_vecMul,hv,zero_vecMul,
    zero_vecMul,sub_zero]

lemma eigen_projector (A : Square d K) {v : Column d K} {a : K}
    (hv : v ᵥ* A = a • v) :
    ∃ e ∈ Algebra.adjoin K ({A} : Set (Square d K)), IsIdempotentElem e ∧
      IsNilpotent (e * (A - a • 1)) ∧ v ᵥ* e = v := by
  let T := A - a • 1
  have hh : v ᵥ* T = 0 := by
    rw [show T = _ from rfl,vecMul_sub,vecMul_smul,vecMul_one,hv,sub_self]
  obtain ⟨e,he,h⟩ := spectral_projector T hh
  let S := Algebra.adjoin K ({A} : Set (Square d K))
  have hl : Algebra.adjoin K ({T} : Set (Square d K)) ≤ S := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr (S.sub_mem (Algebra.subset_adjoin rfl)
      (S.smul_mem S.one_mem _))
  exact ⟨e,hl he,h⟩

lemma product_nilpotent {A P Q : Square d K} {a : K}
    (hp : IsNilpotent (P * (A - a • 1))) (hc : Commute P Q) (ha : Commute A Q) :
    IsNilpotent (P * Q * (A - a • 1)) := by
  rw [hc.eq,Matrix.mul_assoc]
  exact (hc.symm.mul_right (ha.symm.sub_right
    ((Commute.one_right Q).smul_right a))).isNilpotent_mul_left hp

theorem joint_projector {A B O : Square d K} {v : Column d K} {a b : K}
    (hc : Commute A B) (h : ∀ i j : ℕ, trace (A^i * B^j * O) = 0)
    (hv : v ≠ 0) (ha : v ᵥ* A = a • v) (hb : v ᵥ* B = b • v) :
    ∃ P : Square d K, P ≠ 0 ∧ IsIdempotentElem P ∧ Commute A P ∧ Commute B P ∧
      IsNilpotent (P * (A - a • 1)) ∧ IsNilpotent (P * (B - b • 1)) ∧ trace (P * O) = 0 := by
  obtain ⟨X,hX,hx,hxa,hvX⟩ := eigen_projector A ha
  obtain ⟨Y,hY,hy,hyb,hvY⟩ := eigen_projector B hb
  have hAY := Algebra.commute_of_mem_adjoin_singleton_of_commute hY hc
  have hBX := Algebra.commute_of_mem_adjoin_singleton_of_commute hX hc.symm
  have hXY := Algebra.commute_of_mem_adjoin_singleton_of_commute hY hBX.symm
  refine ⟨X*Y,?_,?_,(Algebra.commute_of_mem_adjoin_self hX).mul_right hAY,
    hBX.mul_right (Algebra.commute_of_mem_adjoin_self hY),product_nilpotent hxa hXY hAY,
    ?_,trace_projected h hX hY⟩
  · intro he
    have hh : v ᵥ* (X*Y) = v := by rw [← vecMul_vecMul,hvX,hvY]
    rw [he,vecMul_zero] at hh
    exact hv hh.symm
  · show X*Y*(X*Y) = X*Y
    rw [hXY.symm.mul_mul_mul_comm,hx.eq,hy.eq]
  rw [hXY.eq]
  exact product_nilpotent hyb hXY.symm hBX

end Gromov.CurvedNonlinear.Characteristic.Simple
end
