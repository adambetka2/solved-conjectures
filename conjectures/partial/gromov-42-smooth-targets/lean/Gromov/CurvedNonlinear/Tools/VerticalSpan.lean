module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Gromov.Curved.Slice.Tangent
public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPolynomial IsLocalRing
open scoped Classical

variable {F L ι : Type} [Field F] [Field L] [Algebra F L] {V : ValuationSubring F}
    {W : ValuationSubring L} {z : ι → L}
variable {R κ : Type} [CommRing R] [Algebra ℚ R] [CharZero L] {p : R →+* F}
    {w : κ → L} {T : Derivation ℚ L L}

lemma derivative_zero {a : L} (ht : ∀ b : F, T (algebraMap F L b) = 0)
    (ha : IsAlgebraic F a) : T a = 0 := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap F L).injective).mpr inferInstance
  let R := minpoly F a
  let P := R.map (algebraMap F L)
  have he : Polynomial.eval a P = 0 := by
    rw [Polynomial.eval_map_algebraMap]; exact minpoly.aeval F a
  have hd : Polynomial.eval a P.derivative ≠ 0 := by
    rw [Polynomial.derivative_map,Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a)
  have hz : (T.mapCoeffs P).coeff = 0 := by
    ext i
    change T (P.coeff i) = 0
    rw [Polynomial.coeff_map,ht]
  have hh := T.apply_eval_eq a P
  rw [he,map_zero,smul_eq_mul] at hh
  have hn := eq_neg_of_add_eq_zero_right hh.symm
  change _ = -(T.mapCoeffs P).coeff.sum _ at hn
  rw [hz,Finsupp.sum_zero_index,neg_zero] at hn
  exact (mul_eq_zero.mp hn).resolve_left hd

variable [Fintype κ] {δ : κ → Derivation ℚ L L}

lemma vertical_derivative (ht : ∀ b : F, T (algebraMap F L b) = 0)
    (hd : ∀ k (b : F), δ k (algebraMap F L b) = 0)
    (hw : ∀ k j, δ k (w j) = if j = k then 1 else 0)
    {a : L} (ha : IsAlgebraic (IntermediateField.adjoin F (Set.range w)) a) :
    T a = ∑ k, T (w k) * δ k a := by
  let G := T - ∑ k, T (w k) • δ k
  have he (x : L) : G x = T x - ∑ k, T (w k) * δ k x := by
    let l : Derivation ℚ L L →+ L := ⟨⟨fun d => d x,rfl⟩,fun _ _ => rfl⟩
    exact congrArg (T x - ·) (map_sum l (fun k => T (w k) • δ k) Finset.univ)
  have hz : G a = 0 := by
    apply derivative_zero _ ha
    intro b
    obtain ⟨b,hb⟩ := b
    change G b = 0
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      simp [he,hw,mul_ite]
    | algebraMap x => simp [he,ht,hd]
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | inv x _ hx => rw [Derivation.leibniz_inv,hx,smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz,hx,hy,smul_zero,smul_zero,zero_add]
  rwa [he,sub_eq_zero] at hz

variable [Fintype ι]

def fiberGradient (q : R →+* L) (z : ι → L) (A : MvPolynomial ι R) (i : ι) :=
  eval₂Hom q z (pderiv i A)

lemma tangent_extension (q : R →+* L) {v : ι → L}
    (h : ∀ A, eval₂Hom q z A = 0 → ∑ i, fiberGradient q z A i * v i = 0) :
    ∃ T : Derivation ℚ L L, (∀ a, T (q a) = 0) ∧ ∀ i, T (z i) = v i := by
  let ψ := eval₂Hom q z
  let a : MvPolynomial ι R →ₐ[ℚ] L := { ψ with
    commutes' := fun c => DFunLike.congr_fun
      (RingHom.ext_rat (ψ.comp (algebraMap ℚ _)) (algebraMap ℚ L)) c }
  let d (A) := ∑ i, ψ (pderiv i A) * v i
  have had (A B) : d (A+B) = d A + d B := by
    simp [d,add_mul,Finset.sum_add_distrib]
  have hmu (A B) : d (A*B) = a A * d B + a B * d A := by
    change _ = ψ A * d B + ψ B * d A
    simp [d,Derivation.leibniz,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hco (x : ℚ) : d (algebraMap ℚ _ x) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℚ R (MvPolynomial ι R)]
    change d (C (algebraMap ℚ R x)) = 0
    simp only [d,pderiv_C,map_zero,zero_mul,Finset.sum_const_zero]
  obtain ⟨T,he⟩ := Extension.extend a d had hmu hco h
  have hh (A) : T (eval₂Hom q z A) = d A := he A
  refine ⟨T,fun x => ?_,fun i => ?_⟩
  · simpa [d] using hh (C x)
  simpa [d,pderiv_X,Pi.single_apply,ite_mul] using hh (X i)

def fiberRows (q : R →+* L) (z : ι → L) :=
  Submodule.span L (fiberGradient q z '' (RingHom.ker (eval₂Hom q z) : Set (MvPolynomial ι R)))

omit [Fintype κ] [Fintype ι] [Algebra ℚ R] in
lemma fraction_constants (hf : Slice.Fractions p)
    (ht : ∀ a : R, T ((algebraMap F L).comp p a) = 0) :
    ∀ x : F, T (algebraMap F L x) = 0 := by
  intro x
  obtain ⟨d,a,hd,ha⟩ := hf x
  have he := ht a
  rw [RingHom.comp_apply,ha,map_mul,Derivation.leibniz,show T (algebraMap F L (p d)) = 0
    from ht d,smul_zero,add_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hd)

theorem fiber_span (hf : Slice.Fractions p)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range w)) (z i))
    (hd : ∀ k (b : F), δ k (algebraMap F L b) = 0)
    (hw : ∀ k j, δ k (w j) = if j = k then 1 else 0)
    {a : ι → L} (h : ∀ k, ∑ i, a i * δ k (z i) = 0) :
    a ∈ fiberRows ((algebraMap F L).comp p) z := by
  by_contra hn
  obtain ⟨l,hl,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let v (i : ι) := l (Pi.single i (1 : L))
  have he (b : ι → L) : l b = ∑ i, b i * v i := by
    have hh : ∑ i, b i • (Pi.single i (1 : L) : ι → L) = b := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    conv_lhs => rw [← hh,map_sum]
    simp [v]
  let q := (algebraMap F L).comp p
  have ht (A) (hA : eval₂Hom q z A = 0) : ∑ i, fiberGradient q z A i * v i = 0 := by
    rw [← he]
    have hm : l (fiberGradient q z A) ∈ (fiberRows q z).map l :=
      ⟨_,Submodule.subset_span (Set.mem_image_of_mem _ (show A ∈ RingHom.ker _ from hA)),rfl⟩
    rw [hz,Submodule.mem_bot] at hm
    exact hm
  obtain ⟨T,hT,hv⟩ := tangent_extension q ht
  have hC := fraction_constants hf hT
  have hh (i) : v i = ∑ k, T (w k) * δ k (z i) :=
    (hv i).symm.trans (vertical_derivative hC hd hw (ha i))
  apply hl
  simp only [he,hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by
    simp only [mul_left_comm _ (T (w k)),← Finset.mul_sum,h,mul_zero]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
