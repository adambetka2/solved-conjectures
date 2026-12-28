module

public import Gromov.CurvedNonlinear.Tools.RadialChange
public import Gromov.CurvedNonlinear.Tools.VerticalSpan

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
variable [Fintype κ] [Fintype ι] {δ : κ → Derivation ℚ L L}
    {u : R →+* W} {x : ι → W} {P : MvPolynomial ι R}

omit [Fintype κ] [Fintype ι] [CharZero L] [Algebra ℚ R] in
lemma residue_eval (W : ValuationSubring L) (u : R →+* W) (x : ι → W) (P : MvPolynomial ι R) :
    eval₂Hom ((residue W).comp u) (fun i => residue W (x i)) P = 0 ↔
      W.valuation (eval₂Hom (W.toSubring.subtype.comp u) (fun i => (x i : L)) P) < 1 := by
  rw [← map_eval₂Hom,residue_eq_zero_iff,W.valuation_lt_one_iff]
  change W.valuation (W.toSubring.subtype _) < 1 ↔ _
  rw [map_eval₂Hom]
  rfl

omit [Fintype κ] [Fintype ι] [CharZero L] [Algebra ℚ R] in
lemma eval_lift (hu : W.toSubring.subtype.comp u = (algebraMap F L).comp p)
    (hx : ∀ i, (x i : L) = z i) (P : MvPolynomial ι R) :
    (eval₂Hom u x P : L) = eval₂Hom ((algebraMap F L).comp p) z P := by
  change W.toSubring.subtype _ = _
  rw [map_eval₂Hom,hu,show (fun i => W.toSubring.subtype (x i)) = z from funext hx]

omit [Fintype κ] in
lemma fiber_derivative {q : R →+* L} (ht : ∀ a, T (q a) = 0)
    (z : ι → L) (P : MvPolynomial ι R) :
    T (eval₂Hom q z P) = ∑ i, fiberGradient q z P i * T (z i) := by
  have hh (a) : T (q a) = q ((0 : Derivation ℚ R R) a) := by rw [ht]; exact (map_zero q).symm
  have he := at_field hh z P
  have hz : dx (0 : Derivation ℚ R R) P = 0 := by
    ext d
    rw [dx_coeff];rfl
  rw [hz,map_zero,zero_add] at he
  exact he

omit [Fintype κ] in
lemma fiber_linear {y : L} (ht : ∀ a : F, T (algebraMap F L a) = 0)
    {c : ι → F} (he : y = ∑ i, algebraMap F L (c i) * z i) :
    T y = ∑ i, algebraMap F L (c i) * T (z i) := by
  simp only [he,map_sum,Derivation.leibniz,ht,mul_zero,add_zero,smul_eq_mul]

lemma correct_gradient (hu : W.toSubring.subtype.comp u = (algebraMap F L).comp p)
    (hx : ∀ i, (x i : L) = z i) (ho : overRing V W)
    (hf : Slice.Fractions p)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range w)) (z i))
    (hl : ∀ j, linearEntry V z (w j))
    (hd : ∀ k (b : F), δ k (algebraMap F L b) = 0)
    (hw : ∀ k j, δ k (w j) = if j = k then 1 else 0)
    (hs : ∀ k, W.valuation (δ k (eval₂Hom ((algebraMap F L).comp p) z P)) < 1) :
    ∃ a : ι → W, (fun i => (a i : L)) ∈ fiberRows ((algebraMap F L).comp p) z ∧
      residue W ∘ a = fiberGradient ((residue W).comp u) (fun i => residue W (x i)) P := by
  choose c hc he using hl
  let q := (algebraMap F L).comp p
  let t (j) : W := ⟨_,(W.valuation_le_one_iff _).mp (hs j).le⟩
  let C (j i) : W := ⟨_,(ho _).mpr (hc j i)⟩
  let a (i) := eval₂Hom u x (pderiv i P) - ∑ j, t j * C j i
  have hC (j i) : W.toSubring.subtype (C j i) = algebraMap F L (c j i) := rfl
  have ht (j) : W.toSubring.subtype (t j) = δ j (eval₂Hom q z P) := rfl
  have he' (i) : (a i : L) = fiberGradient q z P i -
      ∑ j, δ j (eval₂Hom q z P) * algebraMap F L (c j i) := by
    change W.toSubring.subtype (a i) = _
    simp only [a,map_sub,map_sum,map_mul,hC,ht]
    rw [show W.toSubring.subtype (eval₂Hom u x (pderiv i P)) = fiberGradient q z P i from
      eval_lift hu hx _]
  refine ⟨a,fiber_span hf ha hd hw ?_,?_⟩
  · intro k
    simp only [he',sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm (f := fun i j =>
      δ j (eval₂Hom q z P) * (algebraMap F L (c j i) * δ k (z i)))]
    have hh (j) := (fiber_linear (hd k) (he j)).symm.trans (hw k j)
    simp only [← Finset.mul_sum,hh,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,sub_eq_zero]
    exact (fiber_derivative (q := q) (fun a => hd k (p a)) z P).symm
  have ht' (j) : residue W (t j) = 0 := by
    rw [residue_eq_zero_iff,W.valuation_lt_one_iff]
    exact hs j
  funext i
  simp only [Function.comp_apply,a,fiberGradient,map_sub,map_sum,map_mul,ht',zero_mul,
    Finset.sum_const_zero,sub_zero,map_eval₂Hom]

omit [Fintype κ] in
lemma residue_chain (hu : W.toSubring.subtype.comp u = (algebraMap F L).comp p)
    (hx : ∀ i, (x i : L) = z i)
    {d : Derivation ℚ R R}
    (ht : ∀ a, T (((algebraMap F L).comp p) a) = ((algebraMap F L).comp p) (d a))
    {b : ι → W} (hb : ∀ i, (b i : L) = T (z i))
    (hs : W.valuation (T (eval₂Hom ((algebraMap F L).comp p) z P)) < 1) :
    eval₂Hom ((residue W).comp u) (fun i => residue W (x i)) (dx d P) +
      (∑ j, fiberGradient ((residue W).comp u) (fun i => residue W (x i)) P j *
        residue W (b j)) = 0 := by
  let B := eval₂Hom u x (dx d P) + ∑ j, eval₂Hom u x (pderiv j P) * b j
  have he : (B : L) = T (eval₂Hom ((algebraMap F L).comp p) z P) := by
    change W.toSubring.subtype B = _
    have hh (A) : W.toSubring.subtype (eval₂Hom u x A) =
        eval₂Hom ((algebraMap F L).comp p) z A := eval_lift hu hx A
    have hc (j) : W.toSubring.subtype (b j) = T (z j) := hb _
    simp only [B,map_add,map_sum,map_mul,hh,hc,at_field ht]
  have hz : residue W B = 0 := by
    rw [residue_eq_zero_iff,W.valuation_lt_one_iff,he];exact hs
  simpa only [B,map_add,map_sum,map_mul,map_eval₂Hom,fiberGradient] using hz

end Gromov.CurvedNonlinear.Characteristic.Simple
end
