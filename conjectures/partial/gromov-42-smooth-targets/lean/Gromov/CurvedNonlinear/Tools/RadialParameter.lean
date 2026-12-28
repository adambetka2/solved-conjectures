module

public import Gromov.CurvedNonlinear.Tools.RadialChange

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

lemma radial_algebraic (hz : conical F z) (P : MvPolynomial ι V)
    {b : ι → V} (hu : IsUnit (eval b P))
    (he : aeval z (MvPolynomial.map V.toSubring.subtype P) = 0)
    (B : IntermediateField F L) {t : L} (ht : ∀ i, z i - t * directionAt b i ∈ B) :
    IsAlgebraic B t := by
  by_cases hn : t = 0
  · rw [hn]; exact isAlgebraic_zero
  let y (i) : B := ⟨_,ht i⟩
  let c (i) : B := algebraMap F B (b i : F)
  let R := MvPolynomial.map V.toSubring.subtype P
  let T (Q : MvPolynomial ι F) := Conormal.line c y (MvPolynomial.map (algebraMap F B) Q)
  have hh (s : L) (Q : MvPolynomial ι F) :
      Polynomial.aeval s (T Q) = aeval (fun i => directionAt b i + s * (y i : L)) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [T,Conormal.line,map_C,eval₂Hom_C,Polynomial.aeval_C,aeval_C]
      rfl
    | add p q hp hq => simp only [T,map_add] at hp hq ⊢;rw [hp,hq]
    | mul_X p i hp =>
      simp only [T,Conormal.line,map_mul,map_X,eval₂Hom_X',Polynomial.aeval_X,
        map_add,Polynomial.aeval_C,aeval_X] at hp ⊢
      rw [hp]
      rfl
  have hh' : IsAlgebraic B t⁻¹ := by
    refine ⟨T R,?_,?_⟩
    · intro h
      have hw := hh 0 R
      simp only [h,map_zero,zero_mul,add_zero] at hw
      exact direction_eval (L := L) P hu hw.symm
    rw [hh]
    have ha : (fun i => directionAt b i + t⁻¹ * (y i : L)) = t⁻¹ • z := by
      funext i
      change directionAt b i + t⁻¹ * (z i - t * directionAt b i) = t⁻¹ * z i
      rw [mul_sub,← mul_assoc,inv_mul_cancel₀ hn,one_mul,add_sub_cancel]
    rw [ha]
    exact hz _ he _
  simpa using hh'.inv

lemma algebraic_parameter (hz : conical F z) (P : MvPolynomial ι V)
    {b : ι → V} (hu : IsUnit (eval b P))
    (he : aeval z (MvPolynomial.map V.toSubring.subtype P) = 0)
    (B : IntermediateField F L) {t : L}
    (ht : ∀ i, IsAlgebraic B (z i - t * directionAt b i)) :
    ∀ i, IsAlgebraic B (z i) := by
  let A := algebraicClosure B L
  have ha := radial_algebraic hz P hu he (A.restrictScalars F) (t := t)
    (fun i => mem_algebraicClosure_iff.mpr (ht i))
  change IsAlgebraic A t at ha
  have hb : IsAlgebraic B t := ha.restrictScalars B
  intro i
  have hh : IsAlgebraic B (directionAt b i : L) :=
    isAlgebraic_algebraMap (R := B) (algebraMap F B (b i : F))
  simpa using (ht i).add (hb.mul hh)

lemma linear_subtract [Fintype ι] {x y : L} (hx : linearEntry V z x)
    (hy : linearEntry V z y) {a : F} (ha : a ∈ V) :
    linearEntry V z (x - algebraMap F L a * y) := by
  obtain ⟨b,hb,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  refine ⟨fun i => b i - a * c i,fun i =>
    V.toSubring.sub_mem (hb i) (V.toSubring.mul_mem ha (hc i)),?_⟩
  simp only [map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]

lemma radial_cut [Fintype ι] (hz : conical F z) (P : MvPolynomial ι V)
    {b : ι → V} (hb : ∀ i, IsUnit (b i)) (hu : IsUnit (eval b P))
    (he : aeval z (MvPolynomial.map V.toSubring.subtype P) = 0)
    {j : ι} (hj : z j ≠ 0) :
    ∃ t : L, z j - t * directionAt b j = 0 ∧
      (∃ i, z i - t * directionAt b i ≠ 0) ∧
      ∀ i, linearEntry V z (z i - t * directionAt b i) := by
  let t := z j / directionAt b j
  have hn : (directionAt b j : L) ≠ 0 := ((hb j).map
    ((algebraMap F L).comp V.toSubring.subtype)).ne_zero
  have ht : t ≠ 0 := div_ne_zero hj hn
  refine ⟨t,sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm,?_,?_⟩
  · by_contra! h
    apply direction_eval (L := L) P hu
    have hh : directionAt b = t⁻¹ • z := by
      funext i
      rw [Pi.smul_apply,smul_eq_mul,sub_eq_zero.mp (h i),← mul_assoc,inv_mul_cancel₀ ht,one_mul]
    rw [hh]
    exact hz _ he _
  intro i
  have hv : (b i : F) / (b j : F) ∈ V := by
    rw [← V.valuation_le_one_iff,map_div₀,(V.valuation_eq_one_iff _).mp (hb i),
      (V.valuation_eq_one_iff _).mp (hb j),div_one]
  have hw := linear_subtract (linear_original V z i) (linear_original V z j) hv
  rw [map_div₀] at hw
  convert hw using 2
  simp only [t,directionAt]
  ring

theorem normalize_conical {ι : Type} [Fintype ι] {z : ι → L} (hv : unramifiedIntegers V.valuation)
    (hz : conical F z) (hne : ∃ i, z i ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (w : κ → L),
      AlgebraicIndependent F w ∧ (∀ j, linearEntry V z (w j)) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range w)) (z i)) ∧
      ∀ W : ValuationSubring L, overRing V W → (∀ j, w j ∈ W) → ∀ i, z i ∈ W := by
  obtain ⟨j,hj⟩ := hne
  by_cases hin : AlgebraicIndependent F z
  · refine ⟨ι,‹Fintype ι›,⟨j⟩,z,hin,linear_original V z,?_,fun _ _ h => h⟩
    exact fun i => isAlgebraic_algebraMap (R := IntermediateField.adjoin F (Set.range z))
      ⟨_,IntermediateField.subset_adjoin F _ (Set.mem_range_self i)⟩
  rw [algebraicIndependent_iff] at hin
  push Not at hin
  obtain ⟨Q,hq,hq'⟩ := hin
  obtain ⟨c,P,_,hp,hn⟩ := normalize_poly V hq'
  have he : aeval z (MvPolynomial.map V.toSubring.subtype P) = 0 := by
    rw [hp,map_mul,hq,mul_zero]
  obtain ⟨b,hb,hu⟩ := test_direction hv hn
  obtain ⟨t,ht,⟨i,hi⟩,hl⟩ := radial_cut hz P hb hu he hj
  let u (k : {k // k ≠ j}) := z k - t * directionAt b k
  have hlo (k) : linearEntry V z (u k) := hl _
  have hud := radial_linear hz hlo
  have hij : i ≠ j := fun h => hi (h.symm ▸ ht)
  obtain ⟨κ,hκ,hκ',w,hw,hl',ha,ho⟩ := normalize_conical hv hud ⟨⟨i,hij⟩,hi⟩
  refine ⟨κ,hκ,hκ',w,hw,fun k => linear_compose hlo (hl' k),?_,?_⟩
  · apply algebraic_parameter hz P hu he _ (t := t)
    intro k
    by_cases h : k = j
    · rw [h,ht]; exact isAlgebraic_zero
    exact ha ⟨k,h⟩
  intro W hW hw'
  have hk (k) : z k - t * directionAt b k ∈ W := by
    by_cases h : k = j
    · rw [h,ht]; exact W.zero_mem
    exact ho W hW hw' ⟨k,h⟩
  have htm := direction_integral hW hz P hu he hk
  intro k
  change z k ∈ W.toSubring
  simpa only [directionAt,sub_add_cancel] using W.toSubring.add_mem (hk k)
    (W.toSubring.mul_mem htm ((hW _).mpr (b k).property))
termination_by Fintype.card ι
decreasing_by exact Fintype.card_subtype_lt (x := j) (by simp)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
