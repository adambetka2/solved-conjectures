module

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

def gaussPoint (V : ValuationSubring F) (z : ι → L) (W : ValuationSubring L) :=
  ∀ P : MvPolynomial ι V,
    W.valuation (aeval z (MvPolynomial.map V.toSubring.subtype P)) ≤ 1 ∧
    (W.valuation (aeval z (MvPolynomial.map V.toSubring.subtype P)) < 1 ↔
      MvPolynomial.map (residue V) P = 0)

def overRing (V : ValuationSubring F) (W : ValuationSubring L) :=
  ∀ x : F, algebraMap F L x ∈ W ↔ x ∈ V

theorem gauss_point (V : ValuationSubring F) (hz : AlgebraicIndependent F z) :
    ∃ W, gaussPoint V z W := by
  let u := (aeval z).toRingHom.comp (MvPolynomial.map V.toSubring.subtype)
  let J := RingHom.ker (MvPolynomial.map (σ := ι) (residue V))
  have hj : J.IsPrime := RingHom.ker_isPrime _
  have hu : Function.Injective u :=
    fun _ _ he => MvPolynomial.map_injective _ V.toSubring.subtype_injective (hz he)
  obtain ⟨W,a,ha,hr⟩ := dominate hj (((RingHom.injective_iff_ker_eq_bot _).mp hu).le.trans
    (show ⊥ ≤ J from bot_le)) u rfl
  refine ⟨W,fun P => ?_⟩
  have he : (a P : L) = aeval z (MvPolynomial.map V.toSubring.subtype P) :=
    DFunLike.congr_fun ha _
  rw [← he]
  exact ⟨W.valuation_le_one _,by
    rw [← W.valuation_lt_one_iff,← residue_eq_zero_iff,← RingHom.comp_apply,
      ← RingHom.mem_ker,hr]; rfl⟩

lemma gaussPoint.over (h : gaussPoint V z W) : overRing V W := by
  intro x
  constructor
  · intro hx
    by_contra he
    have hz : x ≠ 0 := fun hh => he (hh ▸ V.zero_mem)
    let y : V := ⟨x⁻¹,(V.mem_or_inv_mem x).resolve_left he⟩
    have hh : residue V y = 0 := by
      rw [residue_eq_zero_iff,V.valuation_lt_one_iff]
      change V.valuation x⁻¹ < 1
      rw [map_inv₀,inv_lt_one₀ (V.valuation.pos_iff.mpr hz)]
      exact lt_of_not_ge (mt (V.valuation_le_one_iff _).mp he)
    have ht := (h (C y)).2.mpr (by rw [map_C,hh,map_zero])
    rw [map_C,aeval_C,show V.toSubring.subtype y = x⁻¹ from rfl,map_inv₀,map_inv₀] at ht
    rw [inv_lt_one₀ (W.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hz))] at ht
    exact ht.not_ge ((W.valuation_le_one_iff _).mpr hx)
  intro hx
  have hh := (h (C (⟨x,hx⟩ : V))).1
  rw [map_C,aeval_C] at hh
  exact (W.valuation_le_one_iff _).mp hh

lemma gaussPoint.unit (h : gaussPoint V z W) (i : ι) : W.valuation (z i) = 1 := by
  have h' := h (X i)
  rw [map_X,aeval_X,map_X] at h'
  exact le_antisymm h'.1 (not_lt.mp (mt h'.2.mp (X_ne_zero _)))

lemma overRing.lt (h : overRing V W) (x : F) :
    W.valuation (algebraMap F L x) < 1 ↔ V.valuation x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hu := h (x⁻¹)
  rw [← W.valuation_le_one_iff,← V.valuation_le_one_iff,map_inv₀,map_inv₀,map_inv₀,
    inv_le_one₀ (W.valuation.pos_iff.mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hx)),
    inv_le_one₀ (V.valuation.pos_iff.mpr hx)] at hu
  exact not_le.symm.trans (hu.not.trans not_le)

theorem normalize_poly (V : ValuationSubring F) {P : MvPolynomial ι F} (hp : P ≠ 0) :
    ∃ (c : F) (R : MvPolynomial ι V), c ≠ 0 ∧ MvPolynomial.map V.toSubring.subtype R = C c * P ∧
      MvPolynomial.map (residue V) R ≠ 0 := by
  obtain ⟨k,hk,hk'⟩ := Finset.exists_max_image P.support (fun i => V.valuation (P.coeff i))
    (support_nonempty.mpr hp)
  have hc := mem_support_iff.mp hk
  let c := (P.coeff k)⁻¹
  have he : C c * P ∈ Set.range (MvPolynomial.map V.toSubring.subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_C_mul]
    suffices h : c * P.coeff i ∈ V from ⟨⟨_,h⟩,rfl⟩
    rw [← V.valuation_le_one_iff,map_mul,show c = _ from rfl,map_inv₀,
      inv_mul_le_one₀ (V.valuation.pos_iff.mpr hc)]
    by_cases hi : i ∈ P.support
    · exact hk' _ hi
    rw [notMem_support_iff.mp hi,map_zero]
    exact zero_le
  obtain ⟨R,hR⟩ := he
  refine ⟨c,R,inv_ne_zero hc,hR,?_⟩
  have hm : R.coeff k = 1 := by
    apply V.toSubring.subtype_injective
    rw [← coeff_map,hR,coeff_C_mul,map_one]
    exact inv_mul_cancel₀ hc
  intro hh
  have he := eq_zero_iff.mp hh k
  rw [coeff_map,hm,map_one] at he
  exact one_ne_zero he

end Gromov.CurvedNonlinear.Characteristic.Simple
end
