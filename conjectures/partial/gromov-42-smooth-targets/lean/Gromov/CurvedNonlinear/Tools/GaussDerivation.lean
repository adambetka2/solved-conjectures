module

public import Gromov.Curved.Slice.Cone
public import Gromov.CurvedNonlinear.Tools.AlgebraicBound
public import Gromov.CurvedNonlinear.Tools.GaussPoint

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
variable [CharZero L] {D : Derivation ℚ L L}

lemma gaussPoint.integral_diff (h : gaussPoint V z W)
    (hd : ∀ a : F, W.valuation (D (algebraMap F L a)) ≤ W.valuation (algebraMap F L a))
    (hz : ∀ i, D (z i) ∈ W) (P : MvPolynomial ι V) :
    D (aeval z (MvPolynomial.map V.toSubring.subtype P)) ∈ W := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C,aeval_C]
    exact (W.valuation_le_one_iff _).mp ((hd _).trans ((W.valuation_le_one_iff _).mpr
      ((h.over _).mpr a.property)))
  | add p q hp hq =>
    rw [map_add,map_add,map_add]
    exact W.toSubring.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_X,map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact W.toSubring.add_mem (W.toSubring.mul_mem ((W.valuation_le_one_iff _).mp (h p).1) (hz i))
      (W.toSubring.mul_mem ((W.valuation_le_one_iff _).mp (h.unit i).le) hp)

lemma gaussPoint.poly_diff (h : gaussPoint V z W)
    (hd : ∀ a : F, W.valuation (D (algebraMap F L a)) ≤ W.valuation (algebraMap F L a))
    (hz : ∀ i, D (z i) ∈ W) (P : MvPolynomial ι F) :
    W.valuation (D (aeval z P)) ≤ W.valuation (aeval z P) := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨c,R,hc,he,hn⟩ := normalize_poly V hp
  have hh := (W.valuation_le_one_iff _).mpr (h.integral_diff hd hz R)
  have heq : W.valuation (algebraMap F L c) * W.valuation (aeval z P) = 1 := by
    have hu := le_antisymm (h R).1 (not_lt.mp (mt (h R).2.mp hn))
    rwa [he,map_mul,aeval_C,map_mul] at hu
  rw [he,map_mul,aeval_C,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hh
  apply (mul_le_mul_iff_right₀ (W.valuation.pos_iff.mpr
    ((map_ne_zero_iff _ (algebraMap F L).injective).mpr hc))).mp
  rw [heq,← map_mul]
  let a := algebraMap F L c
  let b := aeval z P
  have ha : W.valuation (b * D a) ≤ 1 := by
    rw [mul_comm,map_mul]
    exact (mul_le_mul_of_nonneg_right (hd _) zero_le).trans_eq heq
  have hu := (W.valuation.map_sub _ _).trans (max_le hh ha)
  simpa only [a,b,add_sub_cancel_right] using hu

lemma controlled_div {x y : L} (hx : W.valuation (D x) ≤ W.valuation x)
    (hy : W.valuation (D y) ≤ W.valuation y) :
    W.valuation (D (x/y)) ≤ W.valuation (x/y) := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  rw [inv_pow,mul_comm,← div_eq_mul_inv,map_div₀,map_pow,map_div₀]
  by_cases h : y = 0
  · simp [h]
  rw [div_le_div_iff₀ (by exact pow_pos (W.valuation.pos_iff.mpr h) _)
    (W.valuation.pos_iff.mpr h)]
  have he : W.valuation (y * D x - x * D y) ≤ W.valuation x * W.valuation y := by
    apply (W.valuation.map_sub _ _).trans
    rw [map_mul,map_mul,mul_comm (W.valuation y)]
    exact max_le (mul_le_mul_of_nonneg_right hx zero_le)
      (mul_le_mul_of_nonneg_left hy zero_le)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he zero_le

lemma gaussPoint.extension_diff [IsAlgClosed L] (h : gaussPoint V z W)
    (hv : unramifiedIntegers W.valuation)
    (hd : ∀ a : F, W.valuation (D (algebraMap F L a)) ≤ W.valuation (algebraMap F L a))
    (hz : ∀ i, D (z i) ∈ W) {x : L} (hx : IsAlgebraic (IntermediateField.adjoin F (Set.range z)) x) :
    W.valuation (D x) ≤ W.valuation x := by
  refine algebraic_bound hv ?_ hx.isIntegral
  intro b
  obtain ⟨r,hr,s,hs,hh⟩ := IntermediateField.mem_adjoin_iff_div.mp b.property
  rw [IntermediateField.algebraMap_apply,hh]
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨p,rfl⟩ := hr
  obtain ⟨q,rfl⟩ := hs
  exact controlled_div (h.poly_diff hd hz p) (h.poly_diff hd hz q)

omit [CharZero L] in
lemma overRing.value_bound (h : overRing V W) {x y : F} (hxy : V.valuation x ≤ V.valuation y) :
    W.valuation (algebraMap F L x) ≤ W.valuation (algebraMap F L y) := by
  obtain ⟨c,hc⟩ := (V.valuation_le_iff _ _).mp hxy
  rw [← hc,map_mul]
  exact (W.valuation_le_iff _ _).mpr ⟨⟨_,(h _).mpr c.property⟩,rfl⟩

omit [CharZero L] in
lemma overRing.integers (h : overRing V W) (hv : unramifiedIntegers V.valuation) :
    unramifiedIntegers W.valuation := by
  intro n
  have hh : V.valuation ((n:F)+1) = V.valuation 1 := by rw [hv,map_one]
  simpa only [map_add,map_natCast,map_one] using le_antisymm (h.value_bound hh.le)
    (h.value_bound hh.ge)

variable [CharZero F] [Fintype ι]

theorem horizontal_extension (hz : AlgebraicIndependent F z)
    (d : Derivation ℚ F F) :
    ∃ T : Derivation ℚ L L, (∀ a, T (algebraMap F L a) = algebraMap F L (d a)) ∧
      ∀ i, T (z i) = 0 := by
  let j : MvPolynomial ι F →+* L := (aeval z).toRingHom
  obtain ⟨T,hT⟩ := Conormal.extend (p := j) (Slice.lift d) (fun x hx => by
    rw [algebraicIndependent_iff.mp hz x hx,map_zero,map_zero])
  have he (P : MvPolynomial ι F) : T (aeval z P) = aeval z (dx d P) := hT _
  refine ⟨T,fun a => ?_,fun i => ?_⟩
  · simpa only [aeval_C,dx_C] using he (C a)
  simpa only [aeval_X,dx_X,map_zero] using he (X i)

omit [Fintype ι] in
theorem vertical_extension (hz : AlgebraicIndependent F z) (i : ι) :
    ∃ T : Derivation ℚ L L, (∀ a, T (algebraMap F L a) = 0) ∧
      ∀ j, T (z j) = if j = i then 1 else 0 := by
  let j : MvPolynomial ι F →+* L := (aeval z).toRingHom
  obtain ⟨T,hT⟩ := Conormal.extend (p := j) ((pderiv i).restrictScalars ℚ) (fun x hx => by
    rw [algebraicIndependent_iff.mp hz x hx,map_zero,map_zero])
  have he (P : MvPolynomial ι F) : T (aeval z P) = aeval z (pderiv i P) := hT _
  refine ⟨T,fun a => ?_,fun k => ?_⟩
  · simpa only [aeval_C,pderiv_C,map_zero] using he (C a)
  simpa [pderiv_X,Pi.single_apply,eq_comm] using he (X k)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
