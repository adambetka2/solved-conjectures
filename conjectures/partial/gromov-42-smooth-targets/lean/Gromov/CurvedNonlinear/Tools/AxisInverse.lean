module

public import Gromov.CurvedNonlinear.Tools.AxisDegree
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

lemma detect_axis (hn : 0 < n) (hq : slots n < q) :
    ∃ T : Finset (Probe n q), ∀ (K : Type) [Field K] (p : Pol n q →+* K) (ξ : Fin n → K),
      ¬Ambient.Tests (RingHom.ker p) → ξ ≠ 0 → ∀ i : Fin n, ∃ a ∈ T, eval₂Hom p ξ (a.read i) ≠ 0 := by
  obtain ⟨T,d,h⟩ := uniform_axes hn hq
  refine ⟨T,fun K _ p ξ ht hz i => ?_⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  obtain ⟨c,hc,he⟩ := h i j _ (RingHom.ker_isPrime p) ht
  by_contra! hh
  have hl : table i T ⊔ invisible (RingHom.ker p) ≤ RingHom.ker (eval₂Hom p ξ) := by
    refine sup_le (Ideal.span_le.mpr ?_) ?_
    · rintro _ ⟨a,ha,rfl⟩
      exact hh a ha
    intro G hg
    exact silent (invisible_iff.mp hg) ξ
  have hx := hl he
  rw [RingHom.mem_ker,map_mul,eval₂Hom_C,map_pow,eval₂Hom_X'] at hx
  exact mul_ne_zero (show p c ≠ 0 from hc) (pow_ne_zero _ hj) hx

omit [CharZero K] in
lemma power_divisor (f : PowerSeries K) (k : ℕ) (hk : PowerSeries.coeff k f ≠ 0) :
    f ∣ PowerSeries.X ^ k := by
  induction k generalizing f with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hk
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hk)).dvd
  | succ k ih =>
    by_cases h : PowerSeries.constantCoeff f = 0
    · obtain ⟨g,rfl⟩ := PowerSeries.X_dvd_iff.mpr h
      rw [← pow_one PowerSeries.X,PowerSeries.coeff_X_pow_mul] at hk
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih _ hk)
    exact (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).dvd

def direction (q : ℕ) (i : Fin n) (_ : Unit) : Derivation ℚ (Symb n q) (Symb n q) :=
  Slice.lift (horizontal q i)

lemma direction_commutes (q : ℕ) (i : Fin n) : Commutes (direction q i) :=
  fun _ _ _ => rfl

def expandAxis (p : Pol n q →+* K) (ξ : Fin n → K) (i : Fin n) : Symb n q →+* PowerSeries K :=
  Slice.taylor (direction_commutes q i) (eval₂Hom p ξ)

lemma axis_coeff (p : Pol n q →+* K) (ξ : Fin n → K) (i : Fin n) (F : Symb n q) (k : ℕ) :
    PowerSeries.coeff k (expandAxis p ξ i F) =
      eval₂Hom p ξ ((diffAxis q i)^[k] F) / (k.factorial : K) := by
  have he (k : ℕ) (G : Symb n q) : Slice.iter (direction q i) (Finsupp.single () k) G =
      (diffAxis q i)^[k] G := by
    induction k generalizing G with
    | zero => rw [Finsupp.single_zero,Slice.iter_zero (direction_commutes q i)]; rfl
    | succ k ih =>
      rw [Finsupp.single_add,Slice.iter_step (direction_commutes q i),ih,Function.iterate_succ_apply]
      rfl
  rw [expandAxis,PowerSeries.coeff,Slice.coeff_taylor,he]
  simp [Slice.fact]

def axisMatrix (p : Pol n q →+* K) (ξ : Fin n → K) (i : Fin n) (a : Probe n q) :=
  (expandAxis p ξ i).mapMatrix (symbolMatrix U H Sym2.mk a.c a.d)

theorem axis_inverse (hn : 0 < n) (hq : slots n < q) :
    ∃ (T : Finset (Probe n q)) (N : ℕ), ∀ (K : Type) [Field K] [CharZero K]
      (p : Pol n q →+* K) (ξ : Fin n → K), ¬Ambient.Tests (RingHom.ker p) → ξ ≠ 0 →
      ∀ i : Fin n, ∃ a ∈ T, ∃ B : Matrix (SymSlot n) (SymSlot n) (PowerSeries K),
        B * axisMatrix p ξ i a = (PowerSeries.X ^ N : PowerSeries K) • (1 : Matrix _ _ _) := by
  obtain ⟨T,hT⟩ := detect_axis hn hq
  refine ⟨T,T.sup Probe.order,fun K _ _ p ξ ht hz i => ?_⟩
  obtain ⟨a,ha,hv⟩ := hT K p ξ ht hz i
  let A := axisMatrix p ξ i a
  have he : A.det = expandAxis p ξ i (minor U H Sym2.mk a.c a.d) :=
    ((expandAxis p ξ i).map_det (symbolMatrix U H Sym2.mk a.c a.d)).symm
  have hk : PowerSeries.coeff a.order A.det ≠ 0 := by
    rw [he,axis_coeff]
    exact div_ne_zero hv (by exact_mod_cast Nat.factorial_ne_zero _)
  have hd : A.det ∣ PowerSeries.X ^ (T.sup Probe.order) :=
    (power_divisor _ _ hk).trans (pow_dvd_pow _ (Finset.le_sup ha))
  obtain ⟨b,hb⟩ := hd
  refine ⟨a,ha,b • A.adjugate,?_⟩
  change b • A.adjugate * A = _
  rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,mul_comm b,hb]

end Gromov.CurvedNonlinear.Characteristic.Flow
end
