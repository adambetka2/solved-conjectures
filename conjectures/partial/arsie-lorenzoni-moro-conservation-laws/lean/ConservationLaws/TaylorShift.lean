module

public import ConservationLaws.JetAlgebra
public import ConservationLaws.StatementAudit
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ConservationLaws

section TaylorDividedDeriv

variable {K : Type*} [CommRing K]

@[simp]
lemma coeff_taylorDividedDeriv (r : ℕ) (g : CoeffSeries K) (m : ℕ) :
    PowerSeries.coeff m (taylorDividedDeriv r g) =
      (Nat.choose (m + r) r : K) * PowerSeries.coeff (m + r) g := by
  simp [taylorDividedDeriv]

lemma taylorDividedDeriv_zero (g : CoeffSeries K) :
    taylorDividedDeriv 0 g = g := by
  apply PowerSeries.ext
  intro m
  simp

lemma taylorDividedDeriv_one (r : ℕ) :
    taylorDividedDeriv r (1 : CoeffSeries K) = if r = 0 then 1 else 0 := by
  split_ifs with hr
  · subst hr
    exact taylorDividedDeriv_zero 1
  · apply PowerSeries.ext
    intro m
    rw [coeff_taylorDividedDeriv, map_zero]
    have hmr : m + r ≠ 0 := by omega
    have h1 : (1 : CoeffSeries K) = PowerSeries.C 1 := by simp
    rw [h1, PowerSeries.coeff_C]
    simp only [hmr, ↓reduceIte, mul_zero]

lemma taylorDividedDeriv_add (r : ℕ) (f g : CoeffSeries K) :
    taylorDividedDeriv r (f + g) = taylorDividedDeriv r f + taylorDividedDeriv r g := by
  apply PowerSeries.ext
  intro m
  simp only [map_add, coeff_taylorDividedDeriv, mul_add]

lemma taylorDividedDeriv_mul (r : ℕ) (f g : CoeffSeries K) :
    taylorDividedDeriv r (f * g) =
      ∑ ab ∈ Finset.antidiagonal r,
        taylorDividedDeriv ab.1 f * taylorDividedDeriv ab.2 g := by
  apply PowerSeries.ext
  intro m
  rw [coeff_taylorDividedDeriv, PowerSeries.coeff_mul, map_sum, Finset.mul_sum]
  have hRHS :
      (∑ x ∈ Finset.antidiagonal r,
        PowerSeries.coeff m (taylorDividedDeriv x.1 f * taylorDividedDeriv x.2 g)) =
      ∑ pq ∈ Finset.antidiagonal (m + r),
        ∑ ab ∈ Finset.antidiagonal r,
          ((Nat.choose pq.1 ab.1 * Nat.choose pq.2 ab.2 : ℕ) : K) *
            (PowerSeries.coeff pq.1 f * PowerSeries.coeff pq.2 g) := by
    simp_rw [PowerSeries.coeff_mul]
    rw [Finset.sum_comm]
    trans (∑ ij ∈ Finset.antidiagonal m, ∑ ab ∈ Finset.antidiagonal r,
      ((Nat.choose (ij.1 + ab.1) ab.1 * Nat.choose (ij.2 + ab.2) ab.2 : ℕ) : K) *
        (PowerSeries.coeff (ij.1 + ab.1) f * PowerSeries.coeff (ij.2 + ab.2) g))
    · refine Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun ab _ => ?_
      simp only [coeff_taylorDividedDeriv, Nat.cast_mul]
      ring
    · rw [← Finset.sum_product', ← Finset.sum_product']
      have hzero :
          (∑ x ∈ Finset.antidiagonal (m + r) ×ˢ Finset.antidiagonal r,
            ((Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ) : K) *
              (PowerSeries.coeff x.1.1 f * PowerSeries.coeff x.1.2 g)) =
          ∑ x ∈ (Finset.antidiagonal (m + r) ×ˢ Finset.antidiagonal r).filter
              (fun x => x.2.1 ≤ x.1.1 ∧ x.2.2 ≤ x.1.2),
            ((Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ) : K) *
              (PowerSeries.coeff x.1.1 f * PowerSeries.coeff x.1.2 g) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hle
        · rfl
        · push Not at hle
          by_cases h1 : x.2.1 ≤ x.1.1
          · have h2 : x.1.2 < x.2.2 := hle h1
            rw [Nat.choose_eq_zero_of_lt h2, Nat.mul_zero, Nat.cast_zero, zero_mul]
          · have h1' : x.1.1 < x.2.1 := lt_of_not_ge h1
            rw [Nat.choose_eq_zero_of_lt h1', Nat.zero_mul, Nat.cast_zero, zero_mul]
      rw [hzero]
      refine Finset.sum_bij
        (fun u _ => ((u.1.1 + u.2.1, u.1.2 + u.2.2), u.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hu
        simp only [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_filter] at hu ⊢
        refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ _ ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨hp, hq⟩, ha, hb⟩ := h
        exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega))
          (Prod.ext ha hb)
      · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal] at hx
        refine ⟨((p - a, q - b), (a, b)), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_antidiagonal]
          omega
        · exact Prod.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) rfl
      · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ _
        rfl
  rw [hRHS]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum, ← Nat.add_choose_eq, Finset.mem_antidiagonal.mp hpq]

lemma taylorDividedDeriv_derivative (r : ℕ) (f : CoeffSeries K) :
    taylorDividedDeriv r (PowerSeries.derivative f) =
      ((r + 1 : ℕ) : K) • taylorDividedDeriv (r + 1) f := by
  apply PowerSeries.ext
  intro m
  simp only [coeff_taylorDividedDeriv, PowerSeries.coeff_derivative, PowerSeries.coeff_smul,
    smul_eq_mul]
  have hbinom : (m + r + 1) * Nat.choose (m + r) r =
      Nat.choose (m + r + 1) (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq (m + r) r
  have hbinomK :
      (((m : K) + ((r : K) + 1)) * (Nat.choose (m + r) r : K)) =
        (Nat.choose (m + (r + 1)) (r + 1) : K) * ((r + 1 : ℕ) : K) := by
    have hc : (((m + r + 1 : ℕ) : K) * (Nat.choose (m + r) r : K)) =
        (Nat.choose (m + r + 1) (r + 1) : K) * ((r + 1 : ℕ) : K) := by
      have h0 := congrArg (Nat.cast (R := K)) hbinom
      simpa only [Nat.cast_mul] using h0
    have h1 : ((m + r + 1 : ℕ) : K) = (m : K) + ((r : K) + 1) := by
      push_cast
      ring
    rw [h1, show m + r + 1 = m + (r + 1) by omega] at hc
    exact hc
  calc
    (Nat.choose (m + r) r : K) * (PowerSeries.coeff (m + r + 1) f * ((m + r : ℕ) + 1 : K))
      = (((m : K) + ((r : K) + 1)) * (Nat.choose (m + r) r : K)) *
          PowerSeries.coeff (m + (r + 1)) f := by
        rw [Nat.cast_add, show m + r + 1 = m + (r + 1) by omega]
        ring
    _ = ((r + 1 : ℕ) : K) *
          ((Nat.choose (m + (r + 1)) (r + 1) : K) * PowerSeries.coeff (m + (r + 1)) f) := by
        rw [hbinomK]
        ring

end TaylorDividedDeriv

section LocalizationShift

abbrev ShiftField (K : Type*) [Field K] := FractionRing (CoeffSeries K)

instance shiftField_charZero (K : Type*) [Field K] [CharZero K] :
    CharZero (ShiftField K) :=
  ⟨fun {a b} hab => by
    have h1 : (algebraMap (CoeffSeries K) (ShiftField K)) (PowerSeries.C (a : K)) =
        (algebraMap (CoeffSeries K) (ShiftField K)) (PowerSeries.C (b : K)) := by
      simpa only [map_natCast] using hab
    have h2 : (PowerSeries.C (a : K) : CoeffSeries K) = PowerSeries.C (b : K) :=
      IsFractionRing.injective (CoeffSeries K) (ShiftField K) h1
    have h3 : (a : K) = (b : K) := by
      simpa using congrArg (PowerSeries.constantCoeff (R := K)) h2
    exact Nat.cast_injective h3⟩

def shiftParam (K : Type*) [Field K] : ShiftField K :=
  algebraMap (CoeffSeries K) (ShiftField K) PowerSeries.X

def taylorShift (K : Type*) [Field K] : CoeffSeries K →+* CoeffSeries (ShiftField K) where
  toFun f := PowerSeries.mk (fun r =>
    algebraMap (CoeffSeries K) (ShiftField K) (taylorDividedDeriv r f))
  map_one' := by
    apply PowerSeries.ext
    intro r
    simp only [PowerSeries.coeff_mk, taylorDividedDeriv_one]
    have h1 : (1 : CoeffSeries (ShiftField K)) = PowerSeries.C 1 := by simp
    rw [h1, PowerSeries.coeff_C]
    split_ifs <;> simp
  map_mul' f g := by
    apply PowerSeries.ext
    intro r
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, taylorDividedDeriv_mul,
      map_sum, map_mul]
  map_zero' := by
    apply PowerSeries.ext
    intro r
    simp only [PowerSeries.coeff_mk, map_zero]
    have hz : taylorDividedDeriv r (0 : CoeffSeries K) = 0 := by
      apply PowerSeries.ext
      intro m
      simp
    rw [hz, map_zero]
  map_add' f g := by
    apply PowerSeries.ext
    intro r
    simp only [PowerSeries.coeff_mk, map_add, taylorDividedDeriv_add]

@[simp]
lemma coeff_taylorShift {K : Type*} [Field K] (f : CoeffSeries K) (r : ℕ) :
    PowerSeries.coeff r (taylorShift K f) =
      algebraMap (CoeffSeries K) (ShiftField K) (taylorDividedDeriv r f) := by
  simp [taylorShift]

lemma constantCoeff_taylorShift {K : Type*} [Field K] (f : CoeffSeries K) :
    PowerSeries.constantCoeff (taylorShift K f) =
      algebraMap (CoeffSeries K) (ShiftField K) f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_taylorShift, taylorDividedDeriv_zero]

lemma taylorShift_injective (K : Type*) [Field K] :
    Function.Injective (taylorShift K) := by
  intro f g h
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_taylorShift, constantCoeff_taylorShift] at h0
  exact IsFractionRing.injective (CoeffSeries K) (ShiftField K) h0

lemma constantCoeff_taylorShift_ne_zero {K : Type*} [Field K]
    {f : CoeffSeries K} (hf : f ≠ 0) :
    PowerSeries.constantCoeff (taylorShift K f) ≠ 0 := by
  rw [constantCoeff_taylorShift]
  intro h0
  apply hf
  exact IsFractionRing.injective (CoeffSeries K) (ShiftField K) (h0.trans (map_zero _).symm)

lemma taylorShift_C {K : Type*} [Field K] (c : K) :
    taylorShift K (PowerSeries.C c) = PowerSeries.C (algebraMap K (ShiftField K) c) := by
  apply PowerSeries.ext
  intro r
  rw [coeff_taylorShift, PowerSeries.coeff_C]
  split_ifs with hr
  · subst hr
    rw [taylorDividedDeriv_zero]
    rfl
  · have hz : taylorDividedDeriv r (PowerSeries.C c) = 0 := by
      apply PowerSeries.ext
      intro m
      have hmr : m + r ≠ 0 := by omega
      rw [coeff_taylorDividedDeriv, PowerSeries.coeff_C]
      simp only [hmr, ↓reduceIte, mul_zero, map_zero]
    rw [hz, map_zero]

lemma taylorShift_X (K : Type*) [Field K] :
    taylorShift K PowerSeries.X =
      PowerSeries.C (shiftParam K) + PowerSeries.X := by
  apply PowerSeries.ext
  intro r
  rw [coeff_taylorShift, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  by_cases hr0 : r = 0
  · subst hr0
    simp [taylorDividedDeriv_zero, shiftParam]
  · simp only [hr0, ↓reduceIte, zero_add]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte]
      have h1 : taylorDividedDeriv 1 (PowerSeries.X : CoeffSeries K) = 1 := by
        apply PowerSeries.ext
        intro m
        rw [coeff_taylorDividedDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]
        by_cases hm0 : m = 0
        · subst hm0
          simp
        · have hm1 : m + 1 ≠ 1 := by omega
          simp only [hm1, hm0, ↓reduceIte, mul_zero]
      rw [h1, map_one]
    · simp only [hr1, ↓reduceIte]
      have hz : taylorDividedDeriv r (PowerSeries.X : CoeffSeries K) = 0 := by
        apply PowerSeries.ext
        intro m
        have hmr1 : m + r ≠ 1 := by omega
        rw [coeff_taylorDividedDeriv, PowerSeries.coeff_X]
        simp only [hmr1, ↓reduceIte, mul_zero, map_zero]
      rw [hz, map_zero]

lemma derivative_taylorShift {K : Type*} [Field K] (f : CoeffSeries K) :
    PowerSeries.derivative (taylorShift K f) =
      taylorShift K (PowerSeries.derivative f) := by
  apply PowerSeries.ext
  intro r
  rw [PowerSeries.coeff_derivative, coeff_taylorShift, coeff_taylorShift,
    taylorDividedDeriv_derivative]
  have hsmul : ((r + 1 : ℕ) : K) • taylorDividedDeriv (r + 1) f =
      taylorDividedDeriv (r + 1) f * ((r : CoeffSeries K) + 1) := by
    apply PowerSeries.ext
    intro m
    simp only [PowerSeries.coeff_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hc : ((r : CoeffSeries K) + 1) = PowerSeries.C ((r : K) + 1) := by
      simp
    rw [mul_comm (taylorDividedDeriv (r + 1) f), hc, PowerSeries.coeff_C_mul]
  rw [hsmul, map_mul, map_add, map_natCast, map_one]

def taylorShiftJet (K : Type*) [Field K] : JetPoly K →+* JetPoly (ShiftField K) :=
  MvPolynomial.map (taylorShift K)

def taylorShiftSeries (K : Type*) [Field K] :
    FormalJetSeries K →+* FormalJetSeries (ShiftField K) :=
  PowerSeries.map (taylorShiftJet K)

lemma taylorShiftJet_injective (K : Type*) [Field K] :
    Function.Injective (taylorShiftJet K) :=
  MvPolynomial.map_injective (taylorShift K) (taylorShift_injective K)

lemma taylorShiftSeries_injective (K : Type*) [Field K] :
    Function.Injective (taylorShiftSeries K) := by
  intro P Q h
  apply PowerSeries.ext
  intro k
  apply taylorShiftJet_injective K
  have hk := congrArg (PowerSeries.coeff k) h
  simpa [taylorShiftSeries] using hk

@[simp]
lemma coeff_taylorShiftJet {K : Type*} [Field K] (P : JetPoly K) (s : PNat →₀ ℕ) :
    (taylorShiftJet K P).coeff s = taylorShift K (P.coeff s) :=
  MvPolynomial.coeff_map (taylorShift K) P s

@[simp]
lemma coeff_taylorShiftSeries {K : Type*} [Field K] (P : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k (taylorShiftSeries K P) = taylorShiftJet K (PowerSeries.coeff k P) :=
  rfl

lemma taylorShiftJet_uDeriv {K : Type*} [Field K] (P : JetPoly K) :
    uDeriv (ShiftField K) (taylorShiftJet K P) = taylorShiftJet K (uDeriv K P) := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_uDeriv, coeff_taylorShiftJet, coeff_taylorShiftJet, coeff_uDeriv,
    derivative_taylorShift]

lemma taylorShiftJet_pderiv {K : Type*} [Field K] (j : PNat) (P : JetPoly K) :
    MvPolynomial.pderiv j (taylorShiftJet K P) = taylorShiftJet K (MvPolynomial.pderiv j P) := by
  apply MvPolynomial.ext
  intro s
  rw [MvPolynomial.coeff_pderiv, coeff_taylorShiftJet, coeff_taylorShiftJet,
    MvPolynomial.coeff_pderiv, map_mul, map_add (taylorShift K), map_natCast, map_one]

lemma taylorShiftJet_totalDeriv {K : Type*} [Field K] (P : JetPoly K) :
    totalDeriv (taylorShiftJet K P) = taylorShiftJet K (totalDeriv P) := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    simp only [taylorShiftJet, MvPolynomial.map_C, totalDeriv_C, derivative_taylorShift,
      map_mul, MvPolynomial.map_X]
  | add P Q hP hQ =>
    rw [map_add, map_add, map_add, map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hP, map_add]
    change taylorShiftJet K P * totalDeriv (taylorShiftJet K (MvPolynomial.X j)) +
        taylorShiftJet K (MvPolynomial.X j) * taylorShiftJet K (totalDeriv P) = _
    simp only [taylorShiftJet, MvPolynomial.map_X, totalDeriv_X]

lemma taylorShiftJet_iterate_totalDeriv {K : Type*} [Field K] (n : ℕ) (P : JetPoly K) :
    (totalDeriv : JetPoly (ShiftField K) → JetPoly (ShiftField K))^[n] (taylorShiftJet K P) =
      taylorShiftJet K ((totalDeriv : JetPoly K → JetPoly K)^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, taylorShiftJet_totalDeriv]

lemma taylorShiftJet_evolDerivJet {K : Type*} [Field K] (Q P : JetPoly K) :
    evolDerivJet (taylorShiftJet K Q) (taylorShiftJet K P) =
      taylorShiftJet K (evolDerivJet Q P) := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    simp only [taylorShiftJet, MvPolynomial.map_C, evolDerivJet_C, derivative_taylorShift, map_mul]
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h₁, map_add]
    change taylorShiftJet K P₁ *
          evolDerivJet (taylorShiftJet K Q) (taylorShiftJet K (MvPolynomial.X j)) +
        taylorShiftJet K (MvPolynomial.X j) * taylorShiftJet K (evolDerivJet Q P₁) = _
    have hX : taylorShiftJet K (MvPolynomial.X j) = MvPolynomial.X j :=
      MvPolynomial.map_X (taylorShift K) j
    rw [hX, evolDerivJet_X, evolDerivJet_X, taylorShiftJet_iterate_totalDeriv]

lemma taylorShiftJet_almBracket {K : Type*} [Field K] (A B : JetPoly K) :
    almBracket (taylorShiftJet K A) (taylorShiftJet K B) =
      taylorShiftJet K (almBracket A B) := by
  simp only [almBracket, map_sub, taylorShiftJet_totalDeriv, taylorShiftJet_evolDerivJet]

lemma taylorShiftSeries_almBracketSeries {K : Type*} [Field K] (A B : FormalJetSeries K) :
    almBracketSeries (taylorShiftSeries K A) (taylorShiftSeries K B) =
      taylorShiftSeries K (almBracketSeries A B) := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_almBracketSeries, coeff_taylorShiftSeries, map_sum, taylorShiftJet_almBracket]

lemma isHomogeneousWeight_taylorShiftJet {K : Type*} [Field K] {w : ℕ} {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight w (taylorShiftJet K P) := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_taylorShiftJet] at hs
  have hsP : s ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hs
    exact hs rfl
  exact hP s hsP

lemma isHomogeneousDeg_taylorShiftSeries {K : Type*} [Field K] {d : ℤ} {P : FormalJetSeries K}
    (hP : IsHomogeneousDeg d P) :
    IsHomogeneousDeg d (taylorShiftSeries K P) := by
  intro k s hs
  rw [coeff_taylorShiftSeries, MvPolynomial.mem_support_iff, coeff_taylorShiftJet] at hs
  have hsP : s ∈ (PowerSeries.coeff k P).support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hs
    exact hs rfl
  exact hP k s hsP

def constSeries (L : Type*) [CommRing L] (c : L) : FormalJetSeries L :=
  PowerSeries.C (MvPolynomial.C (PowerSeries.C c))

abbrev shiftConstSeries (K : Type*) [Field K] (c : ShiftField K) :
    FormalJetSeries (ShiftField K) :=
  constSeries (ShiftField K) c

def shiftedPair₁ (K : Type*) [Field K] (P₁ : FormalJetSeries K) :
    FormalJetSeries (ShiftField K) :=
  taylorShiftSeries K P₁ -
    shiftConstSeries K (shiftParam K) * baseFieldSeries (ShiftField K) -
    shiftConstSeries K ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2)

def shiftedPair₂ (K : Type*) [Field K] (P₁ P₂ : FormalJetSeries K) :
    FormalJetSeries (ShiftField K) :=
  taylorShiftSeries K P₂ -
    shiftConstSeries K (shiftParam K) * taylorShiftSeries K P₁ +
    shiftConstSeries K ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2) *
      baseFieldSeries (ShiftField K) +
    shiftConstSeries K ((3 : ShiftField K)⁻¹ * shiftParam K ^ 3)

lemma coeff_pos_shiftedPair₁ {K : Type*} [Field K] (P₁ : FormalJetSeries K)
    {k : ℕ} (hk : 0 < k) :
    PowerSeries.coeff k (shiftedPair₁ K P₁) =
      taylorShiftJet K (PowerSeries.coeff k P₁) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hc1 : PowerSeries.coeff k
      (shiftConstSeries K (shiftParam K) * baseFieldSeries (ShiftField K)) = 0 := by
    unfold shiftConstSeries constSeries baseFieldSeries
    rw [← map_mul, PowerSeries.coeff_C]
    simp only [hk0, ↓reduceIte]
  have hc2 : PowerSeries.coeff k
      (shiftConstSeries K ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2)) = 0 := by
    unfold shiftConstSeries constSeries
    rw [PowerSeries.coeff_C]
    simp only [hk0, ↓reduceIte]
  simp only [shiftedPair₁, map_sub, coeff_taylorShiftSeries, hc1, hc2, sub_zero]

lemma coeff_zero_shiftedPair₁ {K : Type*} [Field K] [CharZero K]
    {P₁ : FormalJetSeries K} (hP₁0 : PowerSeries.coeff 0 P₁ = riemannCurrent K 1) :
    PowerSeries.coeff 0 (shiftedPair₁ K P₁) = riemannCurrent (ShiftField K) 1 := by
  simp only [shiftedPair₁, map_sub, coeff_taylorShiftSeries, hP₁0, shiftConstSeries,
    constSeries, baseFieldSeries, ← map_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_C]
  unfold riemannCurrent taylorShiftJet
  have hfact : (Nat.factorial (1 + 1) : K) = 2 := by
    rw [show Nat.factorial (1 + 1) = 2 from rfl]; norm_num
  have hfactL : (Nat.factorial (1 + 1) : ShiftField K) = 2 := by
    rw [show Nat.factorial (1 + 1) = 2 from rfl]; norm_num
  rw [hfact, hfactL, show (1 + 1 : ℕ) = 2 from rfl, MvPolynomial.map_C]
  have hsmul : ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) =
      PowerSeries.C ((2 : K)⁻¹) * PowerSeries.X ^ 2 := by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C_mul]
  have hsmulL : ((2 : ShiftField K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries (ShiftField K))) =
      PowerSeries.C ((2 : ShiftField K)⁻¹) * PowerSeries.X ^ 2 := by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C_mul]
  rw [hsmul, hsmulL, map_mul, map_pow, taylorShift_C, taylorShift_X, map_inv₀, map_ofNat]
  let C₀ : CoeffSeries (ShiftField K) →+* JetPoly (ShiftField K) := MvPolynomial.C
  change C₀ _ - C₀ _ - C₀ _ = C₀ _
  rw [← C₀.map_sub, ← C₀.map_sub]
  congr 1
  simp only [map_mul, map_pow]
  have h2 : (2 : ShiftField K) * (2 : ShiftField K)⁻¹ = 1 :=
    mul_inv_cancel₀ (by norm_num)
  have h2C : 2 * PowerSeries.C ((2 : ShiftField K)⁻¹) = 1 := by
    rw [← map_ofNat PowerSeries.C, ← PowerSeries.C.map_mul, h2, map_one]
  calc
    PowerSeries.C (2 : ShiftField K)⁻¹ *
        (PowerSeries.C (shiftParam K) + PowerSeries.X) ^ 2 -
      PowerSeries.C (shiftParam K) * PowerSeries.X -
      PowerSeries.C (2 : ShiftField K)⁻¹ * PowerSeries.C (shiftParam K) ^ 2
      = PowerSeries.C (2 : ShiftField K)⁻¹ *
          (PowerSeries.C (shiftParam K) + PowerSeries.X) ^ 2 -
        1 * (PowerSeries.C (shiftParam K) * PowerSeries.X) -
        PowerSeries.C (2 : ShiftField K)⁻¹ * PowerSeries.C (shiftParam K) ^ 2 := by ring
    _ = PowerSeries.C (2 : ShiftField K)⁻¹ *
          (PowerSeries.C (shiftParam K) + PowerSeries.X) ^ 2 -
        (2 * PowerSeries.C (2 : ShiftField K)⁻¹) *
          (PowerSeries.C (shiftParam K) * PowerSeries.X) -
        PowerSeries.C (2 : ShiftField K)⁻¹ * PowerSeries.C (shiftParam K) ^ 2 := by rw [h2C]
    _ = PowerSeries.C (2 : ShiftField K)⁻¹ * PowerSeries.X ^ 2 := by ring

lemma coeff_zero_shiftedPair₂ {K : Type*} [Field K] [CharZero K]
    {P₁ P₂ : FormalJetSeries K}
    (hP₁0 : PowerSeries.coeff 0 P₁ = riemannCurrent K 1)
    (hP₂0 : PowerSeries.coeff 0 P₂ = riemannCurrent K 2) :
    PowerSeries.coeff 0 (shiftedPair₂ K P₁ P₂) = riemannCurrent (ShiftField K) 2 := by
  have hc1 : PowerSeries.coeff 0
      (shiftConstSeries K (shiftParam K) * taylorShiftSeries K P₁) =
      MvPolynomial.C (PowerSeries.C (shiftParam K)) *
        taylorShiftJet K (riemannCurrent K 1) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, shiftConstSeries, constSeries,
      PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_taylorShiftSeries, hP₁0]
  have hc2 : PowerSeries.coeff 0
      (shiftConstSeries K ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2) *
        baseFieldSeries (ShiftField K)) =
      MvPolynomial.C (PowerSeries.C ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2) *
        PowerSeries.X) := by
    unfold shiftConstSeries constSeries baseFieldSeries
    rw [← map_mul, ← MvPolynomial.C.map_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C]
  have hc3 : PowerSeries.coeff 0
      (shiftConstSeries K ((3 : ShiftField K)⁻¹ * shiftParam K ^ 3)) =
      MvPolynomial.C (PowerSeries.C ((3 : ShiftField K)⁻¹ * shiftParam K ^ 3)) := by
    unfold shiftConstSeries constSeries
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
  change PowerSeries.coeff 0 (taylorShiftSeries K P₂) -
      PowerSeries.coeff 0 (shiftConstSeries K (shiftParam K) * taylorShiftSeries K P₁) +
      PowerSeries.coeff 0
        (shiftConstSeries K ((2 : ShiftField K)⁻¹ * shiftParam K ^ 2) *
          baseFieldSeries (ShiftField K)) +
      PowerSeries.coeff 0
        (shiftConstSeries K ((3 : ShiftField K)⁻¹ * shiftParam K ^ 3)) = _
  rw [coeff_taylorShiftSeries, hP₂0, hc1, hc2, hc3]
  unfold riemannCurrent taylorShiftJet
  have hf1 : (Nat.factorial (1 + 1) : K) = 2 := by
    rw [show Nat.factorial (1 + 1) = 2 from rfl]; norm_num
  have hf2 : (Nat.factorial (2 + 1) : K) = 6 := by
    rw [show Nat.factorial (2 + 1) = 6 from rfl]; norm_num
  have hf2L : (Nat.factorial (2 + 1) : ShiftField K) = 6 := by
    rw [show Nat.factorial (2 + 1) = 6 from rfl]; norm_num
  rw [hf1, hf2, hf2L, show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
    MvPolynomial.map_C, MvPolynomial.map_C]
  have hs2 : ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) =
      PowerSeries.C ((2 : K)⁻¹) * PowerSeries.X ^ 2 := by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C_mul]
  have hs3 : ((6 : K)⁻¹ • (PowerSeries.X ^ 3 : CoeffSeries K)) =
      PowerSeries.C ((6 : K)⁻¹) * PowerSeries.X ^ 3 := by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C_mul]
  have hs3L : ((6 : ShiftField K)⁻¹ • (PowerSeries.X ^ 3 : CoeffSeries (ShiftField K))) =
      PowerSeries.C ((6 : ShiftField K)⁻¹) * PowerSeries.X ^ 3 := by
    apply PowerSeries.ext; intro n; simp [PowerSeries.coeff_C_mul]
  rw [hs2, hs3, hs3L]
  simp only [(taylorShift K).map_mul, (taylorShift K).map_pow, taylorShift_C, taylorShift_X,
    map_inv₀, map_ofNat]
  let C₀ : CoeffSeries (ShiftField K) →+* JetPoly (ShiftField K) := MvPolynomial.C
  change C₀ _ - C₀ _ * C₀ _ + C₀ _ + C₀ _ = C₀ _
  rw [← C₀.map_mul, ← C₀.map_sub, ← C₀.map_add, ← C₀.map_add]
  congr 1
  simp only [PowerSeries.C.map_mul, PowerSeries.C.map_pow]
  have h2_eq : (2 : ShiftField K)⁻¹ = 3 * (6 : ShiftField K)⁻¹ := by
    have h6_ne : (6 : ShiftField K) ≠ 0 := by norm_num
    have h2_ne : (2 : ShiftField K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2_ne
    rw [mul_inv_cancel₀ h2_ne, ← mul_assoc, show (2 : ShiftField K) * 3 = 6 by norm_num,
      mul_inv_cancel₀ h6_ne]
  have h3_eq : (3 : ShiftField K)⁻¹ = 2 * (6 : ShiftField K)⁻¹ := by
    have h6_ne : (6 : ShiftField K) ≠ 0 := by norm_num
    have h3_ne : (3 : ShiftField K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h3_ne
    rw [mul_inv_cancel₀ h3_ne, ← mul_assoc, show (3 : ShiftField K) * 2 = 6 by norm_num,
      mul_inv_cancel₀ h6_ne]
  rw [h2_eq, h3_eq]
  simp only [PowerSeries.C.map_mul, map_ofNat]
  ring

lemma almBracketSeries_const_mul_left {L : Type*} [CommRing L]
    (c : L) (A B : FormalJetSeries L) :
    almBracketSeries (constSeries L c * A) B =
      constSeries L c * almBracketSeries A B := by
  apply PowerSeries.ext
  intro k
  have hcmul : ∀ R : FormalJetSeries L, ∀ n : ℕ,
      PowerSeries.coeff n (constSeries L c * R) =
        MvPolynomial.C (PowerSeries.C c) * PowerSeries.coeff n R := by
    intro R n
    unfold constSeries
    rw [PowerSeries.coeff_C_mul]
  rw [hcmul, coeff_almBracketSeries, coeff_almBracketSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [hcmul]
  unfold almBracket
  have htd : totalDeriv (MvPolynomial.C (PowerSeries.C c) * PowerSeries.coeff ab.1 A) =
      MvPolynomial.C (PowerSeries.C c) * totalDeriv (PowerSeries.coeff ab.1 A) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_C, PowerSeries.derivative_C,
      map_zero, zero_mul, mul_zero, add_zero]
  rw [htd]
  have hev1 :
      evolDerivJet (MvPolynomial.C (PowerSeries.C c) * totalDeriv (PowerSeries.coeff ab.1 A))
        (PowerSeries.coeff ab.2 B) =
      MvPolynomial.C (PowerSeries.C c) *
        evolDerivJet (totalDeriv (PowerSeries.coeff ab.1 A)) (PowerSeries.coeff ab.2 B) := by
    let Q := totalDeriv (PowerSeries.coeff ab.1 A)
    let c₀ : JetPoly L := MvPolynomial.C (PowerSeries.C c)
    suffices hD : evolDerivJet (c₀ * Q) = c₀ • evolDerivJet Q by
      exact congr($hD (PowerSeries.coeff ab.2 B))
    apply derivation_jet_ext
    · intro f
      simp only [smul_apply, smul_eq_mul, evolDerivJet_C]
      ring
    · intro j
      simp only [smul_apply, smul_eq_mul, evolDerivJet_X]
      clear * -
      induction (j : ℕ) with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul]
        have hc0 : totalDeriv c₀ = 0 := by
          simp [c₀]
        rw [hc0, mul_zero, add_zero]
  have hev2 :
      evolDerivJet (totalDeriv (PowerSeries.coeff ab.2 B))
        (MvPolynomial.C (PowerSeries.C c) * PowerSeries.coeff ab.1 A) =
      MvPolynomial.C (PowerSeries.C c) *
        evolDerivJet (totalDeriv (PowerSeries.coeff ab.2 B)) (PowerSeries.coeff ab.1 A) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, evolDerivJet_C,
      PowerSeries.derivative_C, map_zero, mul_zero, mul_zero, add_zero]
  rw [hev1, hev2, mul_sub]

lemma almBracketSeries_const_left {L : Type*} [CommRing L]
    (c : L) (B : FormalJetSeries L) :
    almBracketSeries (constSeries L c) B = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_almBracketSeries, map_zero]
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_cases ha0 : ab.1 = 0
  · rw [ha0, constSeries, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C, almBracket_C_const]
  · unfold constSeries
    rw [PowerSeries.coeff_C]
    simp only [ha0, ↓reduceIte]
    have h0 : (0 : JetPoly L) = MvPolynomial.C (PowerSeries.C 0) := by simp
    conv_lhs => rw [h0]
    exact almBracket_C_const _ _

lemma almBracketSeries_baseField_left {L : Type*} [CommRing L]
    (B : FormalJetSeries L) :
    almBracketSeries (baseFieldSeries L) B = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_almBracketSeries, map_zero]
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_cases ha0 : ab.1 = 0
  · rw [ha0, baseFieldSeries, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C, almBracket_C_X]
  · unfold baseFieldSeries
    rw [PowerSeries.coeff_C]
    simp only [ha0, ↓reduceIte]
    have h0 : (0 : JetPoly L) = MvPolynomial.C (PowerSeries.C 0) := by simp
    conv_lhs => rw [h0]
    exact almBracket_C_const _ _

lemma almBracketSeries_add_left {L : Type*} [CommRing L]
    (A₁ A₂ B : FormalJetSeries L) :
    almBracketSeries (A₁ + A₂) B = almBracketSeries A₁ B + almBracketSeries A₂ B := by
  apply PowerSeries.ext
  intro k
  simp only [map_add, coeff_almBracketSeries, almBracket_add_left, Finset.sum_add_distrib]

lemma almBracketSeries_sub_left {L : Type*} [CommRing L]
    (A₁ A₂ B : FormalJetSeries L) :
    almBracketSeries (A₁ - A₂) B = almBracketSeries A₁ B - almBracketSeries A₂ B := by
  apply PowerSeries.ext
  intro k
  simp only [map_sub, coeff_almBracketSeries, almBracket_sub_left, Finset.sum_sub_distrib]

lemma almBracketSeries_add_right {L : Type*} [CommRing L]
    (A B₁ B₂ : FormalJetSeries L) :
    almBracketSeries A (B₁ + B₂) = almBracketSeries A B₁ + almBracketSeries A B₂ := by
  apply PowerSeries.ext
  intro k
  simp only [map_add, coeff_almBracketSeries, almBracket_add_right, Finset.sum_add_distrib]

lemma almBracketSeries_sub_right {L : Type*} [CommRing L]
    (A B₁ B₂ : FormalJetSeries L) :
    almBracketSeries A (B₁ - B₂) = almBracketSeries A B₁ - almBracketSeries A B₂ := by
  apply PowerSeries.ext
  intro k
  simp only [map_sub, coeff_almBracketSeries, almBracket_sub_right, Finset.sum_sub_distrib]

lemma almBracketSeries_self {L : Type*} [CommRing L] (A : FormalJetSeries L) :
    almBracketSeries A A = 0 := by
  unfold almBracketSeries
  exact sub_self _

lemma almBracketSeries_skew {L : Type*} [CommRing L] (A B : FormalJetSeries L) :
    almBracketSeries A B = -almBracketSeries B A := by
  unfold almBracketSeries
  simp

lemma isHomogeneousDeg_zero_add {L : Type*} [CommRing L] {A B : FormalJetSeries L}
    (hA : IsHomogeneousDeg 0 A) (hB : IsHomogeneousDeg 0 B) :
    IsHomogeneousDeg 0 (A + B) := by
  rw [isHomogeneousDeg_zero_iff] at hA hB ⊢
  intro k
  rw [map_add]
  exact isHomogeneousWeight_add (hA k) (hB k)

lemma isHomogeneousDeg_zero_sub {L : Type*} [CommRing L] {A B : FormalJetSeries L}
    (hA : IsHomogeneousDeg 0 A) (hB : IsHomogeneousDeg 0 B) :
    IsHomogeneousDeg 0 (A - B) := by
  rw [isHomogeneousDeg_zero_iff] at hA hB ⊢
  intro k
  rw [map_sub]
  exact isHomogeneousWeight_sub (hA k) (hB k)

lemma isHomogeneousDeg_zero_const {L : Type*} [CommRing L] (c : L) :
    IsHomogeneousDeg 0 (constSeries L c) := by
  rw [isHomogeneousDeg_zero_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [constSeries, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C]
    exact isHomogeneousWeight_C _
  · unfold constSeries
    rw [PowerSeries.coeff_C]
    simp only [hk, ↓reduceIte]
    exact isHomogeneousWeight_zero k

lemma isHomogeneousDeg_zero_baseField (L : Type*) [CommRing L] :
    IsHomogeneousDeg 0 (baseFieldSeries L) := by
  rw [isHomogeneousDeg_zero_iff]
  intro k
  by_cases hk : k = 0
  · subst hk
    simp only [baseFieldSeries, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C]
    exact isHomogeneousWeight_C _
  · unfold baseFieldSeries
    rw [PowerSeries.coeff_C]
    simp only [hk, ↓reduceIte]
    exact isHomogeneousWeight_zero k

lemma isHomogeneousDeg_zero_const_mul {L : Type*} [CommRing L]
    (c : L) {A : FormalJetSeries L} (hA : IsHomogeneousDeg 0 A) :
    IsHomogeneousDeg 0 (constSeries L c * A) := by
  rw [isHomogeneousDeg_zero_iff] at hA ⊢
  intro k
  unfold constSeries
  rw [PowerSeries.coeff_C_mul]
  have hm := isHomogeneousWeight_mul (isHomogeneousWeight_C (PowerSeries.C c)) (hA k)
  simpa using hm

theorem isCommutingCubicPair_shiftedPair {K : Type*} [Field K] [CharZero K]
    {P₁ P₂ : FormalJetSeries K} (hpair : IsCommutingCubicPair P₁ P₂) :
    IsCommutingCubicPair (shiftedPair₁ K P₁) (shiftedPair₂ K P₁ P₂) := by
  obtain ⟨hdeg1, hdeg2, h01, h02, hcomm⟩ := hpair
  refine ⟨?_, ?_, coeff_zero_shiftedPair₁ h01, coeff_zero_shiftedPair₂ h01 h02, ?_⟩
  · unfold shiftedPair₁ shiftConstSeries
    refine isHomogeneousDeg_zero_sub
      (isHomogeneousDeg_zero_sub (isHomogeneousDeg_taylorShiftSeries hdeg1)
        (isHomogeneousDeg_zero_const_mul _ (isHomogeneousDeg_zero_baseField _)))
      (isHomogeneousDeg_zero_const _)
  · unfold shiftedPair₂ shiftConstSeries
    refine isHomogeneousDeg_zero_add
      (isHomogeneousDeg_zero_add
        (isHomogeneousDeg_zero_sub (isHomogeneousDeg_taylorShiftSeries hdeg2)
          (isHomogeneousDeg_zero_const_mul _ (isHomogeneousDeg_taylorShiftSeries hdeg1)))
        (isHomogeneousDeg_zero_const_mul _ (isHomogeneousDeg_zero_baseField _)))
      (isHomogeneousDeg_zero_const _)
  · rw [flowsCommute_totalDerivSeries_iff_almBracketSeries_eq_zero] at hcomm ⊢
    unfold shiftedPair₁ shiftedPair₂ shiftConstSeries
    simp only [almBracketSeries_sub_left, almBracketSeries_add_right, almBracketSeries_sub_right,
      almBracketSeries_const_mul_left, almBracketSeries_baseField_left,
      almBracketSeries_const_left, mul_zero, sub_zero]
    have hconst_right : ∀ (c : ShiftField K) (A : FormalJetSeries (ShiftField K)),
        almBracketSeries A (constSeries (ShiftField K) c) = 0 := by
      intro c A
      rw [almBracketSeries_skew, almBracketSeries_const_left, neg_zero]
    have hbase_right : ∀ (c : ShiftField K) (A : FormalJetSeries (ShiftField K)),
        almBracketSeries A
          (constSeries (ShiftField K) c * baseFieldSeries (ShiftField K)) = 0 := by
      intro c A
      rw [almBracketSeries_skew, almBracketSeries_const_mul_left,
        almBracketSeries_baseField_left, mul_zero, neg_zero]
    have hmul_right : ∀ (c : ShiftField K) (A B : FormalJetSeries (ShiftField K)),
        almBracketSeries A (constSeries (ShiftField K) c * B) =
          constSeries (ShiftField K) c * almBracketSeries A B := by
      intro c A B
      rw [almBracketSeries_skew, almBracketSeries_const_mul_left, almBracketSeries_skew]
      ring
    rw [hbase_right, hconst_right, add_zero, add_zero, hmul_right, almBracketSeries_self,
      mul_zero, sub_zero, taylorShiftSeries_almBracketSeries, hcomm, map_zero]

lemma isInNormalForm_shiftedPair₁ {K : Type*} [Field K] [CharZero K]
    {P₁ : FormalJetSeries K} (hnorm : IsInNormalForm P₁) :
    IsInNormalForm (shiftedPair₁ K P₁) := by
  obtain ⟨hdeg, h0, hp⟩ := hnorm
  refine ⟨?_, coeff_zero_shiftedPair₁ h0, fun k hk => ?_⟩
  · unfold shiftedPair₁ shiftConstSeries
    refine isHomogeneousDeg_zero_sub
      (isHomogeneousDeg_zero_sub (isHomogeneousDeg_taylorShiftSeries hdeg)
        (isHomogeneousDeg_zero_const_mul _ (isHomogeneousDeg_zero_baseField _)))
      (isHomogeneousDeg_zero_const _)
  · rw [coeff_pos_shiftedPair₁ P₁ (by omega), taylorShiftJet_pderiv, hp k hk, map_zero]

lemma viscousCoeff_shiftedPair₁ {K : Type*} [Field K] (P₁ : FormalJetSeries K) :
    viscousCoeff (shiftedPair₁ K P₁) = taylorShift K (viscousCoeff P₁) := by
  unfold viscousCoeff
  rw [coeff_pos_shiftedPair₁ P₁ Nat.zero_lt_one, coeff_taylorShiftJet]

lemma quasilinearCoeff_shiftedPair₁ {K : Type*} [Field K]
    (P₁ : FormalJetSeries K) (k : PNat) :
    quasilinearCoeff (shiftedPair₁ K P₁) k = taylorShift K (quasilinearCoeff P₁ k) := by
  unfold quasilinearCoeff
  rw [coeff_pos_shiftedPair₁ P₁ k.pos, coeff_taylorShiftJet]

lemma evenQuasilinearCoeff_shiftedPair₁ {K : Type*} [Field K]
    (P₁ : FormalJetSeries K) (g : PNat) :
    evenQuasilinearCoeff (shiftedPair₁ K P₁) g =
      taylorShift K (evenQuasilinearCoeff P₁ g) :=
  quasilinearCoeff_shiftedPair₁ P₁ _

lemma shiftedPair_injective {K : Type*} [Field K]
    {P₁ P₂ Q₁ Q₂ : FormalJetSeries K}
    (h1 : shiftedPair₁ K P₁ = shiftedPair₁ K Q₁)
    (h2 : shiftedPair₂ K P₁ P₂ = shiftedPair₂ K Q₁ Q₂) :
    P₁ = Q₁ ∧ P₂ = Q₂ := by
  have hT1 : taylorShiftSeries K P₁ = taylorShiftSeries K Q₁ := by
    unfold shiftedPair₁ at h1
    exact sub_left_inj.mp (sub_left_inj.mp h1)
  have hP1 : P₁ = Q₁ := taylorShiftSeries_injective K hT1
  subst hP1
  have hT2 : taylorShiftSeries K P₂ = taylorShiftSeries K Q₂ := by
    unfold shiftedPair₂ at h2
    exact sub_left_inj.mp (add_right_cancel (add_right_cancel h2))
  exact ⟨rfl, taylorShiftSeries_injective K hT2⟩

end LocalizationShift

section FieldRescaling

variable {L : Type*} [Field L]

def rescaleCoeff (c : L) : CoeffSeries L →+* CoeffSeries L where
  toFun f := PowerSeries.mk (fun n => c ^ n * PowerSeries.coeff n f)
  map_one' := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; simp
    · simp
  map_mul' f g := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [← Finset.mem_antidiagonal.mp hab, pow_add]
    ring
  map_zero' := by
    apply PowerSeries.ext; intro n; simp
  map_add' f g := by
    apply PowerSeries.ext; intro n; simp [mul_add]

@[simp]
lemma coeff_rescaleCoeff (c : L) (f : CoeffSeries L) (n : ℕ) :
    PowerSeries.coeff n (rescaleCoeff c f) = c ^ n * PowerSeries.coeff n f := by
  simp [rescaleCoeff]

lemma constantCoeff_rescaleCoeff (c : L) (f : CoeffSeries L) :
    PowerSeries.constantCoeff (rescaleCoeff c f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rescaleCoeff, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

lemma rescaleCoeff_comp (c₁ c₂ : L) (f : CoeffSeries L) :
    rescaleCoeff c₁ (rescaleCoeff c₂ f) = rescaleCoeff (c₁ * c₂) f := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_rescaleCoeff, mul_pow]
  ring

lemma rescaleCoeff_one (f : CoeffSeries L) :
    rescaleCoeff 1 f = f := by
  apply PowerSeries.ext
  intro n
  simp

lemma derivative_rescaleCoeff (c : L) (f : CoeffSeries L) :
    PowerSeries.derivative (rescaleCoeff c f) =
      PowerSeries.C c * rescaleCoeff c (PowerSeries.derivative f) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, coeff_rescaleCoeff, PowerSeries.coeff_C_mul, pow_succ]
  ring

def rescaleJet (c : L) : JetPoly L →+* JetPoly L :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (rescaleCoeff c))
    (fun j : PNat => MvPolynomial.C (PowerSeries.C c) * MvPolynomial.X j)

lemma rescaleJet_C (c : L) (f : CoeffSeries L) :
    rescaleJet c (MvPolynomial.C f) = MvPolynomial.C (rescaleCoeff c f) := by
  simp [rescaleJet]

lemma rescaleJet_X (c : L) (j : PNat) :
    rescaleJet c (MvPolynomial.X j) =
      MvPolynomial.C (PowerSeries.C c) * MvPolynomial.X j := by
  simp [rescaleJet]

lemma rescaleJet_monomial (c : L) (s : PNat →₀ ℕ) (f : CoeffSeries L) :
    rescaleJet c (MvPolynomial.monomial s f) =
      MvPolynomial.monomial s (PowerSeries.C (c ^ derivLength s) * rescaleCoeff c f) := by
  unfold rescaleJet
  rw [MvPolynomial.eval₂Hom_monomial]
  dsimp only [RingHom.coe_comp, Function.comp_apply]
  have hprod :
      (s.prod fun j e => (MvPolynomial.C (PowerSeries.C c) * MvPolynomial.X j : JetPoly L) ^ e) =
        MvPolynomial.C (PowerSeries.C (c ^ derivLength s)) * MvPolynomial.monomial s 1 := by
    unfold derivLength
    induction s using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, Finsupp.sum_zero_index, pow_zero, map_one,
        MvPolynomial.monomial_zero', one_mul]
    | single_add j e t hj he ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.prod_single_index
          (h := fun x m => (MvPolynomial.C (PowerSeries.C c) * MvPolynomial.X x : JetPoly L) ^ m)
          (pow_zero _),
        Finsupp.sum_single_index (h := fun _ m => m) rfl, ih,
        mul_pow, pow_add, ← MvPolynomial.C.map_pow, ← PowerSeries.C.map_pow,
        PowerSeries.C.map_mul, MvPolynomial.C.map_mul, MvPolynomial.X_pow_eq_monomial]
      have hmon : (MvPolynomial.monomial (Finsupp.single j e) 1 : JetPoly L) *
          MvPolynomial.monomial t 1 = MvPolynomial.monomial (Finsupp.single j e + t) 1 := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
      rw [← hmon]
      ring
  rw [hprod, ← mul_assoc, ← MvPolynomial.C.map_mul, MvPolynomial.C_mul_monomial, mul_one,
    mul_comm (rescaleCoeff c f)]

@[simp]
lemma coeff_rescaleJet (c : L) (P : JetPoly L) (s : PNat →₀ ℕ) :
    (rescaleJet c P).coeff s =
      PowerSeries.C (c ^ derivLength s) * rescaleCoeff c (P.coeff s) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ t ∈ P.support,
      (rescaleJet c (MvPolynomial.monomial t (P.coeff t))).coeff s =
        if s = t then PowerSeries.C (c ^ derivLength s) * rescaleCoeff c (P.coeff s) else 0 := by
    intro t _
    rw [rescaleJet_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hst
    · subst hst; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hsP
  · rfl
  · have h0 : P.coeff s = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hsP
    rw [h0, map_zero, mul_zero]

lemma rescaleJet_comp (c₁ c₂ : L) (P : JetPoly L) :
    rescaleJet c₁ (rescaleJet c₂ P) = rescaleJet (c₁ * c₂) P := by
  apply MvPolynomial.ext
  intro s
  rw [coeff_rescaleJet, coeff_rescaleJet, coeff_rescaleJet, map_mul,
    show rescaleCoeff c₁ (PowerSeries.C (c₂ ^ derivLength s)) =
      PowerSeries.C (c₂ ^ derivLength s) by
      apply PowerSeries.ext
      intro n
      rw [coeff_rescaleCoeff, PowerSeries.coeff_C]
      split_ifs with hn
      · subst hn; simp
      · simp,
    rescaleCoeff_comp, mul_pow, map_mul]
  ring

lemma rescaleJet_one (P : JetPoly L) :
    rescaleJet 1 P = P := by
  apply MvPolynomial.ext
  intro s
  simp [coeff_rescaleJet, rescaleCoeff_one]

lemma rescaleJet_totalDeriv (c : L) (P : JetPoly L) :
    totalDeriv (rescaleJet c P) = rescaleJet c (totalDeriv P) := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    simp only [rescaleJet_C, totalDeriv_C, derivative_rescaleCoeff, map_mul, rescaleJet_X]
    ring
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, h₁, map_add, map_mul, map_mul, rescaleJet_X, totalDeriv_X,
      rescaleJet_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_C,
      PowerSeries.derivative_C, map_zero, zero_mul, mul_zero, add_zero, totalDeriv_X]

lemma rescaleJet_iterate_totalDeriv (c : L) (n : ℕ) (P : JetPoly L) :
    (totalDeriv : JetPoly L → JetPoly L)^[n] (rescaleJet c P) =
      rescaleJet c ((totalDeriv : JetPoly L → JetPoly L)^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rescaleJet_totalDeriv]

lemma rescaleJet_evolDerivJet (c : L) (Q P : JetPoly L) :
    evolDerivJet (rescaleJet c Q) (rescaleJet c P) =
      MvPolynomial.C (PowerSeries.C c) * rescaleJet c (evolDerivJet Q P) := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    simp only [rescaleJet_C, evolDerivJet_C, derivative_rescaleCoeff, map_mul]
    ring
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, mul_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, h₁, map_add, map_mul, map_mul, rescaleJet_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, evolDerivJet_C, PowerSeries.derivative_C,
      map_zero, mul_zero, mul_zero, add_zero, evolDerivJet_X, evolDerivJet_X,
      rescaleJet_iterate_totalDeriv]
    ring

lemma rescaleJet_almBracket (c : L) (A B : JetPoly L) :
    almBracket (rescaleJet c A) (rescaleJet c B) =
      MvPolynomial.C (PowerSeries.C c) * rescaleJet c (almBracket A B) := by
  simp only [almBracket, rescaleJet_totalDeriv, rescaleJet_evolDerivJet, map_sub, mul_sub]

def rescaleCurrent (c : L) (d : ℕ) (P : FormalJetSeries L) : FormalJetSeries L :=
  constSeries L ((c ^ (d + 1))⁻¹) * PowerSeries.map (rescaleJet c) P

lemma coeff_rescaleCurrent (c : L) (d : ℕ) (P : FormalJetSeries L) (k : ℕ) :
    PowerSeries.coeff k (rescaleCurrent c d P) =
      MvPolynomial.C (PowerSeries.C ((c ^ (d + 1))⁻¹)) *
        rescaleJet c (PowerSeries.coeff k P) := by
  unfold rescaleCurrent constSeries
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

lemma rescaleCurrent_inv {c : L} (hc : c ≠ 0) (d : ℕ) (P : FormalJetSeries L) :
    rescaleCurrent c⁻¹ d (rescaleCurrent c d P) = P := by
  apply PowerSeries.ext
  intro k
  rw [coeff_rescaleCurrent, coeff_rescaleCurrent, map_mul, rescaleJet_C,
    show rescaleCoeff c⁻¹ (PowerSeries.C ((c ^ (d + 1))⁻¹)) =
      PowerSeries.C ((c ^ (d + 1))⁻¹) by
      apply PowerSeries.ext
      intro n
      rw [coeff_rescaleCoeff, PowerSeries.coeff_C]
      split_ifs with hn
      · subst hn; simp
      · simp,
    rescaleJet_comp, inv_mul_cancel₀ hc, rescaleJet_one, ← mul_assoc,
    ← MvPolynomial.C.map_mul, ← PowerSeries.C.map_mul, inv_pow, inv_inv,
    mul_inv_cancel₀ (pow_ne_zero (d + 1) hc), map_one, map_one, one_mul]

lemma rescaleCurrent_injective {c : L} (hc : c ≠ 0) (d : ℕ) :
    Function.Injective (rescaleCurrent c d) := by
  intro P Q h
  have h1 := congrArg (rescaleCurrent c⁻¹ d) h
  rwa [rescaleCurrent_inv hc, rescaleCurrent_inv hc] at h1

lemma isCommutingCubicPair_rescaleCurrent [CharZero L] {c : L} (hc : c ≠ 0)
    {P₁ P₂ : FormalJetSeries L} (hpair : IsCommutingCubicPair P₁ P₂) :
    IsCommutingCubicPair (rescaleCurrent c 1 P₁) (rescaleCurrent c 2 P₂) := by
  obtain ⟨hdeg1, hdeg2, h01, h02, hcomm⟩ := hpair
  have hdeg_map : ∀ {P : FormalJetSeries L}, IsHomogeneousDeg 0 P →
      IsHomogeneousDeg 0 (PowerSeries.map (rescaleJet c) P) := by
    intro P hP
    rw [isHomogeneousDeg_zero_iff] at hP ⊢
    intro k s hs
    rw [PowerSeries.coeff_map, MvPolynomial.mem_support_iff, coeff_rescaleJet] at hs
    have hsP : s ∈ (PowerSeries.coeff k P).support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, map_zero, mul_zero] at hs
      exact hs rfl
    exact hP k s hsP
  have hcoeff0 : ∀ (d : ℕ) {P : FormalJetSeries L},
      PowerSeries.coeff 0 P = riemannCurrent L d →
      PowerSeries.coeff 0 (rescaleCurrent c d P) = riemannCurrent L d := by
    intro d P h0
    rw [coeff_rescaleCurrent, h0]
    unfold riemannCurrent
    rw [rescaleJet_C, ← MvPolynomial.C.map_mul]
    congr 1
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_C_mul, coeff_rescaleCoeff, PowerSeries.coeff_smul,
      smul_eq_mul, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (d + 1) hc), one_mul]
    · simp
  refine ⟨isHomogeneousDeg_zero_const_mul _ (hdeg_map hdeg1),
    isHomogeneousDeg_zero_const_mul _ (hdeg_map hdeg2),
    hcoeff0 1 h01, hcoeff0 2 h02, ?_⟩
  rw [flowsCommute_totalDerivSeries_iff_almBracketSeries_eq_zero] at hcomm ⊢
  unfold rescaleCurrent
  rw [almBracketSeries_const_mul_left, almBracketSeries_skew,
    almBracketSeries_const_mul_left, almBracketSeries_skew]
  have hmap_br :
      almBracketSeries (PowerSeries.map (rescaleJet c) P₁)
        (PowerSeries.map (rescaleJet c) P₂) =
      constSeries L c *
        PowerSeries.map (rescaleJet c) (almBracketSeries P₁ P₂) := by
    apply PowerSeries.ext
    intro k
    unfold constSeries
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      coeff_almBracketSeries, coeff_almBracketSeries, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, rescaleJet_almBracket]
  rw [hmap_br, hcomm, map_zero, mul_zero, neg_zero, mul_zero, neg_zero, mul_zero]

lemma isInNormalForm_rescaleCurrent [CharZero L] {c : L} (hc : c ≠ 0)
    {P₁ : FormalJetSeries L} (hnorm : IsInNormalForm P₁) :
    IsInNormalForm (rescaleCurrent c 1 P₁) := by
  obtain ⟨hdeg, h0, hp⟩ := hnorm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · unfold rescaleCurrent
    refine isHomogeneousDeg_zero_const_mul _ ?_
    rw [isHomogeneousDeg_zero_iff] at hdeg ⊢
    intro m s hs
    rw [PowerSeries.coeff_map, MvPolynomial.mem_support_iff, coeff_rescaleJet] at hs
    have hsP : s ∈ (PowerSeries.coeff m P₁).support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz; rw [hz, map_zero, mul_zero] at hs; exact hs rfl
    exact hdeg m s hsP
  · rw [coeff_rescaleCurrent, h0]
    unfold riemannCurrent
    rw [rescaleJet_C, ← MvPolynomial.C.map_mul]
    congr 1
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_C_mul, coeff_rescaleCoeff, PowerSeries.coeff_smul,
      smul_eq_mul, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]
    · simp
  · rw [coeff_rescaleCurrent, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      MvPolynomial.derivation_C, mul_zero, add_zero]
    have hpd : MvPolynomial.pderiv (1 : PNat) (rescaleJet c (PowerSeries.coeff k P₁)) = 0 := by
      apply MvPolynomial.ext
      intro t
      change (MvPolynomial.pderiv (1 : PNat) (rescaleJet c (PowerSeries.coeff k P₁))).coeff t = 0
      rw [MvPolynomial.coeff_pderiv, coeff_rescaleJet]
      have h0t : (MvPolynomial.pderiv (1 : PNat) (PowerSeries.coeff k P₁)).coeff t = 0 := by
        rw [hp k hk]; rfl
      rw [MvPolynomial.coeff_pderiv] at h0t
      have hzero : (PowerSeries.coeff k P₁).coeff (t + Finsupp.single 1 1) = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ : ∃ n,
            PowerSeries.coeff n ((PowerSeries.coeff k P₁).coeff (t + Finsupp.single 1 1)) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          apply PowerSeries.ext
          intro m; rw [hall m, map_zero]
        have hn0 := congrArg (PowerSeries.coeff n) h0t
        rw [← Nat.cast_add_one] at hn0
        have hcC : ((t 1 + 1 : ℕ) : CoeffSeries L) = PowerSeries.C ((t 1 + 1 : ℕ) : L) := by
          simp
        rw [mul_comm, hcC, PowerSeries.coeff_C_mul, map_zero] at hn0
        have hpos : t 1 + 1 ≠ 0 := by omega
        rcases mul_eq_zero.mp hn0 with hm0 | hcn0
        · exact (Nat.cast_ne_zero.mpr hpos) hm0
        · exact hn hcn0
      rw [hzero, map_zero, mul_zero, zero_mul]
    rw [hpd, mul_zero]

lemma quasilinearCoeff_rescaleCurrent {c : L} (hc : c ≠ 0)
    (P₁ : FormalJetSeries L) (k : PNat) :
    quasilinearCoeff (rescaleCurrent c 1 P₁) k =
      PowerSeries.C c⁻¹ * rescaleCoeff c (quasilinearCoeff P₁ k) := by
  unfold quasilinearCoeff
  rw [coeff_rescaleCurrent, MvPolynomial.coeff_C_mul,
    coeff_rescaleJet, derivLength_single, pow_one, ← mul_assoc, ← PowerSeries.C.map_mul]
  congr 2
  rw [show (1 + 1 : ℕ) = 2 from rfl, pow_two, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

lemma viscousCoeff_rescaleCurrent {c : L} (hc : c ≠ 0) (P₁ : FormalJetSeries L) :
    viscousCoeff (rescaleCurrent c 1 P₁) =
      PowerSeries.C c⁻¹ * rescaleCoeff c (viscousCoeff P₁) :=
  quasilinearCoeff_rescaleCurrent hc P₁ 1

lemma constantCoeff_quasilinearCoeff_rescaleCurrent_self {P₁ : FormalJetSeries L} {k : PNat}
    (hc : PowerSeries.constantCoeff (quasilinearCoeff P₁ k) ≠ 0) :
    PowerSeries.constantCoeff
      (quasilinearCoeff
        (rescaleCurrent (PowerSeries.constantCoeff (quasilinearCoeff P₁ k)) 1 P₁) k) = 1 := by
  rw [quasilinearCoeff_rescaleCurrent hc, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_rescaleCoeff, inv_mul_cancel₀ hc]

lemma constantCoeff_viscousCoeff_rescaleCurrent_self {P₁ : FormalJetSeries L}
    (hc : PowerSeries.constantCoeff (viscousCoeff P₁) ≠ 0) :
    PowerSeries.constantCoeff
      (viscousCoeff
        (rescaleCurrent (PowerSeries.constantCoeff (viscousCoeff P₁)) 1 P₁)) = 1 :=
  constantCoeff_quasilinearCoeff_rescaleCurrent_self (k := 1) hc

end FieldRescaling

end ConservationLaws

end
