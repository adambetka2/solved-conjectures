module

public import ConservationLaws.JetAlgebra
public import ConservationLaws.StatementAudit
public import ConservationLaws.TaylorShift
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ConservationLaws

lemma iterate_totalDeriv_zero {K : Type*} [CommRing K] (n : ℕ) :
    (totalDeriv : JetPoly K → JetPoly K)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma totalDerivSeries_evolDeriv {K : Type*} [CommRing K] (Q A : FormalJetSeries K) :
    totalDerivSeries (evolDeriv Q A) = evolDeriv Q (totalDerivSeries A) := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_totalDerivSeries, coeff_evolDeriv, map_sum]
  refine Finset.sum_congr rfl fun ab _ => totalDeriv_evolDerivJet_comm _ _

lemma coeff_iterate_totalDerivSeries {K : Type*} [CommRing K]
    (n : ℕ) (A : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k ((totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] A) =
      (totalDeriv : JetPoly K → JetPoly K)^[n] (PowerSeries.coeff k A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_totalDerivSeries, ih]

lemma jet_support_neg {K : Type*} [CommRing K] (A : JetPoly K) :
    (-A).support = A.support := by
  ext s
  simp [MvPolynomial.mem_support_iff]

lemma jet_support_sub {K : Type*} [CommRing K] {A B : JetPoly K} {s : PNat →₀ ℕ}
    (hs : s ∈ (A - B).support) :
    s ∈ A.support ∪ B.support := by
  rw [sub_eq_add_neg] at hs
  have h := MvPolynomial.support_add hs
  rwa [jet_support_neg] at h

lemma support_sum_subset {K ι : Type*} [CommRing K] {S : Finset ι} {F : ι → JetPoly K}
    {s : PNat →₀ ℕ} (hs : s ∈ (∑ i ∈ S, F i).support) :
    ∃ i ∈ S, s ∈ (F i).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hs
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨i, hi, MvPolynomial.mem_support_iff.mpr hne⟩

lemma support_mul_subset {K : Type*} [CommRing K] {A B : JetPoly K} {s : PNat →₀ ℕ}
    (hs : s ∈ (A * B).support) :
    ∃ u v, u ∈ A.support ∧ v ∈ B.support ∧ u + v = s := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hs
  obtain ⟨uv, huv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨uv.1, uv.2, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne),
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne), Finset.mem_antidiagonal.mp huv⟩

lemma isHomogeneousWeight_hopfDelta {K : Type*} [Field K] [CharZero K]
    {w : ℕ} {P : JetPoly K} (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight (w + 1) (hopfDelta K P) := by
  rw [← almBracket_riemannCurrent_one]
  have hrc : IsHomogeneousWeight 0 (riemannCurrent K 1) := isHomogeneousWeight_C _
  simpa using isHomogeneousWeight_almBracket hrc hP

section SubstHomomorphisms

variable {K : Type*} [CommRing K]

lemma coeff_pow_eq_zero_of_lt {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) {n r : ℕ} (h : n < r) :
    PowerSeries.coeff n (δ ^ r) = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
    by_cases ha0 : ab.1 = 0
    · rw [ha0, hδ, zero_mul]
    · have hlt : ab.2 < r := by omega
      rw [ih hlt, mul_zero]

lemma coeff_substCoeffSeries_eq_sum_range {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (g : CoeffSeries K) {k N : ℕ} (hk : k ≤ N) :
    PowerSeries.coeff k (substCoeffSeries δ g) =
      ∑ r ∈ Finset.range (N + 1),
        MvPolynomial.C (taylorDividedDeriv r g) * PowerSeries.coeff k (δ ^ r) := by
  unfold substCoeffSeries
  rw [PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1)) fun r hrN hrk => ?_
  rw [Finset.mem_range] at hrN hrk
  have hkr : k < r := by omega
  rw [coeff_pow_eq_zero_of_lt hδ hkr, mul_zero]

lemma substCoeffSeries_zero (δ : FormalJetSeries K) :
    substCoeffSeries δ (0 : CoeffSeries K) = 0 := by
  apply PowerSeries.ext
  intro k
  unfold substCoeffSeries
  rw [PowerSeries.coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hz : taylorDividedDeriv r (0 : CoeffSeries K) = 0 := by
    apply PowerSeries.ext
    intro m
    simp
  rw [hz, map_zero, zero_mul]

lemma substCoeffSeries_add (δ : FormalJetSeries K) (f g : CoeffSeries K) :
    substCoeffSeries δ (f + g) = substCoeffSeries δ f + substCoeffSeries δ g := by
  apply PowerSeries.ext
  intro k
  unfold substCoeffSeries
  simp only [PowerSeries.coeff_mk, map_add, taylorDividedDeriv_add, add_mul,
    Finset.sum_add_distrib]

lemma substCoeffSeries_C {δ : FormalJetSeries K} (c : K) :
    substCoeffSeries δ (PowerSeries.C c) = constSeries K c := by
  apply PowerSeries.ext
  intro k
  unfold substCoeffSeries constSeries
  rw [PowerSeries.coeff_mk, Finset.sum_range_succ', pow_zero, taylorDividedDeriv_zero]
  have htail :
      ∑ r ∈ Finset.range k,
        MvPolynomial.C (taylorDividedDeriv (r + 1) (PowerSeries.C c)) *
          PowerSeries.coeff k (δ ^ (r + 1)) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    have hz : taylorDividedDeriv (r + 1) (PowerSeries.C c) = 0 := by
      apply PowerSeries.ext
      intro m
      have hne : m + (r + 1) ≠ 0 := by omega
      rw [coeff_taylorDividedDeriv, PowerSeries.coeff_C]
      simp only [hne, ↓reduceIte, mul_zero, map_zero]
    rw [hz, map_zero, zero_mul]
  rw [htail, zero_add, PowerSeries.coeff_one, PowerSeries.coeff_C]
  split_ifs with hk0
  · rw [mul_one]
  · rw [mul_zero]

lemma substCoeffSeries_one (δ : FormalJetSeries K) :
    substCoeffSeries δ (1 : CoeffSeries K) = 1 := by
  have h1 : (1 : CoeffSeries K) = PowerSeries.C 1 := by simp
  rw [h1, substCoeffSeries_C]
  unfold constSeries
  simp

lemma substCoeffSeries_X {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    substCoeffSeries δ PowerSeries.X = baseFieldSeries K + δ := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    unfold substCoeffSeries baseFieldSeries
    simp [-PowerSeries.coeff_zero_eq_constantCoeff, hδ, taylorDividedDeriv_zero]
  | succ m =>
    unfold substCoeffSeries baseFieldSeries
    rw [PowerSeries.coeff_mk, map_add, Finset.sum_range_succ', Finset.sum_range_succ',
      pow_zero, pow_one, taylorDividedDeriv_zero]
    have hD1 : taylorDividedDeriv 1 (PowerSeries.X : CoeffSeries K) = 1 := by
      apply PowerSeries.ext
      intro n
      rw [coeff_taylorDividedDeriv, PowerSeries.coeff_X, PowerSeries.coeff_one]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hn1 : n + 1 ≠ 1 := by omega
        simp only [hn1, hn0, ↓reduceIte, mul_zero]
    have htail :
        ∑ r ∈ Finset.range m,
          MvPolynomial.C (taylorDividedDeriv (r + 2) (PowerSeries.X : CoeffSeries K)) *
            PowerSeries.coeff (m + 1) (δ ^ (r + 2)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hz : taylorDividedDeriv (r + 2) (PowerSeries.X : CoeffSeries K) = 0 := by
        apply PowerSeries.ext
        intro n
        have hne : n + (r + 2) ≠ 1 := by omega
        rw [coeff_taylorDividedDeriv, PowerSeries.coeff_X]
        simp only [hne, ↓reduceIte, mul_zero, map_zero]
      rw [hz, map_zero, zero_mul]
    rw [htail, zero_add, hD1, map_one, one_mul, PowerSeries.coeff_one, PowerSeries.coeff_C]
    have hm0 : m + 1 ≠ 0 := by omega
    simp only [hm0, ↓reduceIte, mul_zero, add_zero, zero_add]

lemma substCoeffSeries_mul {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (f g : CoeffSeries K) :
    substCoeffSeries δ (f * g) = substCoeffSeries δ f * substCoeffSeries δ g := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mul]
  have hRHS :
      (∑ ij ∈ Finset.antidiagonal k,
        PowerSeries.coeff ij.1 (substCoeffSeries δ f) *
          PowerSeries.coeff ij.2 (substCoeffSeries δ g)) =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv a f * taylorDividedDeriv b g) *
          PowerSeries.coeff k (δ ^ (a + b)) := by
    trans (∑ ij ∈ Finset.antidiagonal k,
      (∑ a ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv a f) * PowerSeries.coeff ij.1 (δ ^ a)) *
      (∑ b ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv b g) * PowerSeries.coeff ij.2 (δ ^ b)))
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have hij_eq := Finset.mem_antidiagonal.mp hij
      rw [coeff_substCoeffSeries_eq_sum_range hδ f (N := k) (by omega),
        coeff_substCoeffSeries_eq_sum_range hδ g (N := k) (by omega)]
    · simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_mul]
      ring
  rw [hRHS, coeff_substCoeffSeries_eq_sum_range hδ (f * g) (le_refl k)]
  have hfilter :
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv a f * taylorDividedDeriv b g) *
          PowerSeries.coeff k (δ ^ (a + b))) =
      ∑ ab ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ab => ab.1 + ab.2 ≤ k),
        MvPolynomial.C (taylorDividedDeriv ab.1 f * taylorDividedDeriv ab.2 g) *
          PowerSeries.coeff k (δ ^ (ab.1 + ab.2)) := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    split_ifs with hle
    · rfl
    · have hlt : k < ab.1 + ab.2 := by omega
      rw [coeff_pow_eq_zero_of_lt hδ hlt, mul_zero]
  rw [hfilter]
  have hpart :
      (∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv r (f * g)) * PowerSeries.coeff k (δ ^ r)) =
      ∑ r ∈ Finset.range (k + 1),
        ∑ ab ∈ Finset.antidiagonal r,
          MvPolynomial.C (taylorDividedDeriv ab.1 f * taylorDividedDeriv ab.2 g) *
            PowerSeries.coeff k (δ ^ (ab.1 + ab.2)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [taylorDividedDeriv_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.mem_antidiagonal.mp hab]
  rw [hpart, Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun ab _ => ⟨ab.1 + ab.2, ab⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    dsimp only at hab ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma,
      Finset.mem_antidiagonal, and_true] at hab ⊢
    omega
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2
  · rintro ⟨r, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · apply Sigma.ext
      · dsimp; omega
      · rfl
  · rintro ⟨a, b⟩ _
    rfl

def substCoeffHom {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    CoeffSeries K →+* FormalJetSeries K where
  toFun := substCoeffSeries δ
  map_one' := substCoeffSeries_one δ
  map_mul' := substCoeffSeries_mul hδ
  map_zero' := substCoeffSeries_zero δ
  map_add' := substCoeffSeries_add δ

def substJetPolyHom {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    JetPoly K →+* FormalJetSeries K :=
  MvPolynomial.eval₂Hom (substCoeffHom hδ) (substJetVar δ)

lemma substJetPoly_eq_hom {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (P : JetPoly K) :
    substJetPoly δ P = substJetPolyHom hδ P :=
  rfl

lemma substJetPoly_zero {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    substJetPoly δ (0 : JetPoly K) = 0 := by
  rw [substJetPoly_eq_hom hδ, map_zero]

lemma substJetPoly_one {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    substJetPoly δ (1 : JetPoly K) = 1 := by
  rw [substJetPoly_eq_hom hδ, map_one]

lemma substJetPoly_add {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (P Q : JetPoly K) :
    substJetPoly δ (P + Q) = substJetPoly δ P + substJetPoly δ Q := by
  simp only [substJetPoly_eq_hom hδ, map_add]

lemma substJetPoly_sub {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (P Q : JetPoly K) :
    substJetPoly δ (P - Q) = substJetPoly δ P - substJetPoly δ Q := by
  simp only [substJetPoly_eq_hom hδ, map_sub]

lemma substJetPoly_mul {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (P Q : JetPoly K) :
    substJetPoly δ (P * Q) = substJetPoly δ P * substJetPoly δ Q := by
  simp only [substJetPoly_eq_hom hδ, map_mul]

@[simp]
lemma substJetPoly_C {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (g : CoeffSeries K) :
    substJetPoly δ (MvPolynomial.C g) = substCoeffSeries δ g := by
  rw [substJetPoly_eq_hom hδ, substJetPolyHom, MvPolynomial.eval₂Hom_C]
  rfl

@[simp]
lemma substJetPoly_X {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (j : PNat) :
    substJetPoly δ (MvPolynomial.X j) = substJetVar δ j := by
  rw [substJetPoly_eq_hom hδ, substJetPolyHom, MvPolynomial.eval₂Hom_X']

lemma substJetPoly_monomial {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (s : PNat →₀ ℕ) (g : CoeffSeries K) :
    substJetPoly δ (MvPolynomial.monomial s g) =
      substCoeffSeries δ g * s.prod (fun j e => substJetVar δ j ^ e) := by
  rw [substJetPoly_eq_hom hδ, substJetPolyHom, MvPolynomial.eval₂Hom_monomial]
  rfl

lemma coeff_zero_substCoeffSeries (δ : FormalJetSeries K) (g : CoeffSeries K) :
    PowerSeries.coeff 0 (substCoeffSeries δ g) = MvPolynomial.C g := by
  unfold substCoeffSeries
  simp [taylorDividedDeriv_zero]

lemma coeff_zero_substJetVar {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (j : PNat) :
    PowerSeries.coeff 0 (substJetVar δ j) = MvPolynomial.X j := by
  unfold substJetVar
  rw [map_add, PowerSeries.coeff_C]
  simp [hδ]

lemma coeff_zero_substJetPoly {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (P : JetPoly K) :
    PowerSeries.coeff 0 (substJetPoly δ P) = P := by
  induction P using MvPolynomial.induction_on with
  | C g =>
    rw [substJetPoly_C hδ, coeff_zero_substCoeffSeries]
  | add P Q hP hQ =>
    rw [substJetPoly_add hδ, map_add, hP, hQ]
  | mul_X P j hP =>
    rw [substJetPoly_mul hδ, substJetPoly_X hδ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hP, coeff_zero_substJetVar hδ]

@[simp]
lemma coeff_jetSubst (δ R : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k (jetSubst δ R) =
      ∑ m ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - m) (substJetPoly δ (PowerSeries.coeff m R)) := by
  simp [jetSubst]

lemma coeff_zero_jetSubst {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (R : FormalJetSeries K) :
    PowerSeries.coeff 0 (jetSubst δ R) = PowerSeries.coeff 0 R := by
  rw [coeff_jetSubst, Finset.sum_range_one, Nat.sub_zero, coeff_zero_substJetPoly hδ]

lemma jetSubst_C {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) (P : JetPoly K) :
    jetSubst δ (PowerSeries.C P) = substJetPoly δ P := by
  apply PowerSeries.ext
  intro k
  rw [coeff_jetSubst, Finset.sum_range_succ']
  have htail :
      ∑ m ∈ Finset.range k,
        PowerSeries.coeff (k - (m + 1))
          (substJetPoly δ (PowerSeries.coeff (m + 1) (PowerSeries.C P))) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : m + 1 ≠ 0 := by omega
    rw [PowerSeries.coeff_C]
    simp only [hne, ↓reduceIte, substJetPoly_zero hδ, map_zero]
  rw [htail, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_C]

lemma jetSubst_baseFieldSeries {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    jetSubst δ (baseFieldSeries K) = baseFieldSeries K + δ := by
  unfold baseFieldSeries
  rw [jetSubst_C hδ, substJetPoly_C hδ, substCoeffSeries_X hδ]
  rfl

lemma jetSubst_constSeries {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) (c : K) :
    jetSubst δ (constSeries K c) = constSeries K c := by
  unfold constSeries
  rw [jetSubst_C hδ, substJetPoly_C hδ, substCoeffSeries_C]
  rfl

lemma jetSubst_zero {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    jetSubst δ (0 : FormalJetSeries K) = 0 := by
  have h0 : (0 : FormalJetSeries K) = PowerSeries.C 0 := by simp
  conv_lhs => rw [h0]
  rw [jetSubst_C hδ, substJetPoly_zero hδ]

lemma jetSubst_one {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    jetSubst δ (1 : FormalJetSeries K) = 1 := by
  have h1 : (1 : FormalJetSeries K) = PowerSeries.C 1 := by simp
  conv_lhs => rw [h1]
  rw [jetSubst_C hδ, substJetPoly_one hδ]

lemma jetSubst_add {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (R₁ R₂ : FormalJetSeries K) :
    jetSubst δ (R₁ + R₂) = jetSubst δ R₁ + jetSubst δ R₂ := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_jetSubst, map_add, substJetPoly_add hδ, Finset.sum_add_distrib]

lemma jetSubst_sub {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (R₁ R₂ : FormalJetSeries K) :
    jetSubst δ (R₁ - R₂) = jetSubst δ R₁ - jetSubst δ R₂ := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_jetSubst, map_sub, substJetPoly_sub hδ, Finset.sum_sub_distrib]

lemma jetSubst_mul {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (R₁ R₂ : FormalJetSeries K) :
    jetSubst δ (R₁ * R₂) = jetSubst δ R₁ * jetSubst δ R₂ := by
  apply PowerSeries.ext
  intro k
  rw [coeff_jetSubst, PowerSeries.coeff_mul]
  have hLHS :
      (∑ m ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - m) (substJetPoly δ (PowerSeries.coeff m (R₁ * R₂)))) =
      ∑ m ∈ Finset.range (k + 1),
        ∑ ab ∈ Finset.antidiagonal m,
          ∑ pq ∈ Finset.antidiagonal (k - m),
            PowerSeries.coeff pq.1 (substJetPoly δ (PowerSeries.coeff ab.1 R₁)) *
              PowerSeries.coeff pq.2 (substJetPoly δ (PowerSeries.coeff ab.2 R₂)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_mul, substJetPoly_eq_hom hδ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← substJetPoly_eq_hom hδ, substJetPoly_mul hδ, PowerSeries.coeff_mul]
  have hRHS :
      (∑ ij ∈ Finset.antidiagonal k,
        PowerSeries.coeff ij.1 (jetSubst δ R₁) * PowerSeries.coeff ij.2 (jetSubst δ R₂)) =
      ∑ ij ∈ Finset.antidiagonal k,
        ∑ ab ∈ Finset.range (ij.1 + 1) ×ˢ Finset.range (ij.2 + 1),
          PowerSeries.coeff (ij.1 - ab.1) (substJetPoly δ (PowerSeries.coeff ab.1 R₁)) *
            PowerSeries.coeff (ij.2 - ab.2) (substJetPoly δ (PowerSeries.coeff ab.2 R₂)) := by
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [coeff_jetSubst, coeff_jetSubst, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hLHS, hRHS, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun x _ => ⟨(x.1.2.1 + x.2.1, x.1.2.2 + x.2.2), x.1.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨m, ⟨a, b⟩⟩, ⟨p, q⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_product] at hx ⊢
    omega
  · rintro ⟨⟨m₁, ⟨a₁, b₁⟩⟩, ⟨p₁, q₁⟩⟩ hx₁ ⟨⟨m₂, ⟨a₂, b₂⟩⟩, ⟨p₂, q₂⟩⟩ hx₂ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal,
      Sigma.mk.injEq, Prod.mk.injEq] at hx₁ hx₂ h
    obtain ⟨⟨hi, hj⟩, h2⟩ := h
    obtain ⟨ha, hb⟩ := Prod.mk.inj (eq_of_heq h2)
    subst ha hb
    have hm : m₁ = m₂ := by omega
    subst hm
    apply Sigma.ext
    · rfl
    · exact heq_of_eq (Prod.ext (by dsimp; omega) (by dsimp; omega))
  · rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
      Finset.mem_range] at hy
    refine ⟨⟨⟨a + b, (a, b)⟩, (i - a, j - b)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
      omega
    · apply Sigma.ext
      · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · rfl
  · rintro ⟨⟨m, ⟨a, b⟩⟩, ⟨p, q⟩⟩ _
    dsimp
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]

def jetSubstHom {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    FormalJetSeries K →+* FormalJetSeries K where
  toFun := jetSubst δ
  map_one' := jetSubst_one hδ
  map_mul' := jetSubst_mul hδ
  map_zero' := jetSubst_zero hδ
  map_add' := jetSubst_add hδ

lemma jetSubst_zero_disp (R : FormalJetSeries K) :
    jetSubst (0 : FormalJetSeries K) R = R := by
  have h0 : PowerSeries.coeff 0 (0 : FormalJetSeries K) = 0 := map_zero _
  have hsubP : ∀ P : JetPoly K, substJetPoly (0 : FormalJetSeries K) P = PowerSeries.C P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C g =>
      rw [substJetPoly_C h0]
      apply PowerSeries.ext
      intro k
      unfold substCoeffSeries
      rw [PowerSeries.coeff_mk, Finset.sum_range_succ', pow_zero, taylorDividedDeriv_zero]
      have htail :
          ∑ r ∈ Finset.range k,
            MvPolynomial.C (taylorDividedDeriv (r + 1) g) *
              PowerSeries.coeff k ((0 : FormalJetSeries K) ^ (r + 1)) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [zero_pow (Nat.succ_ne_zero r), map_zero, mul_zero]
      rw [htail, zero_add, PowerSeries.coeff_one, PowerSeries.coeff_C]
      split_ifs <;> simp
    | add P₁ P₂ h₁ h₂ =>
      rw [substJetPoly_add h0, h₁, h₂, map_add]
    | mul_X P₁ j h₁ =>
      rw [substJetPoly_mul h0, substJetPoly_X h0, h₁]
      have hvar : substJetVar (0 : FormalJetSeries K) j = PowerSeries.C (MvPolynomial.X j) := by
        apply PowerSeries.ext
        intro k
        unfold substJetVar
        simp
      rw [hvar, ← map_mul]
  apply PowerSeries.ext
  intro k
  rw [coeff_jetSubst]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - m)
        (substJetPoly (0 : FormalJetSeries K) (PowerSeries.coeff m R)) =
      if m = k then PowerSeries.coeff k R else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [hsubP, PowerSeries.coeff_C]
    by_cases hmk : m = k
    · subst hmk
      simp
    · have hsub : k - m ≠ 0 := by omega
      simp only [hsub, hmk, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

lemma jetSubst_injective {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    Function.Injective (jetSubst δ) := by
  intro R₁ R₂ h
  apply PowerSeries.ext
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk := congrArg (PowerSeries.coeff k) h
    rw [coeff_jetSubst, coeff_jetSubst, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.sub_self, coeff_zero_substJetPoly hδ, coeff_zero_substJetPoly hδ] at hk
    have hprev :
        ∑ m ∈ Finset.range k,
          PowerSeries.coeff (k - m) (substJetPoly δ (PowerSeries.coeff m R₁)) =
        ∑ m ∈ Finset.range k,
          PowerSeries.coeff (k - m) (substJetPoly δ (PowerSeries.coeff m R₂)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [ih m (Finset.mem_range.mp hm)]
    rw [hprev] at hk
    exact add_left_cancel hk

lemma coeff_pow_congr {δ₁ δ₂ : FormalJetSeries K} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m δ₁ = PowerSeries.coeff m δ₂) :
    ∀ (r : ℕ), ∀ m ≤ n, PowerSeries.coeff m (δ₁ ^ r) = PowerSeries.coeff m (δ₂ ^ r) := by
  intro r
  induction r with
  | zero =>
    intro m _; rfl
  | succ r ih =>
    intro m hm
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    rw [h ab.1 (by omega), ih ab.2 (by omega)]

lemma coeff_substJetPoly_congr {δ₁ δ₂ : FormalJetSeries K}
    (hδ₁ : PowerSeries.coeff 0 δ₁ = 0) (hδ₂ : PowerSeries.coeff 0 δ₂ = 0)
    {n : ℕ} (h : ∀ m ≤ n, PowerSeries.coeff m δ₁ = PowerSeries.coeff m δ₂)
    (P : JetPoly K) :
    ∀ m ≤ n, PowerSeries.coeff m (substJetPoly δ₁ P) =
      PowerSeries.coeff m (substJetPoly δ₂ P) := by
  induction P using MvPolynomial.induction_on with
  | C g =>
    intro m hm
    rw [substJetPoly_C hδ₁, substJetPoly_C hδ₂]
    unfold substCoeffSeries
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_pow_congr h r m hm]
  | add P Q hP hQ =>
    intro m hm
    rw [substJetPoly_add hδ₁, substJetPoly_add hδ₂, map_add, map_add, hP m hm, hQ m hm]
  | mul_X P j hP =>
    intro m hm
    rw [substJetPoly_mul hδ₁, substJetPoly_mul hδ₂, substJetPoly_X hδ₁, substJetPoly_X hδ₂,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    have hvar : PowerSeries.coeff ab.2 (substJetVar δ₁ j) =
        PowerSeries.coeff ab.2 (substJetVar δ₂ j) := by
      unfold substJetVar
      rw [map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h ab.2 (by omega)]
    rw [hP ab.1 (by omega), hvar]

end SubstHomomorphisms

section GradingPreservation

variable {K : Type*} [CommRing K]

lemma isHomogeneousDeg_mul {d₁ d₂ : ℤ} {A B : FormalJetSeries K}
    (hA : IsHomogeneousDeg d₁ A) (hB : IsHomogeneousDeg d₂ B) :
    IsHomogeneousDeg (d₁ + d₂) (A * B) := by
  intro k s hs
  rw [PowerSeries.coeff_mul] at hs
  obtain ⟨ab, hab_mem, hab_s⟩ := support_sum_subset hs
  have hab_eq : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab_mem
  obtain ⟨u, v, hu, hv, rfl⟩ := support_mul_subset hab_s
  have h1 := hA ab.1 u hu
  have h2 := hB ab.2 v hv
  rw [diffWeight_add]
  omega

lemma isHomogeneousDeg_pow {d : ℤ} {A : FormalJetSeries K}
    (hA : IsHomogeneousDeg d A) (r : ℕ) :
    IsHomogeneousDeg ((r : ℤ) * d) (A ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, Int.ofNat_zero, zero_mul]
    intro k s hs
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : PowerSeries.coeff 0 (1 : FormalJetSeries K) = MvPolynomial.C 1 := by simp
      rw [h1] at hs
      have hw := isHomogeneousWeight_C (1 : CoeffSeries K) s hs
      omega
    · rw [PowerSeries.coeff_one] at hs
      simp only [hk0, ↓reduceIte, MvPolynomial.support_zero, Finset.notMem_empty] at hs
  | succ r ih =>
    rw [pow_succ', show ((r + 1 : ℕ) : ℤ) * d = d + (r : ℤ) * d by push_cast; ring]
    exact isHomogeneousDeg_mul hA ih

lemma isHomogeneousDeg_substCoeffSeries {δ : FormalJetSeries K}
    (hδdeg : IsHomogeneousDeg 0 δ) (g : CoeffSeries K) :
    IsHomogeneousDeg 0 (substCoeffSeries δ g) := by
  have hpow : ∀ r : ℕ, IsHomogeneousDeg 0 (δ ^ r) := by
    intro r
    have h := isHomogeneousDeg_pow hδdeg r
    simpa using h
  intro k s hs
  unfold substCoeffSeries at hs
  rw [PowerSeries.coeff_mk] at hs
  obtain ⟨r, _, hrs⟩ := support_sum_subset hs
  obtain ⟨u, v, hu, hv, rfl⟩ := support_mul_subset hrs
  have hu0 : diffWeight u = 0 := isHomogeneousWeight_C _ u hu
  have hv0 := hpow r k v hv
  rw [diffWeight_add, hu0, zero_add]
  exact hv0

lemma isHomogeneousDeg_substJetVar {δ : FormalJetSeries K}
    (hδdeg : IsHomogeneousDeg 0 δ) (j : PNat) :
    IsHomogeneousDeg (j : ℤ) (substJetVar δ j) := by
  intro k s hs
  unfold substJetVar at hs
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk] at hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
  · by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte] at hs1
      have hw : diffWeight s = (j : ℕ) := isHomogeneousWeight_X j s hs1
      omega
    · simp only [hk0, ↓reduceIte, MvPolynomial.support_zero, Finset.notMem_empty] at hs1
  · have hδk : IsHomogeneousWeight k (PowerSeries.coeff k δ) :=
      (isHomogeneousDeg_zero_iff.mp hδdeg) k
    have hiter : IsHomogeneousWeight (k + (j : ℕ))
        ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (PowerSeries.coeff k δ)) := by
      clear * - hδk
      induction (j : ℕ) with
      | zero => simpa using hδk
      | succ m ih =>
        rw [Function.iterate_succ_apply', ← Nat.add_assoc]
        exact isHomogeneousWeight_totalDeriv ih
    have hw := hiter s hs2
    omega

lemma isHomogeneousDeg_substJetPoly {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (hδdeg : IsHomogeneousDeg 0 δ)
    {w : ℕ} {P : JetPoly K} (hP : IsHomogeneousWeight w P) :
    IsHomogeneousDeg (w : ℤ) (substJetPoly δ P) := by
  intro k s hs
  have hsum : substJetPoly δ P =
      ∑ t ∈ P.support, substJetPoly δ (MvPolynomial.monomial t (P.coeff t)) := by
    conv_lhs => rw [P.as_sum]
    rw [substJetPoly_eq_hom hδ, map_sum]
    rfl
  rw [hsum, map_sum] at hs
  obtain ⟨t, htP, hts⟩ := support_sum_subset hs
  have htw : diffWeight t = w := hP t htP
  have hmon : IsHomogeneousDeg (diffWeight t : ℤ)
      (substJetPoly δ (MvPolynomial.monomial t (P.coeff t))) := by
    rw [substJetPoly_monomial hδ]
    have hprod : ∀ v : PNat →₀ ℕ, IsHomogeneousDeg (diffWeight v : ℤ)
        (v.prod (fun j e => substJetVar δ j ^ e)) := by
      intro v
      induction v using Finsupp.induction with
      | zero =>
        rw [diffWeight_zero, Finsupp.prod_zero_index, Nat.cast_zero]
        simpa using isHomogeneousDeg_pow (isHomogeneousDeg_zero_baseField K) 0
      | single_add j e u hju he ih =>
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          diffWeight_add, diffWeight_single,
          Finsupp.prod_single_index (h := fun x m => substJetVar δ x ^ m) (pow_zero _),
          Nat.cast_add, Nat.cast_mul, mul_comm ((j : ℕ) : ℤ) (e : ℤ)]
        exact isHomogeneousDeg_mul (isHomogeneousDeg_pow (isHomogeneousDeg_substJetVar hδdeg j) e) ih
    have hm := isHomogeneousDeg_mul (isHomogeneousDeg_substCoeffSeries hδdeg (P.coeff t)) (hprod t)
    simpa using hm
  rw [← htw]
  exact hmon k s hts

lemma isHomogeneousDeg_jetSubst {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (hδdeg : IsHomogeneousDeg 0 δ)
    {d : ℤ} {R : FormalJetSeries K} (hR : IsHomogeneousDeg d R) :
    IsHomogeneousDeg d (jetSubst δ R) := by
  intro k s hs
  rw [coeff_jetSubst] at hs
  obtain ⟨m, hm_mem, hms⟩ := support_sum_subset hs
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  by_cases hRm : PowerSeries.coeff m R = 0
  · rw [hRm, substJetPoly_zero hδ, map_zero] at hms
    simp at hms
  · have hwm_nonneg : 0 ≤ d + (m : ℤ) := by
      obtain ⟨t, ht⟩ := MvPolynomial.support_nonempty.mpr hRm
      have hdeg := hR m t ht
      omega
    let w : ℕ := (d + (m : ℤ)).toNat
    have hw_eq : (w : ℤ) = d + (m : ℤ) := Int.toNat_of_nonneg hwm_nonneg
    have hRw : IsHomogeneousWeight w (PowerSeries.coeff m R) := by
      intro t ht
      have hdeg := hR m t ht
      omega
    have hsub := isHomogeneousDeg_substJetPoly hδ hδdeg hRw (k - m) s hms
    omega

lemma isHomogeneousDeg_totalDerivSeries {d : ℤ} {R : FormalJetSeries K}
    (hR : IsHomogeneousDeg d R) :
    IsHomogeneousDeg (d + 1) (totalDerivSeries R) := by
  intro k s hs
  rw [coeff_totalDerivSeries] at hs
  by_cases hRk : PowerSeries.coeff k R = 0
  · rw [hRk, map_zero] at hs
    simp at hs
  · obtain ⟨t₀, ht₀⟩ := MvPolynomial.support_nonempty.mpr hRk
    have hnonneg : 0 ≤ d + (k : ℤ) := by
      have hd0 := hR k t₀ ht₀
      omega
    let w : ℕ := (d + (k : ℤ)).toNat
    have hw_eq : (w : ℤ) = d + (k : ℤ) := Int.toNat_of_nonneg hnonneg
    have hRw : IsHomogeneousWeight w (PowerSeries.coeff k R) := by
      intro t ht
      have hd0 := hR k t ht
      omega
    have htdw := isHomogeneousWeight_totalDeriv hRw s hs
    omega

lemma isHomogeneousDeg_evolDeriv {d : ℤ} {Q R : FormalJetSeries K}
    (hQ : IsHomogeneousDeg 1 Q) (hR : IsHomogeneousDeg d R) :
    IsHomogeneousDeg (d + 1) (evolDeriv Q R) := by
  intro k s hs
  rw [coeff_evolDeriv] at hs
  obtain ⟨ab, hab_mem, hab_s⟩ := support_sum_subset hs
  have hab_eq : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab_mem
  have hQa : IsHomogeneousWeight (ab.1 + 1) (PowerSeries.coeff ab.1 Q) :=
    (isHomogeneousDeg_one_iff.mp hQ) ab.1
  by_cases hRb : PowerSeries.coeff ab.2 R = 0
  · rw [hRb, map_zero] at hab_s
    simp at hab_s
  · obtain ⟨t₀, ht₀⟩ := MvPolynomial.support_nonempty.mpr hRb
    have hnonneg : 0 ≤ d + (ab.2 : ℤ) := by
      have hd0 := hR ab.2 t₀ ht₀
      omega
    let w : ℕ := (d + (ab.2 : ℤ)).toNat
    have hw_eq : (w : ℤ) = d + (ab.2 : ℤ) := Int.toNat_of_nonneg hnonneg
    have hRw : IsHomogeneousWeight w (PowerSeries.coeff ab.2 R) := by
      intro t ht
      have hd0 := hR ab.2 t ht
      omega
    have hevw := isHomogeneousWeight_evolDerivJet hQa hRw s hab_s
    omega

end GradingPreservation

section ChainRulesAndGroup

variable {K : Type*} [CommRing K]

lemma derivative_taylorDividedDeriv (r : ℕ) (g : CoeffSeries K) :
    PowerSeries.derivative (taylorDividedDeriv r g) =
      taylorDividedDeriv r (PowerSeries.derivative g) := by
  apply PowerSeries.ext
  intro m
  simp only [PowerSeries.coeff_derivative, coeff_taylorDividedDeriv]
  have h1 : (m + 1 + r) * Nat.choose (m + r) r =
      Nat.choose (m + 1 + r) (r + 1) * (r + 1) := by
    rw [show m + 1 + r = m + r + 1 by omega]
    exact Nat.add_one_mul_choose_eq (m + r) r
  have h2 : Nat.choose (m + 1 + r) (r + 1) * (r + 1) =
      Nat.choose (m + 1 + r) r * (m + 1) := by
    have hs := Nat.choose_succ_right_eq (m + 1 + r) r
    have hsub : m + 1 + r - r = m + 1 := by omega
    rwa [hsub] at hs
  have hnat : Nat.choose (m + 1 + r) r * (m + 1) =
      Nat.choose (m + r) r * (m + r + 1) := by
    have h3 : (m + 1 + r) * Nat.choose (m + r) r =
        Nat.choose (m + 1 + r) r * (m + 1) := h1.trans h2
    rw [show m + 1 + r = m + r + 1 by omega] at h3 ⊢
    rw [Nat.mul_comm] at h3
    exact h3.symm
  have hK : ((Nat.choose (m + 1 + r) r : K) * ((m : K) + 1)) =
      (Nat.choose (m + r) r : K) * (((m + r : ℕ) : K) + 1) := by
    have hc := congrArg (Nat.cast (R := K)) hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc
  rw [show m + 1 + r = m + r + 1 by omega] at hK ⊢
  calc
    (Nat.choose (m + r + 1) r : K) * PowerSeries.coeff (m + r + 1) g * ((m : K) + 1)
      = ((Nat.choose (m + r + 1) r : K) * ((m : K) + 1)) *
          PowerSeries.coeff (m + r + 1) g := by ring
    _ = (Nat.choose (m + r) r : K) *
          (PowerSeries.coeff (m + r + 1) g * (((m + r : ℕ) : K) + 1)) := by
        rw [hK]
        ring

lemma totalDerivSeries_add (A B : FormalJetSeries K) :
    totalDerivSeries (A + B) = totalDerivSeries A + totalDerivSeries B := by
  apply PowerSeries.ext
  intro k
  simp [coeff_totalDerivSeries]

lemma totalDerivSeries_sub (A B : FormalJetSeries K) :
    totalDerivSeries (A - B) = totalDerivSeries A - totalDerivSeries B := by
  apply PowerSeries.ext
  intro k
  simp [coeff_totalDerivSeries]

lemma totalDerivSeries_neg (A : FormalJetSeries K) :
    totalDerivSeries (-A) = -totalDerivSeries A := by
  apply PowerSeries.ext
  intro k
  simp [coeff_totalDerivSeries]

lemma totalDerivSeries_zero :
    totalDerivSeries (0 : FormalJetSeries K) = 0 := by
  apply PowerSeries.ext
  intro k
  simp [coeff_totalDerivSeries]

lemma totalDerivSeries_mul (A B : FormalJetSeries K) :
    totalDerivSeries (A * B) = A * totalDerivSeries B + totalDerivSeries A * B := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_totalDerivSeries, map_add, PowerSeries.coeff_mul, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ab _ => mul_comm _ _

lemma totalDerivSeries_pow (A : FormalJetSeries K) (r : ℕ) :
    totalDerivSeries (A ^ r) = (r : K) • (A ^ (r - 1) * totalDerivSeries A) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    apply PowerSeries.ext
    intro k
    rw [coeff_totalDerivSeries, map_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    cases r with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul]
    | succ m =>
      rw [pow_succ', totalDerivSeries_mul, ih]
      simp only [Nat.add_sub_cancel]
      have hmul : A * ((m + 1 : ℕ) : K) • (A ^ m * totalDerivSeries A) =
          ((m + 1 : ℕ) : K) • (A ^ (m + 1) * totalDerivSeries A) := by
        rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
      rw [hmul, mul_comm (totalDerivSeries A) (A ^ (m + 1)),
        show ((m + 1 + 1 : ℕ) : K) = ((m + 1 : ℕ) : K) + 1 by push_cast; ring,
        add_smul, one_smul]

lemma evolDeriv_add (Q A B : FormalJetSeries K) :
    evolDeriv Q (A + B) = evolDeriv Q A + evolDeriv Q B := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_evolDeriv, map_add, Finset.sum_add_distrib]

lemma evolDeriv_sub (Q A B : FormalJetSeries K) :
    evolDeriv Q (A - B) = evolDeriv Q A - evolDeriv Q B := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_evolDeriv, map_sub, Finset.sum_sub_distrib]

lemma evolDeriv_zero (Q : FormalJetSeries K) :
    evolDeriv Q (0 : FormalJetSeries K) = 0 := by
  apply PowerSeries.ext
  intro k
  simp [coeff_evolDeriv]

lemma evolDeriv_C_const (Q : FormalJetSeries K) (c : K) :
    evolDeriv Q (constSeries K c) = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, map_zero]
  refine Finset.sum_eq_zero fun ab _ => ?_
  by_cases hb0 : ab.2 = 0
  · rw [hb0, constSeries, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      evolDerivJet_C, PowerSeries.derivative_C, map_zero, mul_zero]
  · unfold constSeries
    rw [PowerSeries.coeff_C]
    simp only [hb0, ↓reduceIte, map_zero]

lemma evolDeriv_mul (Q A B : FormalJetSeries K) :
    evolDeriv Q (A * B) = A * evolDeriv Q B + evolDeriv Q A * B := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hLHS :
      (∑ pq ∈ Finset.antidiagonal k,
        evolDerivJet (PowerSeries.coeff pq.1 Q) (PowerSeries.coeff pq.2 (A * B))) =
      ∑ pq ∈ Finset.antidiagonal k,
        ∑ uv ∈ Finset.antidiagonal pq.2,
          (PowerSeries.coeff uv.1 A * evolDerivJet (PowerSeries.coeff pq.1 Q) (PowerSeries.coeff uv.2 B) +
           evolDerivJet (PowerSeries.coeff pq.1 Q) (PowerSeries.coeff uv.1 A) * PowerSeries.coeff uv.2 B) := by
    refine Finset.sum_congr rfl fun pq _ => ?_
    rw [PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun uv _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (PowerSeries.coeff uv.2 B)]
  rw [hLHS]
  simp only [Finset.sum_add_distrib]
  congr 1
  · trans (∑ ij ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal ij.2,
      PowerSeries.coeff ij.1 A *
        evolDerivJet (PowerSeries.coeff rs.1 Q) (PowerSeries.coeff rs.2 B))
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨p, q⟩, ⟨u, v⟩⟩ hx
        dsimp only at hx ⊢
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
        omega
      · rintro ⟨⟨p₁, q₁⟩, ⟨u₁, v₁⟩⟩ hx₁ ⟨⟨p₂, q₂⟩, ⟨u₂, v₂⟩⟩ hx₂ h
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Sigma.mk.injEq,
          Prod.mk.injEq] at hx₁ hx₂ h
        obtain ⟨⟨hu, _⟩, h2⟩ := h
        obtain ⟨hp, hv⟩ := Prod.mk.inj (eq_of_heq h2)
        subst hu hp hv
        apply Sigma.ext
        · exact Prod.ext rfl (by dsimp; omega)
        · rfl
      · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        refine ⟨⟨(r, i + s), (i, s)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
          omega
        · apply Sigma.ext
          · exact Prod.ext rfl (by dsimp; omega)
          · rfl
      · rintro ⟨⟨p, q⟩, ⟨u, v⟩⟩ _
        rfl
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [coeff_evolDeriv, Finset.mul_sum]
  · trans (∑ ij ∈ Finset.antidiagonal k, ∑ rs ∈ Finset.antidiagonal ij.1,
      evolDerivJet (PowerSeries.coeff rs.1 Q) (PowerSeries.coeff rs.2 A) *
        PowerSeries.coeff ij.2 B)
    · rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun x _ => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨⟨p, q⟩, ⟨u, v⟩⟩ hx
        dsimp only at hx ⊢
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
        omega
      · rintro ⟨⟨p₁, q₁⟩, ⟨u₁, v₁⟩⟩ hx₁ ⟨⟨p₂, q₂⟩, ⟨u₂, v₂⟩⟩ hx₂ h
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Sigma.mk.injEq,
          Prod.mk.injEq] at hx₁ hx₂ h
        obtain ⟨⟨_, hv⟩, h2⟩ := h
        obtain ⟨hp, hu⟩ := Prod.mk.inj (eq_of_heq h2)
        subst hu hp hv
        apply Sigma.ext
        · exact Prod.ext rfl (by dsimp; omega)
        · rfl
      · rintro ⟨⟨i, j⟩, ⟨r, s⟩⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        refine ⟨⟨(r, s + j), (s, j)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
          omega
        · apply Sigma.ext
          · exact Prod.ext (by dsimp; omega) rfl
          · rfl
      · rintro ⟨⟨p, q⟩, ⟨u, v⟩⟩ _
        rfl
    · refine Finset.sum_congr rfl fun ij _ => ?_
      rw [coeff_evolDeriv, Finset.sum_mul]

lemma evolDeriv_pow (Q A : FormalJetSeries K) (r : ℕ) :
    evolDeriv Q (A ^ r) = (r : K) • (A ^ (r - 1) * evolDeriv Q A) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul]
    have h1 : (1 : FormalJetSeries K) = constSeries K 1 := by
      unfold constSeries; simp
    rw [h1, evolDeriv_C_const]
  | succ r ih =>
    cases r with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, one_smul]
    | succ m =>
      rw [pow_succ', evolDeriv_mul, ih]
      simp only [Nat.add_sub_cancel]
      have hmul : A * ((m + 1 : ℕ) : K) • (A ^ m * evolDeriv Q A) =
          ((m + 1 : ℕ) : K) • (A ^ (m + 1) * evolDeriv Q A) := by
        rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
      rw [hmul, mul_comm (evolDeriv Q A) (A ^ (m + 1)),
        show ((m + 1 + 1 : ℕ) : K) = ((m + 1 : ℕ) : K) + 1 by push_cast; ring,
        add_smul, one_smul]

lemma totalDerivSeries_substCoeffSeries {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (g : CoeffSeries K) :
    totalDerivSeries (substCoeffSeries δ g) =
      substCoeffSeries δ (PowerSeries.derivative g) * substJetVar δ 1 := by
  have hvar1 : substJetVar δ 1 =
      PowerSeries.C (MvPolynomial.X 1) + totalDerivSeries δ := by
    apply PowerSeries.ext
    intro k
    unfold substJetVar
    simp [coeff_totalDerivSeries]
  rw [hvar1, mul_add]
  apply PowerSeries.ext
  intro k
  rw [coeff_totalDerivSeries, map_add,
    coeff_substCoeffSeries_eq_sum_range hδ g (N := k + 1) (by omega), map_sum]
  have hsplit :
      (∑ r ∈ Finset.range (k + 1 + 1),
        totalDeriv (MvPolynomial.C (taylorDividedDeriv r g) * PowerSeries.coeff k (δ ^ r))) =
      (∑ r ∈ Finset.range (k + 1 + 1),
        MvPolynomial.C (taylorDividedDeriv r (PowerSeries.derivative g)) *
          MvPolynomial.X 1 * PowerSeries.coeff k (δ ^ r)) +
      (∑ r ∈ Finset.range (k + 1 + 1),
        MvPolynomial.C (taylorDividedDeriv r g) *
          PowerSeries.coeff k (totalDerivSeries (δ ^ r))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_C,
      derivative_taylorDividedDeriv, coeff_totalDerivSeries, add_comm]
    ring
  rw [hsplit]
  congr 1
  · rw [mul_comm _ (PowerSeries.C (MvPolynomial.X 1)), PowerSeries.coeff_C_mul,
      coeff_substCoeffSeries_eq_sum_range hδ _ (N := k + 1) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  · rw [Finset.sum_range_succ', totalDerivSeries_pow δ 0, Nat.cast_zero, zero_smul,
      map_zero, mul_zero, add_zero]
    rw [PowerSeries.coeff_mul]
    have hRHS :
        (∑ ij ∈ Finset.antidiagonal k,
          PowerSeries.coeff ij.1 (substCoeffSeries δ (PowerSeries.derivative g)) *
            PowerSeries.coeff ij.2 (totalDerivSeries δ)) =
        ∑ r ∈ Finset.range (k + 1),
          MvPolynomial.C (taylorDividedDeriv r (PowerSeries.derivative g)) *
            PowerSeries.coeff k (δ ^ r * totalDerivSeries δ) := by
      trans (∑ ij ∈ Finset.antidiagonal k,
        (∑ r ∈ Finset.range (k + 1),
          MvPolynomial.C (taylorDividedDeriv r (PowerSeries.derivative g)) *
            PowerSeries.coeff ij.1 (δ ^ r)) *
          PowerSeries.coeff ij.2 (totalDerivSeries δ))
      · refine Finset.sum_congr rfl fun ij hij => ?_
        have hij_eq := Finset.mem_antidiagonal.mp hij
        rw [coeff_substCoeffSeries_eq_sum_range hδ _ (N := k) (by omega)]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [PowerSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by ring
    rw [hRHS]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [totalDerivSeries_pow, Nat.add_sub_cancel, taylorDividedDeriv_derivative,
      PowerSeries.coeff_smul]
    have hsmul1 :
        (MvPolynomial.C (((r + 1 : ℕ) : K) • taylorDividedDeriv (r + 1) g) : JetPoly K) =
          ((r + 1 : ℕ) : K) • MvPolynomial.C (taylorDividedDeriv (r + 1) g) := by
      apply MvPolynomial.ext
      intro s
      simp [MvPolynomial.coeff_C]
    rw [hsmul1, smul_mul_assoc, mul_smul_comm]

lemma totalDerivSeries_substJetVar (δ : FormalJetSeries K) (j : PNat) :
    totalDerivSeries (substJetVar δ j) = substJetVar δ (j + 1) := by
  apply PowerSeries.ext
  intro k
  unfold substJetVar
  rw [totalDerivSeries_add, map_add, map_add, coeff_totalDerivSeries, coeff_totalDerivSeries,
    PowerSeries.coeff_C, PowerSeries.coeff_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hiter :
      totalDeriv ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (PowerSeries.coeff k δ)) =
        (totalDeriv : JetPoly K → JetPoly K)^[((j + 1 : PNat) : ℕ)] (PowerSeries.coeff k δ) := by
    change totalDeriv ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (PowerSeries.coeff k δ)) =
      (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ) + 1] (PowerSeries.coeff k δ)
    rw [Function.iterate_succ_apply']
  rw [hiter]
  split_ifs with hk0
  · rw [totalDeriv_X]
  · rw [map_zero]

lemma totalDerivSeries_substJetPoly {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (P : JetPoly K) :
    totalDerivSeries (substJetPoly δ P) = substJetPoly δ (totalDeriv P) := by
  induction P using MvPolynomial.induction_on with
  | C g =>
    rw [substJetPoly_C hδ, totalDeriv_C, substJetPoly_mul hδ, substJetPoly_C hδ,
      substJetPoly_X hδ, totalDerivSeries_substCoeffSeries hδ]
  | add P Q hP hQ =>
    rw [substJetPoly_add hδ, totalDerivSeries_add, hP, hQ, map_add, substJetPoly_add hδ]
  | mul_X P j hP =>
    rw [substJetPoly_mul hδ, totalDerivSeries_mul, hP, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, substJetPoly_add hδ, substJetPoly_mul hδ, substJetPoly_mul hδ,
      substJetPoly_X hδ, totalDerivSeries_substJetVar, totalDeriv_X, substJetPoly_X hδ,
      mul_comm (substJetVar δ j) (substJetPoly δ (totalDeriv P))]

theorem totalDerivSeries_jetSubst {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (R : FormalJetSeries K) :
    totalDerivSeries (jetSubst δ R) = jetSubst δ (totalDerivSeries R) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_totalDerivSeries, coeff_jetSubst, coeff_jetSubst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_totalDerivSeries, ← totalDerivSeries_substJetPoly hδ, coeff_totalDerivSeries]

lemma iterate_totalDerivSeries_jetSubst {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (n : ℕ) (R : FormalJetSeries K) :
    (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] (jetSubst δ R) =
      jetSubst δ ((totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] R) := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      totalDerivSeries_jetSubst hδ]

lemma evolDeriv_C_C (Q : FormalJetSeries K) (g : CoeffSeries K) :
    evolDeriv Q (PowerSeries.C (MvPolynomial.C g)) =
      Q * PowerSeries.C (MvPolynomial.C (PowerSeries.derivative g)) := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, mul_comm Q, PowerSeries.coeff_C_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have hprev :
      ∑ m ∈ Finset.range k,
        evolDerivJet (PowerSeries.coeff m Q)
          (PowerSeries.coeff (k - m) (PowerSeries.C (MvPolynomial.C g))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : k - m ≠ 0 := by
      rw [Finset.mem_range] at hm
      omega
    rw [PowerSeries.coeff_C]
    simp only [hne, ↓reduceIte, map_zero]
  rw [hprev, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_C, evolDerivJet_C, mul_comm]

lemma evolDeriv_C_X (Q : FormalJetSeries K) (j : PNat) :
    evolDeriv Q (PowerSeries.C (MvPolynomial.X j)) =
      (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[(j : ℕ)] Q := by
  have hiter_coeff : ∀ (n : ℕ) (A : FormalJetSeries K) (k : ℕ),
      PowerSeries.coeff k ((totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] A) =
        (totalDeriv : JetPoly K → JetPoly K)^[n] (PowerSeries.coeff k A) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro A k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coeff_totalDerivSeries, ih]
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, hiter_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  have hprev :
      ∑ m ∈ Finset.range k,
        evolDerivJet (PowerSeries.coeff m Q)
          (PowerSeries.coeff (k - m) (PowerSeries.C (MvPolynomial.X j))) = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : k - m ≠ 0 := by
      rw [Finset.mem_range] at hm
      omega
    rw [PowerSeries.coeff_C]
    simp only [hne, ↓reduceIte, map_zero]
  rw [hprev, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_C, evolDerivJet_X]

lemma iterate_totalDerivSeries_evolDeriv (n : ℕ) (Q A : FormalJetSeries K) :
    (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] (evolDeriv Q A) =
      evolDeriv Q ((totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] A) := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, totalDerivSeries_evolDeriv]

lemma evolDeriv_substCoeffSeries {δ : FormalJetSeries K}
    (hδ : PowerSeries.coeff 0 δ = 0) (Q : FormalJetSeries K) (g : CoeffSeries K) :
    evolDeriv Q (substCoeffSeries δ g) =
      substCoeffSeries δ (PowerSeries.derivative g) * evolDeriv Q (baseFieldSeries K + δ) := by
  rw [evolDeriv_add, evolDeriv_baseFieldSeries, mul_add]
  apply PowerSeries.ext
  intro k
  have htrunc : ∀ m ≤ k + 1,
      PowerSeries.coeff m (substCoeffSeries δ g) =
        PowerSeries.coeff m
          (∑ r ∈ Finset.range (k + 1 + 1),
            PowerSeries.C (MvPolynomial.C (taylorDividedDeriv r g)) * δ ^ r) := by
    intro m hm
    rw [coeff_substCoeffSeries_eq_sum_range hδ g (N := k + 1) hm, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PowerSeries.coeff_C_mul]
  have hev_congr :
      PowerSeries.coeff k (evolDeriv Q (substCoeffSeries δ g)) =
        PowerSeries.coeff k
          (evolDeriv Q
            (∑ r ∈ Finset.range (k + 1 + 1),
              PowerSeries.C (MvPolynomial.C (taylorDividedDeriv r g)) * δ ^ r)) := by
    rw [coeff_evolDeriv, coeff_evolDeriv]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    rw [htrunc ab.2 (by omega)]
  have hev_sum : ∀ S : Finset ℕ, ∀ F : ℕ → FormalJetSeries K,
      evolDeriv Q (∑ r ∈ S, F r) = ∑ r ∈ S, evolDeriv Q (F r) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => exact evolDeriv_zero Q
    | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, evolDeriv_add, ih]
  rw [hev_congr, hev_sum, map_add, map_sum]
  have hsplit :
      (∑ r ∈ Finset.range (k + 1 + 1),
        PowerSeries.coeff k
          (evolDeriv Q (PowerSeries.C (MvPolynomial.C (taylorDividedDeriv r g)) * δ ^ r))) =
      (∑ r ∈ Finset.range (k + 1 + 1),
        PowerSeries.coeff k
          (Q * (PowerSeries.C (MvPolynomial.C (taylorDividedDeriv r (PowerSeries.derivative g))) *
            δ ^ r))) +
      (∑ r ∈ Finset.range (k + 1 + 1),
        PowerSeries.coeff k
          (PowerSeries.C (MvPolynomial.C (taylorDividedDeriv r g)) *
            evolDeriv Q (δ ^ r))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [evolDeriv_mul, evolDeriv_C_C, derivative_taylorDividedDeriv, map_add, add_comm]
    congr 2
    ring
  rw [hsplit]
  congr 1
  · rw [← map_sum, ← Finset.mul_sum, mul_comm _ Q, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    rw [coeff_substCoeffSeries_eq_sum_range hδ _ (N := k + 1) (by omega), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [PowerSeries.coeff_C_mul]
  · rw [Finset.sum_range_succ', evolDeriv_pow Q δ 0, Nat.cast_zero, zero_smul, mul_zero,
      map_zero, add_zero]
    rw [PowerSeries.coeff_mul]
    trans (∑ ij ∈ Finset.antidiagonal k,
      (∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv r (PowerSeries.derivative g)) *
          PowerSeries.coeff ij.1 (δ ^ r)) *
        PowerSeries.coeff ij.2 (evolDeriv Q δ))
    · symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evolDeriv_pow, Nat.add_sub_cancel, taylorDividedDeriv_derivative,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, PowerSeries.coeff_mul]
      have hsmul1 :
          (MvPolynomial.C (((r + 1 : ℕ) : K) • taylorDividedDeriv (r + 1) g) : JetPoly K) =
            ((r + 1 : ℕ) : K) • MvPolynomial.C (taylorDividedDeriv (r + 1) g) := by
        apply MvPolynomial.ext
        intro s
        simp [MvPolynomial.coeff_C]
      rw [Finset.smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [hsmul1, smul_mul_assoc, smul_mul_assoc, mul_assoc, ← mul_smul_comm]
    · symm
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hij_eq := Finset.mem_antidiagonal.mp hij
      rw [coeff_substCoeffSeries_eq_sum_range hδ _ (N := k) (by omega)]

lemma evolDeriv_substJetVar (Q δ : FormalJetSeries K) (j : PNat) :
    evolDeriv Q (substJetVar δ j) =
      (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[(j : ℕ)]
        (evolDeriv Q (baseFieldSeries K + δ)) := by
  have hvar : substJetVar δ j =
      PowerSeries.C (MvPolynomial.X j) +
        (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[(j : ℕ)] δ := by
    apply PowerSeries.ext
    intro k
    unfold substJetVar
    rw [map_add, map_add, PowerSeries.coeff_mk, coeff_iterate_totalDerivSeries]
  have hiter_add : ∀ (n : ℕ) (A B : FormalJetSeries K),
      (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] (A + B) =
        (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] A +
          (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] B := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro A B
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, totalDerivSeries_add]
  rw [hvar, evolDeriv_add, evolDeriv_C_X, ← iterate_totalDerivSeries_evolDeriv,
    evolDeriv_add, evolDeriv_baseFieldSeries, hiter_add]

lemma jetSubst_X_eps {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) :
    jetSubst δ PowerSeries.X = PowerSeries.X := by
  apply PowerSeries.ext
  intro k
  rw [coeff_jetSubst, PowerSeries.coeff_X]
  cases k with
  | zero =>
    simp [substJetPoly_zero hδ]
  | succ n =>
    rw [Finset.sum_range_succ', PowerSeries.coeff_X]
    have h01 : (0 : ℕ) ≠ 1 := by decide
    simp only [h01, ↓reduceIte, substJetPoly_zero hδ, map_zero, add_zero]
    rw [Finset.sum_range_succ', PowerSeries.coeff_X]
    simp only [↓reduceIte, Nat.add_sub_add_right, substJetPoly_one hδ]
    have htail :
        ∑ m ∈ Finset.range n,
          PowerSeries.coeff (n - (m + 1))
            (substJetPoly δ (PowerSeries.coeff (m + 1 + 1) PowerSeries.X)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      have hne : m + 1 + 1 ≠ 1 := by omega
      rw [PowerSeries.coeff_X]
      simp only [hne, ↓reduceIte, substJetPoly_zero hδ, map_zero]
    rw [htail, zero_add, Nat.sub_zero, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : n + 1 ≠ 1 := by omega
      simp only [hn0, hn1, ↓reduceIte]

lemma jetSubst_sum {ι : Type*} {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (S : Finset ι) (F : ι → FormalJetSeries K) :
    jetSubst δ (∑ m ∈ S, F m) = ∑ m ∈ S, jetSubst δ (F m) := by
  induction S using Finset.cons_induction with
  | empty => exact jetSubst_zero hδ
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, jetSubst_add hδ, ih]

lemma jetSubst_pow {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0)
    (A : FormalJetSeries K) (m : ℕ) :
    jetSubst δ (A ^ m) = (jetSubst δ A) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact jetSubst_one hδ
  | succ m ih => rw [pow_succ, pow_succ, jetSubst_mul hδ, ih]

lemma jetSubst_X_eps_pow {δ : FormalJetSeries K} (hδ : PowerSeries.coeff 0 δ = 0) (m : ℕ) :
    jetSubst δ (PowerSeries.X ^ m) = PowerSeries.X ^ m := by
  rw [jetSubst_pow hδ, jetSubst_X_eps hδ]

lemma evolDeriv_X_eps_mul (Q A : FormalJetSeries K) :
    evolDeriv Q (PowerSeries.X * A) = PowerSeries.X * evolDeriv Q A := by
  have hX : evolDeriv Q PowerSeries.X = 0 := by
    apply PowerSeries.ext
    intro k
    rw [coeff_evolDeriv, map_zero]
    refine Finset.sum_eq_zero fun ab _ => ?_
    by_cases hb1 : ab.2 = 1
    · rw [hb1, PowerSeries.coeff_X]
      simp only [↓reduceIte, Derivation.map_one_eq_zero]
    · rw [PowerSeries.coeff_X]
      simp only [hb1, ↓reduceIte, map_zero]
  rw [evolDeriv_mul, hX, zero_mul, add_zero]

lemma evolDeriv_X_eps_pow_mul (Q A : FormalJetSeries K) (m : ℕ) :
    evolDeriv Q (PowerSeries.X ^ m * A) = PowerSeries.X ^ m * evolDeriv Q A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, evolDeriv_X_eps_mul, ih, ← mul_assoc]

lemma coeff_trunc_sum_eq (R : FormalJetSeries K) {k n : ℕ} (hn : n ≤ k) :
    PowerSeries.coeff n
      (∑ m ∈ Finset.range (k + 1), PowerSeries.X ^ m * PowerSeries.C (PowerSeries.coeff m R)) =
    PowerSeries.coeff n R := by
  rw [map_sum]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      PowerSeries.coeff n (PowerSeries.X ^ m * PowerSeries.C (PowerSeries.coeff m R)) =
        if m = n then PowerSeries.coeff n R else 0 := by
    intro m _
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte, PowerSeries.coeff_C]
      by_cases heq : m = n
      · subst heq; simp
      · have hne : n - m ≠ 0 := by omega
        simp only [hne, heq, ↓reduceIte]
    · have hne : m ≠ n := by omega
      simp only [hmn, hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  simp only [hmem, ↓reduceIte]

lemma coeff_jetSubst_congr_right (δ R₁ R₂ : FormalJetSeries K) {k : ℕ}
    (h : ∀ m ≤ k, PowerSeries.coeff m R₁ = PowerSeries.coeff m R₂) :
    PowerSeries.coeff k (jetSubst δ R₁) = PowerSeries.coeff k (jetSubst δ R₂) := by
  rw [coeff_jetSubst, coeff_jetSubst]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

lemma coeff_evolDeriv_congr_right (Q R₁ R₂ : FormalJetSeries K) {k : ℕ}
    (h : ∀ m ≤ k, PowerSeries.coeff m R₁ = PowerSeries.coeff m R₂) :
    PowerSeries.coeff k (evolDeriv Q R₁) = PowerSeries.coeff k (evolDeriv Q R₂) := by
  rw [coeff_evolDeriv, coeff_evolDeriv]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hab_eq := Finset.mem_antidiagonal.mp hab
  rw [h ab.2 (by omega)]

theorem miuraTransformsFlow_intertwines {δ Q Q' : FormalJetSeries K}
    (hM : MiuraTransformsFlow δ Q Q') (R : FormalJetSeries K) :
    evolDeriv Q (jetSubst δ R) = jetSubst δ (evolDeriv Q' R) := by
  obtain ⟨hδ, hW⟩ := hM
  have hC : ∀ P : JetPoly K,
      evolDeriv Q (substJetPoly δ P) = jetSubst δ (evolDeriv Q' (PowerSeries.C P)) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C g =>
      rw [substJetPoly_C hδ, evolDeriv_substCoeffSeries hδ, ← hW, evolDeriv_C_C,
        jetSubst_mul hδ, jetSubst_C hδ, substJetPoly_C hδ, mul_comm]
    | add P₁ P₂ h₁ h₂ =>
      rw [substJetPoly_add hδ, evolDeriv_add, h₁, h₂, map_add, evolDeriv_add, jetSubst_add hδ]
    | mul_X P₁ j h₁ =>
      rw [substJetPoly_mul hδ, substJetPoly_X hδ, evolDeriv_mul, h₁, evolDeriv_substJetVar,
        ← hW, map_mul, evolDeriv_mul, jetSubst_add hδ, jetSubst_mul hδ, jetSubst_mul hδ,
        jetSubst_C hδ, jetSubst_C hδ, substJetPoly_X hδ, evolDeriv_C_X,
        iterate_totalDerivSeries_jetSubst hδ]
  have hev_sum : ∀ (S : Finset ℕ) (F : ℕ → FormalJetSeries K),
      evolDeriv Q (∑ m ∈ S, F m) = ∑ m ∈ S, evolDeriv Q (F m) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => exact evolDeriv_zero Q
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, evolDeriv_add, ih]
  have hev_sum' : ∀ (S : Finset ℕ) (F : ℕ → FormalJetSeries K),
      evolDeriv Q' (∑ m ∈ S, F m) = ∑ m ∈ S, evolDeriv Q' (F m) := by
    intro S F
    induction S using Finset.cons_induction with
    | empty => exact evolDeriv_zero Q'
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, evolDeriv_add, ih]
  apply PowerSeries.ext
  intro k
  let T : FormalJetSeries K :=
    ∑ m ∈ Finset.range (k + 1), PowerSeries.X ^ m * PowerSeries.C (PowerSeries.coeff m R)
  have hRT : ∀ n ≤ k, PowerSeries.coeff n R = PowerSeries.coeff n T :=
    fun n hn => (coeff_trunc_sum_eq R hn).symm
  have hLHS : PowerSeries.coeff k (evolDeriv Q (jetSubst δ R)) =
      PowerSeries.coeff k (evolDeriv Q (jetSubst δ T)) := by
    refine coeff_evolDeriv_congr_right Q _ _ fun n hn => ?_
    exact coeff_jetSubst_congr_right δ R T fun m hm => hRT m (le_trans hm hn)
  have hRHS : PowerSeries.coeff k (jetSubst δ (evolDeriv Q' R)) =
      PowerSeries.coeff k (jetSubst δ (evolDeriv Q' T)) := by
    refine coeff_jetSubst_congr_right δ _ _ fun n hn => ?_
    exact coeff_evolDeriv_congr_right Q' R T fun m hm => hRT m (le_trans hm hn)
  rw [hLHS, hRHS]
  congr 1
  dsimp only [T]
  rw [jetSubst_sum hδ, hev_sum, hev_sum', jetSubst_sum hδ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [jetSubst_mul hδ, jetSubst_X_eps_pow hδ, jetSubst_C hδ, evolDeriv_X_eps_pow_mul, hC,
    evolDeriv_X_eps_pow_mul, jetSubst_mul hδ, jetSubst_X_eps_pow hδ]

lemma taylorDividedDeriv_comp (a b : ℕ) (g : CoeffSeries K) :
    taylorDividedDeriv a (taylorDividedDeriv b g) =
      (Nat.choose (a + b) a : K) • taylorDividedDeriv (a + b) g := by
  apply PowerSeries.ext
  intro m
  simp only [coeff_taylorDividedDeriv, PowerSeries.coeff_smul, smul_eq_mul, add_assoc]
  have hnat : Nat.choose (m + a) a * Nat.choose (m + (a + b)) b =
      Nat.choose (a + b) a * Nat.choose (m + (a + b)) (a + b) := by
    have hcm := Nat.choose_mul (n := m + a + b) (k := m + a) (s := m) (by omega)
    have hsub1 : m + a + b - m = a + b := by omega
    have hsub2 : m + a - m = a := by omega
    rw [hsub1, hsub2] at hcm
    have hs1 : Nat.choose (m + a + b) (m + a) = Nat.choose (m + a + b) b := by
      have h := Nat.choose_symm_add (a := m + a) (b := b)
      simpa [add_assoc] using h
    have hs2 : Nat.choose (m + a) m = Nat.choose (m + a) a := by
      have h := Nat.choose_symm_add (a := m) (b := a)
      simpa using h
    have hs3 : Nat.choose (m + a + b) m = Nat.choose (m + a + b) (a + b) := by
      have h := Nat.choose_symm_add (a := m) (b := a + b)
      simpa [add_assoc] using h
    rw [hs1, hs2, hs3] at hcm
    rw [show m + (a + b) = m + a + b by omega]
    linarith
  have hK := congrArg (Nat.cast (R := K)) hnat
  push_cast at hK
  calc
    (Nat.choose (m + a) a : K) *
        ((Nat.choose (m + (a + b)) b : K) * PowerSeries.coeff (m + (a + b)) g)
      = ((Nat.choose (m + a) a : K) * (Nat.choose (m + (a + b)) b : K)) *
          PowerSeries.coeff (m + (a + b)) g := by ring
    _ = (Nat.choose (a + b) a : K) *
          ((Nat.choose (m + (a + b)) (a + b) : K) * PowerSeries.coeff (m + (a + b)) g) := by
        rw [hK]
        ring

lemma jetSubst_substCoeffSeries {δ₁ δ₂ : FormalJetSeries K}
    (hδ₁ : PowerSeries.coeff 0 δ₁ = 0) (hδ₂ : PowerSeries.coeff 0 δ₂ = 0)
    (g : CoeffSeries K) :
    jetSubst δ₁ (substCoeffSeries δ₂ g) =
      substCoeffSeries (δ₁ + jetSubst δ₁ δ₂) g := by
  have hδ₁₂ : PowerSeries.coeff 0 (δ₁ + jetSubst δ₁ δ₂) = 0 := by
    rw [map_add, hδ₁, coeff_zero_jetSubst hδ₁, hδ₂, add_zero]
  have hδ₂' : PowerSeries.coeff 0 (jetSubst δ₁ δ₂) = 0 := by
    rw [coeff_zero_jetSubst hδ₁, hδ₂]
  apply PowerSeries.ext
  intro k
  have htrunc : ∀ m ≤ k,
      PowerSeries.coeff m (substCoeffSeries δ₂ g) =
        PowerSeries.coeff m
          (∑ b ∈ Finset.range (k + 1),
            PowerSeries.C (MvPolynomial.C (taylorDividedDeriv b g)) * δ₂ ^ b) := by
    intro m hm
    rw [coeff_substCoeffSeries_eq_sum_range hδ₂ g hm, map_sum]
    refine Finset.sum_congr rfl fun b _ => by rw [PowerSeries.coeff_C_mul]
  rw [coeff_jetSubst_congr_right δ₁ _ _ htrunc]
  have hhom :
      jetSubst δ₁
        (∑ b ∈ Finset.range (k + 1),
          PowerSeries.C (MvPolynomial.C (taylorDividedDeriv b g)) * δ₂ ^ b) =
      ∑ b ∈ Finset.range (k + 1),
        substCoeffSeries δ₁ (taylorDividedDeriv b g) * (jetSubst δ₁ δ₂) ^ b := by
    rw [jetSubst_sum hδ₁]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [jetSubst_mul hδ₁, jetSubst_pow hδ₁, jetSubst_C hδ₁, substJetPoly_C hδ₁]
  rw [hhom, map_sum]
  have hexp :
      (∑ b ∈ Finset.range (k + 1),
        PowerSeries.coeff k
          (substCoeffSeries δ₁ (taylorDividedDeriv b g) * (jetSubst δ₁ δ₂) ^ b)) =
      ∑ ab ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
          (fun ab => ab.1 + ab.2 ≤ k),
        MvPolynomial.C (taylorDividedDeriv ab.1 (taylorDividedDeriv ab.2 g)) *
          PowerSeries.coeff k (δ₁ ^ ab.1 * (jetSubst δ₁ δ₂) ^ ab.2) := by
    trans (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      MvPolynomial.C (taylorDividedDeriv a (taylorDividedDeriv b g)) *
        PowerSeries.coeff k (δ₁ ^ a * (jetSubst δ₁ δ₂) ^ b))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [PowerSeries.coeff_mul]
      trans (∑ ij ∈ Finset.antidiagonal k,
        (∑ a ∈ Finset.range (k + 1),
          MvPolynomial.C (taylorDividedDeriv a (taylorDividedDeriv b g)) *
            PowerSeries.coeff ij.1 (δ₁ ^ a)) *
          PowerSeries.coeff ij.2 ((jetSubst δ₁ δ₂) ^ b))
      · refine Finset.sum_congr rfl fun ij hij => ?_
        have hij_eq := Finset.mem_antidiagonal.mp hij
        rw [coeff_substCoeffSeries_eq_sum_range hδ₁ _ (N := k) (by omega)]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PowerSeries.coeff_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ij _ => by ring
    · rw [← Finset.sum_product', Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ => ?_
      split_ifs with hle
      · rfl
      · have hzero : PowerSeries.coeff k (δ₁ ^ ab.1 * (jetSubst δ₁ δ₂) ^ ab.2) = 0 := by
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun ij hij => ?_
          have hij_eq := Finset.mem_antidiagonal.mp hij
          by_cases ha : ij.1 < ab.1
          · rw [coeff_pow_eq_zero_of_lt hδ₁ ha, zero_mul]
          · have hb : ij.2 < ab.2 := by omega
            rw [coeff_pow_eq_zero_of_lt hδ₂' hb, mul_zero]
        rw [hzero, mul_zero]
  rw [hexp, coeff_substCoeffSeries_eq_sum_range hδ₁₂ g (le_refl k)]
  have hRHS :
      (∑ r ∈ Finset.range (k + 1),
        MvPolynomial.C (taylorDividedDeriv r g) *
          PowerSeries.coeff k ((δ₁ + jetSubst δ₁ δ₂) ^ r)) =
      ∑ r ∈ Finset.range (k + 1),
        ∑ ab ∈ Finset.antidiagonal r,
          MvPolynomial.C (taylorDividedDeriv ab.1 (taylorDividedDeriv ab.2 g)) *
            PowerSeries.coeff k (δ₁ ^ ab.1 * (jetSubst δ₁ δ₂) ^ ab.2) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_pow', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq : ab.1 + ab.2 = r := Finset.mem_antidiagonal.mp hab
    rw [taylorDividedDeriv_comp, ← hab_eq]
    have hnsmul :
        PowerSeries.coeff k
          ((ab.1 + ab.2).choose ab.1 • (δ₁ ^ ab.1 * (jetSubst δ₁ δ₂) ^ ab.2)) =
        (((ab.1 + ab.2).choose ab.1 : ℕ) : K) •
          PowerSeries.coeff k (δ₁ ^ ab.1 * (jetSubst δ₁ δ₂) ^ ab.2) := by
      rw [← Nat.cast_smul_eq_nsmul K, PowerSeries.coeff_smul]
    have hCsmul :
        (MvPolynomial.C (((Nat.choose (ab.1 + ab.2) ab.1 : K) •
          taylorDividedDeriv (ab.1 + ab.2) g)) : JetPoly K) =
        ((Nat.choose (ab.1 + ab.2) ab.1 : K) •
          MvPolynomial.C (taylorDividedDeriv (ab.1 + ab.2) g)) := by
      apply MvPolynomial.ext
      intro s
      simp [MvPolynomial.coeff_C]
    rw [hnsmul, hCsmul, mul_smul_comm, smul_mul_assoc]
  rw [hRHS, Finset.sum_sigma']
  refine Finset.sum_bij (fun ab _ => ⟨ab.1 + ab.2, ab⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    dsimp only at hab ⊢
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma,
      Finset.mem_antidiagonal, and_true] at hab ⊢
    omega
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2
  · rintro ⟨r, ⟨a, b⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · apply Sigma.ext
      · dsimp; omega
      · rfl
  · rintro ⟨a, b⟩ _
    rfl

lemma jetSubst_substJetPoly {δ₁ δ₂ : FormalJetSeries K}
    (hδ₁ : PowerSeries.coeff 0 δ₁ = 0) (hδ₂ : PowerSeries.coeff 0 δ₂ = 0)
    (P : JetPoly K) :
    jetSubst δ₁ (substJetPoly δ₂ P) = substJetPoly (δ₁ + jetSubst δ₁ δ₂) P := by
  have hδ₁₂ : PowerSeries.coeff 0 (δ₁ + jetSubst δ₁ δ₂) = 0 := by
    rw [map_add, hδ₁, coeff_zero_jetSubst hδ₁, hδ₂, add_zero]
  have hvar : ∀ j : PNat,
      jetSubst δ₁ (substJetVar δ₂ j) = substJetVar (δ₁ + jetSubst δ₁ δ₂) j := by
    intro j
    have hv : ∀ δ : FormalJetSeries K,
        substJetVar δ j =
          PowerSeries.C (MvPolynomial.X j) +
            (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[(j : ℕ)] δ := by
      intro δ
      apply PowerSeries.ext
      intro k
      unfold substJetVar
      rw [map_add, map_add, PowerSeries.coeff_mk, coeff_iterate_totalDerivSeries]
    have hiter_add : ∀ (n : ℕ) (A B : FormalJetSeries K),
        (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] (A + B) =
          (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] A +
            (totalDerivSeries : FormalJetSeries K → FormalJetSeries K)^[n] B := by
      intro n
      induction n with
      | zero => intros; rfl
      | succ n ih =>
        intro A B
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, totalDerivSeries_add]
    rw [hv δ₂, jetSubst_add hδ₁, jetSubst_C hδ₁, substJetPoly_X hδ₁,
      ← iterate_totalDerivSeries_jetSubst hδ₁, hv δ₁, hv (δ₁ + jetSubst δ₁ δ₂),
      hiter_add, add_assoc]
  induction P using MvPolynomial.induction_on with
  | C g =>
    rw [substJetPoly_C hδ₂, substJetPoly_C hδ₁₂]
    exact jetSubst_substCoeffSeries hδ₁ hδ₂ g
  | add P₁ P₂ h₁ h₂ =>
    rw [substJetPoly_add hδ₂, jetSubst_add hδ₁, h₁, h₂, substJetPoly_add hδ₁₂]
  | mul_X P₁ j h₁ =>
    rw [substJetPoly_mul hδ₂, substJetPoly_X hδ₂, jetSubst_mul hδ₁, h₁, hvar,
      substJetPoly_mul hδ₁₂, substJetPoly_X hδ₁₂]

theorem jetSubst_jetSubst {δ₁ δ₂ : FormalJetSeries K}
    (hδ₁ : PowerSeries.coeff 0 δ₁ = 0) (hδ₂ : PowerSeries.coeff 0 δ₂ = 0)
    (R : FormalJetSeries K) :
    jetSubst δ₁ (jetSubst δ₂ R) = jetSubst (δ₁ + jetSubst δ₁ δ₂) R := by
  apply PowerSeries.ext
  intro k
  rw [coeff_jetSubst, coeff_jetSubst]
  have hLHS :
      (∑ n ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - n) (substJetPoly δ₁ (PowerSeries.coeff n (jetSubst δ₂ R)))) =
      ∑ n ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff (k - n)
            (substJetPoly δ₁ (PowerSeries.coeff (n - m) (substJetPoly δ₂ (PowerSeries.coeff m R)))) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_jetSubst, substJetPoly_eq_hom hδ₁, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => by rw [← substJetPoly_eq_hom hδ₁]
  have hRHS :
      (∑ m ∈ Finset.range (k + 1),
        PowerSeries.coeff (k - m) (substJetPoly (δ₁ + jetSubst δ₁ δ₂) (PowerSeries.coeff m R))) =
      ∑ m ∈ Finset.range (k + 1),
        ∑ p ∈ Finset.range (k - m + 1),
          PowerSeries.coeff (k - m - p)
            (substJetPoly δ₁ (PowerSeries.coeff p (substJetPoly δ₂ (PowerSeries.coeff m R)))) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← jetSubst_substJetPoly hδ₁ hδ₂, coeff_jetSubst]
  rw [hLHS, hRHS, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hx
    dsimp only at hx ⊢
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨n₁, m₁⟩ hx₁ ⟨n₂, m₂⟩ hx₂ h
    dsimp only at hx₁ hx₂ h
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.injEq] at hx₁ hx₂ h
    obtain ⟨hm, h2⟩ := h
    subst hm
    have hp : n₁ - m₁ = n₂ - m₁ := eq_of_heq h2
    apply Sigma.ext
    · dsimp; omega
    · rfl
  · rintro ⟨m, p⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    refine ⟨⟨m + p, m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · apply Sigma.ext
      · rfl
      · exact heq_of_eq (by dsimp; omega)
  · rintro ⟨n, m⟩ hx
    dsimp only at hx ⊢
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    rw [show k - m - (n - m) = k - n by omega]

lemma miuraTransformsFlow_refl (Q : FormalJetSeries K) :
    MiuraTransformsFlow (0 : FormalJetSeries K) Q Q := by
  refine ⟨map_zero _, ?_⟩
  rw [jetSubst_zero_disp, add_zero, evolDeriv_baseFieldSeries]

lemma miuraTransformsFlow_comp {δ₁ δ₂ Q₁ Q₂ Q₃ : FormalJetSeries K}
    (h₁ : MiuraTransformsFlow δ₁ Q₁ Q₂) (h₂ : MiuraTransformsFlow δ₂ Q₂ Q₃) :
    MiuraTransformsFlow (δ₁ + jetSubst δ₁ δ₂) Q₁ Q₃ := by
  obtain ⟨hδ₁, hW₁⟩ := h₁
  obtain ⟨hδ₂, hW₂⟩ := h₂
  refine ⟨?_, ?_⟩
  · rw [map_add, hδ₁, coeff_zero_jetSubst hδ₁, hδ₂, add_zero]
  · rw [← jetSubst_jetSubst hδ₁ hδ₂, hW₂, ← miuraTransformsFlow_intertwines ⟨hδ₁, hW₁⟩,
      jetSubst_add hδ₁, jetSubst_baseFieldSeries hδ₁, add_assoc]

def invMiuraCoeff {K : Type*} [CommRing K] (f : FormalJetSeries K) : ℕ → JetPoly K :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
    if _hk : k = 0 then 0
    else
      - PowerSeries.coeff k f -
        ∑ m ∈ Finset.attach (Finset.range k),
          PowerSeries.coeff (k - m.1)
            (substJetPoly (totalDerivSeries f) (rec m.1 (Finset.mem_range.mp m.2)))

lemma invMiuraCoeff_zero (f : FormalJetSeries K) :
    invMiuraCoeff f 0 = 0 := by
  unfold invMiuraCoeff
  rw [WellFounded.fix_eq]
  simp

lemma invMiuraCoeff_pos (f : FormalJetSeries K) {k : ℕ} (hk : 0 < k) :
    invMiuraCoeff f k =
      - PowerSeries.coeff k f -
        ∑ m ∈ Finset.range k,
          PowerSeries.coeff (k - m)
            (substJetPoly (totalDerivSeries f) (invMiuraCoeff f m)) := by
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  unfold invMiuraCoeff
  conv_lhs => rw [WellFounded.fix_eq]
  simp only [hk0, ↓reduceDIte]
  congr 1
  rw [← Finset.sum_attach (Finset.range k)]

lemma exists_conservation_miura_inverse {f : FormalJetSeries K}
    (hf : IsHomogeneousDeg (-1) f) :
    ∃ g : FormalJetSeries K,
      IsHomogeneousDeg (-1) g ∧
      jetSubst (totalDerivSeries f) g = -f ∧
      totalDerivSeries f + jetSubst (totalDerivSeries f) (totalDerivSeries g) = 0 := by
  obtain ⟨hf0, hfw⟩ := isHomogeneousDeg_neg_one_iff.mp hf
  let δ := totalDerivSeries f
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by
    simp [δ, coeff_totalDerivSeries, hf0]
  have hδdeg : IsHomogeneousDeg 0 δ := by
    have h := isHomogeneousDeg_totalDerivSeries hf
    simpa using h
  let g : FormalJetSeries K := PowerSeries.mk (invMiuraCoeff f)
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    simp [g, invMiuraCoeff_zero]
  have hgw : ∀ n : ℕ, IsHomogeneousWeight n (PowerSeries.coeff (n + 1) g) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      simp only [g, PowerSeries.coeff_mk]
      rw [invMiuraCoeff_pos f (Nat.succ_pos n)]
      refine isHomogeneousWeight_sub ?_ ?_
      · intro s hs
        rw [jet_support_neg] at hs
        exact hfw n s hs
      · intro s hs
        obtain ⟨m, hm_range, hms⟩ := support_sum_subset hs
        have hm_lt : m < n + 1 := Finset.mem_range.mp hm_range
        cases m with
        | zero =>
          rw [invMiuraCoeff_zero, substJetPoly_zero hδ0, map_zero] at hms
          simp at hms
        | succ r =>
          have hr_lt : r < n := by omega
          have hrw : IsHomogeneousWeight r (invMiuraCoeff f (r + 1)) := by
            simpa [g] using ih r hr_lt
          have hsub := isHomogeneousDeg_substJetPoly hδ0 hδdeg hrw (n + 1 - (r + 1)) s hms
          omega
  have hg_deg : IsHomogeneousDeg (-1) g :=
    isHomogeneousDeg_neg_one_iff.mpr ⟨hg0, hgw⟩
  have hjet : jetSubst δ g = -f := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero =>
      rw [coeff_zero_jetSubst hδ0, hg0, map_neg, hf0, neg_zero]
    | succ n =>
      rw [coeff_jetSubst, Finset.sum_range_succ, Nat.sub_self, coeff_zero_substJetPoly hδ0]
      simp only [g, PowerSeries.coeff_mk, map_neg]
      rw [invMiuraCoeff_pos f (Nat.succ_pos n)]
      abel
  refine ⟨g, hg_deg, hjet, ?_⟩
  rw [← totalDerivSeries_jetSubst hδ0, hjet, totalDerivSeries_neg, add_neg_cancel]

lemma miuraTransformsFlow_symm_of_totalDerivSeries {f Q Q' : FormalJetSeries K}
    (hf : IsHomogeneousDeg (-1) f)
    (hM : MiuraTransformsFlow (totalDerivSeries f) Q Q') :
    ∃ g : FormalJetSeries K,
      IsHomogeneousDeg (-1) g ∧
      MiuraTransformsFlow (totalDerivSeries g) Q' Q := by
  obtain ⟨g, hg_deg, _, hinv⟩ := exists_conservation_miura_inverse hf
  let δ := totalDerivSeries f
  let δ' := totalDerivSeries g
  have hδ0 : PowerSeries.coeff 0 δ = 0 := hM.1
  have hδ'0 : PowerSeries.coeff 0 δ' = 0 := by
    obtain ⟨hg0, _⟩ := isHomogeneousDeg_neg_one_iff.mp hg_deg
    simp [δ', coeff_totalDerivSeries, hg0]
  refine ⟨g, hg_deg, hδ'0, ?_⟩
  apply jetSubst_injective hδ0
  rw [jetSubst_jetSubst hδ0 hδ'0, show δ + jetSubst δ δ' = 0 from hinv, jetSubst_zero_disp]
  rw [← miuraTransformsFlow_intertwines hM, jetSubst_add hδ0, jetSubst_baseFieldSeries hδ0,
    add_assoc, show δ + jetSubst δ δ' = 0 from hinv, add_zero, evolDeriv_baseFieldSeries]

theorem conservationMiuraEquivalent_refl (P : FormalJetSeries K) :
    ConservationMiuraEquivalent P P := by
  refine ⟨0, ?_, ?_⟩
  · rw [isHomogeneousDeg_neg_one_iff]
    exact ⟨map_zero _, fun k => by rw [map_zero]; exact isHomogeneousWeight_zero k⟩
  · rw [totalDerivSeries_zero]
    exact miuraTransformsFlow_refl _

theorem conservationMiuraEquivalent_symm {P Q : FormalJetSeries K}
    (h : ConservationMiuraEquivalent P Q) :
    ConservationMiuraEquivalent Q P := by
  obtain ⟨f, hf, hM⟩ := h
  obtain ⟨g, hg, hM'⟩ := miuraTransformsFlow_symm_of_totalDerivSeries hf hM
  exact ⟨g, hg, hM'⟩

theorem conservationMiuraEquivalent_trans {P Q R : FormalJetSeries K}
    (h₁ : ConservationMiuraEquivalent P Q) (h₂ : ConservationMiuraEquivalent Q R) :
    ConservationMiuraEquivalent P R := by
  obtain ⟨f₁, hf₁, hM₁⟩ := h₁
  obtain ⟨f₂, hf₂, hM₂⟩ := h₂
  let δ₁ := totalDerivSeries f₁
  have hδ₁0 : PowerSeries.coeff 0 δ₁ = 0 := hM₁.1
  have hδ₁deg : IsHomogeneousDeg 0 δ₁ := by
    have h := isHomogeneousDeg_totalDerivSeries hf₁
    simpa using h
  refine ⟨f₁ + jetSubst δ₁ f₂, ?_, ?_⟩
  · intro k s hs
    rw [map_add] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
    · exact hf₁ k s hs1
    · exact isHomogeneousDeg_jetSubst hδ₁0 hδ₁deg hf₂ k s hs2
  · rw [totalDerivSeries_add, totalDerivSeries_jetSubst hδ₁0]
    exact miuraTransformsFlow_comp hM₁ hM₂

theorem hierarchyConservationMiuraEquivalent_refl (P : ℕ → FormalJetSeries K) :
    HierarchyConservationMiuraEquivalent P P := by
  refine ⟨0, ?_, fun d => ?_⟩
  · rw [isHomogeneousDeg_neg_one_iff]
    exact ⟨map_zero _, fun k => by rw [map_zero]; exact isHomogeneousWeight_zero k⟩
  · rw [totalDerivSeries_zero]
    exact miuraTransformsFlow_refl _

theorem hierarchyConservationMiuraEquivalent_symm {P Q : ℕ → FormalJetSeries K}
    (h : HierarchyConservationMiuraEquivalent P Q) :
    HierarchyConservationMiuraEquivalent Q P := by
  obtain ⟨f, hf, hM⟩ := h
  obtain ⟨g, hg, hinv, hsum0⟩ := exists_conservation_miura_inverse hf
  let δ := totalDerivSeries f
  let δ' := totalDerivSeries g
  have hδ0 : PowerSeries.coeff 0 δ = 0 := (hM 0).1
  have hδ'0 : PowerSeries.coeff 0 δ' = 0 := by
    obtain ⟨hg0, _⟩ := isHomogeneousDeg_neg_one_iff.mp hg
    simp [δ', coeff_totalDerivSeries, hg0]
  refine ⟨g, hg, fun d => ⟨hδ'0, ?_⟩⟩
  apply jetSubst_injective hδ0
  rw [jetSubst_jetSubst hδ0 hδ'0, show δ + jetSubst δ δ' = 0 from hsum0, jetSubst_zero_disp]
  rw [← miuraTransformsFlow_intertwines (hM d), jetSubst_add hδ0, jetSubst_baseFieldSeries hδ0,
    add_assoc, show δ + jetSubst δ δ' = 0 from hsum0, add_zero, evolDeriv_baseFieldSeries]

theorem hierarchyConservationMiuraEquivalent_trans {P Q R : ℕ → FormalJetSeries K}
    (h₁ : HierarchyConservationMiuraEquivalent P Q)
    (h₂ : HierarchyConservationMiuraEquivalent Q R) :
    HierarchyConservationMiuraEquivalent P R := by
  obtain ⟨f₁, hf₁, hM₁⟩ := h₁
  obtain ⟨f₂, hf₂, hM₂⟩ := h₂
  let δ₁ := totalDerivSeries f₁
  have hδ₁0 : PowerSeries.coeff 0 δ₁ = 0 := (hM₁ 0).1
  have hδ₁deg : IsHomogeneousDeg 0 δ₁ := by
    have h := isHomogeneousDeg_totalDerivSeries hf₁
    simpa using h
  refine ⟨f₁ + jetSubst δ₁ f₂, ?_, fun d => ?_⟩
  · intro k s hs
    rw [map_add] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
    · exact hf₁ k s hs1
    · exact isHomogeneousDeg_jetSubst hδ₁0 hδ₁deg hf₂ k s hs2
  · rw [totalDerivSeries_add, totalDerivSeries_jetSubst hδ₁0]
    exact miuraTransformsFlow_comp (hM₁ d) (hM₂ d)

lemma miuraTransformsFlow_commute_iff {δ Q₁ Q₂ Q'₁ Q'₂ : FormalJetSeries K}
    (h₁ : MiuraTransformsFlow δ Q₁ Q'₁) (h₂ : MiuraTransformsFlow δ Q₂ Q'₂) :
    FlowsCommute Q₁ Q₂ ↔ FlowsCommute Q'₁ Q'₂ := by
  have hδ : PowerSeries.coeff 0 δ = 0 := h₁.1
  rw [flowsCommute_iff_evolDeriv_eq, flowsCommute_iff_evolDeriv_eq]
  constructor
  · intro h
    apply jetSubst_injective hδ
    rw [← miuraTransformsFlow_intertwines h₁, ← miuraTransformsFlow_intertwines h₂,
      h₂.2, h₁.2]
    exact (flowsCommute_iff_evolDeriv_eq.mpr h) (baseFieldSeries K + δ)
  · intro h
    have hcomm' : FlowsCommute Q'₁ Q'₂ := flowsCommute_iff_evolDeriv_eq.mpr h
    have hbase : ∀ R : FormalJetSeries K,
        evolDeriv Q₁ (evolDeriv Q₂ (jetSubst δ R)) =
          evolDeriv Q₂ (evolDeriv Q₁ (jetSubst δ R)) := by
      intro R
      rw [miuraTransformsFlow_intertwines h₂, miuraTransformsFlow_intertwines h₁,
        miuraTransformsFlow_intertwines h₁, miuraTransformsFlow_intertwines h₂, hcomm' R]
    conv_lhs => rw [← evolDeriv_baseFieldSeries Q₂]
    conv_rhs => rw [← evolDeriv_baseFieldSeries Q₁]
    suffices hsurj : ∃ R : FormalJetSeries K, jetSubst δ R = baseFieldSeries K by
      obtain ⟨R, hR⟩ := hsurj
      have hb := hbase R
      rwa [hR] at hb
    let recCoeff : ℕ → JetPoly K :=
      WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
        PowerSeries.coeff k (baseFieldSeries K) -
          ∑ m ∈ Finset.attach (Finset.range k),
            PowerSeries.coeff (k - m.1)
              (substJetPoly δ (rec m.1 (Finset.mem_range.mp m.2)))
    refine ⟨PowerSeries.mk recCoeff, ?_⟩
    apply PowerSeries.ext
    intro k
    rw [coeff_jetSubst, Finset.sum_range_succ, Nat.sub_self, coeff_zero_substJetPoly hδ]
    simp only [PowerSeries.coeff_mk]
    have hfix : recCoeff k =
        PowerSeries.coeff k (baseFieldSeries K) -
          ∑ m ∈ Finset.range k,
            PowerSeries.coeff (k - m) (substJetPoly δ (recCoeff m)) := by
      dsimp only [recCoeff]
      conv_lhs => rw [WellFounded.fix_eq]
      congr 1
      rw [← Finset.sum_attach (Finset.range k)]
    rw [hfix]
    abel

theorem miuraTransformsFlow_totalDerivSeries_iff
    {L : Type*} [CommRing L] [NoZeroDivisors L] [CharZero L]
    {P Q f : FormalJetSeries L}
    (hP : IsHomogeneousDeg 0 P) (hQ : IsHomogeneousDeg 0 Q)
    (hPQ0 : PowerSeries.coeff 0 P = PowerSeries.coeff 0 Q)
    (hf : IsHomogeneousDeg (-1) f) :
    MiuraTransformsFlow (totalDerivSeries f) (totalDerivSeries P) (totalDerivSeries Q) ↔
      jetSubst (totalDerivSeries f) Q = P + evolDeriv (totalDerivSeries P) f := by
  let δ := totalDerivSeries f
  obtain ⟨hf0, _⟩ := isHomogeneousDeg_neg_one_iff.mp hf
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by
    simp [δ, coeff_totalDerivSeries, hf0]
  have hδdeg : IsHomogeneousDeg 0 δ := by
    have h := isHomogeneousDeg_totalDerivSeries hf
    simpa using h
  constructor
  · rintro ⟨_, hW⟩
    let D := jetSubst δ Q - (P + evolDeriv (totalDerivSeries P) f)
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have htdD : totalDerivSeries D = 0 := by
      simp only [D, δ, totalDerivSeries_sub, totalDerivSeries_add, totalDerivSeries_jetSubst hδ0,
        totalDerivSeries_evolDeriv, hW, evolDeriv_add, evolDeriv_baseFieldSeries, sub_self]
    apply PowerSeries.ext
    intro k
    rw [map_zero]
    cases k with
    | zero =>
      simp only [D, map_sub, map_add, coeff_zero_jetSubst hδ0, hPQ0]
      have hev0 : PowerSeries.coeff 0 (evolDeriv (totalDerivSeries P) f) = 0 := by
        rw [coeff_evolDeriv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_one, Nat.sub_zero, hf0, map_zero]
      rw [hev0, add_zero, sub_self]
    | succ m =>
      apply totalDeriv_eq_zero_of_constantCoeff_eq_zero
      · by_contra hne
        have hmem : (0 : PNat →₀ ℕ) ∈ (PowerSeries.coeff (m + 1) D).support :=
          MvPolynomial.mem_support_iff.mpr hne
        simp only [D, map_sub, map_add] at hmem
        rcases Finset.mem_union.mp (jet_support_sub hmem) with hs1 | hs2
        · have hw := isHomogeneousDeg_jetSubst hδ0 hδdeg hQ (m + 1) 0 hs1
          rw [diffWeight_zero] at hw
          omega
        · rcases Finset.mem_union.mp (MvPolynomial.support_add hs2) with hs3 | hs4
          · have hw := hP (m + 1) 0 hs3
            rw [diffWeight_zero] at hw
            omega
          · have hPtd : IsHomogeneousDeg 1 (totalDerivSeries P) := by
              simpa using isHomogeneousDeg_totalDerivSeries hP
            have hw := isHomogeneousDeg_evolDeriv hPtd hf (m + 1) 0 hs4
            rw [diffWeight_zero] at hw
            omega
      · have hk := congrArg (PowerSeries.coeff (m + 1)) htdD
        simpa [coeff_totalDerivSeries] using hk
  · intro hcur
    refine ⟨hδ0, ?_⟩
    rw [← totalDerivSeries_jetSubst hδ0, hcur, totalDerivSeries_add,
      totalDerivSeries_evolDeriv, evolDeriv_add, evolDeriv_baseFieldSeries]

end ChainRulesAndGroup

section QuasilinearInvariance

variable {K : Type*} [CommRing K]

def IsNonlinearJet (P : JetPoly K) : Prop :=
  ∀ s ∈ P.support, 2 ≤ derivLength s

lemma isNonlinearJet_zero : IsNonlinearJet (0 : JetPoly K) := by
  intro s hs
  simp at hs

lemma isNonlinearJet_add {P Q : JetPoly K}
    (hP : IsNonlinearJet P) (hQ : IsNonlinearJet Q) :
    IsNonlinearJet (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsP | hsQ
  · exact hP s hsP
  · exact hQ s hsQ

lemma isNonlinearJet_neg {P : JetPoly K} (hP : IsNonlinearJet P) :
    IsNonlinearJet (-P) := by
  intro s hs
  rw [jet_support_neg] at hs
  exact hP s hs

lemma isNonlinearJet_sub {P Q : JetPoly K}
    (hP : IsNonlinearJet P) (hQ : IsNonlinearJet Q) :
    IsNonlinearJet (P - Q) := by
  rw [sub_eq_add_neg]
  exact isNonlinearJet_add hP (isNonlinearJet_neg hQ)

lemma isNonlinearJet_sum {ι : Type*} (S : Finset ι) (F : ι → JetPoly K)
    (hF : ∀ i ∈ S, IsNonlinearJet (F i)) :
    IsNonlinearJet (∑ i ∈ S, F i) := by
  induction S using Finset.cons_induction with
  | empty => exact isNonlinearJet_zero
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact isNonlinearJet_add (hF a (Finset.mem_cons_self a s))
      (ih fun i hi => hF i (Finset.mem_cons_of_mem hi))

lemma isNonlinearJet_mul_left (R : JetPoly K) {P : JetPoly K}
    (hP : IsNonlinearJet P) :
    IsNonlinearJet (R * P) := by
  intro s hs
  obtain ⟨u, v, _, hv, rfl⟩ := support_mul_subset hs
  have hv2 := hP v hv
  rw [derivLength_add]
  omega

lemma isNonlinearJet_mul_right {P : JetPoly K}
    (hP : IsNonlinearJet P) (R : JetPoly K) :
    IsNonlinearJet (P * R) := by
  rw [mul_comm]
  exact isNonlinearJet_mul_left R hP

lemma derivLength_pos_of_ne_zero {s : PNat →₀ ℕ} (hs : s ≠ 0) :
    1 ≤ derivLength s := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hs
  have hle : s j ≤ derivLength s :=
    Finset.single_le_sum (f := fun i : PNat => s i) (fun _ _ => Nat.zero_le _) hj
  have hpos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  omega

lemma isNonlinearJet_mul_of_constantCoeff_eq_zero {A B : JetPoly K}
    (hA : MvPolynomial.constantCoeff A = 0) (hB : MvPolynomial.constantCoeff B = 0) :
    IsNonlinearJet (A * B) := by
  intro s hs
  obtain ⟨u, v, hu, hv, rfl⟩ := support_mul_subset hs
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hu) hA
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hv) hB
  have h1 := derivLength_pos_of_ne_zero hu0
  have h2 := derivLength_pos_of_ne_zero hv0
  rw [derivLength_add]
  omega

lemma coeff_single_of_isNonlinearJet {P : JetPoly K}
    (hP : IsNonlinearJet P) (j : PNat) :
    P.coeff (Finsupp.single j 1) = 0 := by
  by_contra hne
  have hmem : Finsupp.single j 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have h2 := hP _ hmem
  rw [derivLength_single] at h2
  omega

lemma constantCoeff_of_isNonlinearJet {P : JetPoly K}
    (hP : IsNonlinearJet P) :
    MvPolynomial.constantCoeff P = 0 := by
  change P.coeff 0 = 0
  by_contra hne
  have hmem : (0 : PNat →₀ ℕ) ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have h2 := hP _ hmem
  rw [derivLength_zero] at h2
  omega

lemma constantCoeff_iterate_totalDeriv {n : ℕ} (hn : 1 ≤ n) (P : JetPoly K) :
    MvPolynomial.constantCoeff ((totalDeriv : JetPoly K → JetPoly K)^[n] P) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact constantCoeff_totalDeriv _

lemma isNonlinearJet_totalDeriv {P : JetPoly K} (hP : IsNonlinearJet P) :
    IsNonlinearJet (totalDeriv P) := by
  have heq : totalDeriv P =
      MvPolynomial.X 1 * uDeriv K P +
        ∑ i ∈ P.vars,
          ((totalDeriv : JetPoly K → JetPoly K)^[(i : ℕ)] (MvPolynomial.X 1)) *
            MvPolynomial.pderiv i P := by
    conv_lhs => rw [← evolDerivJet_X_one]
    exact evolDerivJet_eq_sum_pderiv _ _
  rw [heq]
  refine isNonlinearJet_add ?_ (isNonlinearJet_sum _ _ fun i _ => ?_)
  · intro s hs
    obtain ⟨u, v, _, hv, rfl⟩ := support_mul_subset hs
    have hvP : v ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hv ⊢
      intro h0
      rw [coeff_uDeriv, h0, map_zero] at hv
      exact hv rfl
    have hv2 := hP v hvP
    rw [derivLength_add]
    omega
  · rw [iterate_totalDeriv_X]
    intro s hs
    obtain ⟨u, v, hu, hv, rfl⟩ := support_mul_subset hs
    have hu1 : 1 ≤ derivLength u := by
      refine derivLength_pos_of_ne_zero ?_
      rintro rfl
      exact (MvPolynomial.mem_support_iff.mp hu) (MvPolynomial.coeff_zero_X _)
    have hvP : v + Finsupp.single i 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff] at hv ⊢
      intro h0
      rw [MvPolynomial.coeff_pderiv, h0, zero_mul] at hv
      exact hv rfl
    have hv2 := hP _ hvP
    rw [derivLength_add, derivLength_single] at hv2
    rw [derivLength_add]
    omega

lemma isNonlinearJet_iterate_totalDeriv (n : ℕ) {P : JetPoly K}
    (hP : IsNonlinearJet P) :
    IsNonlinearJet ((totalDeriv : JetPoly K → JetPoly K)^[n] P) := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isNonlinearJet_totalDeriv ih

lemma isNonlinearJet_evolDerivJet {Q : JetPoly K} (hQ : IsNonlinearJet Q)
    (B : JetPoly K) :
    IsNonlinearJet (evolDerivJet Q B) := by
  rw [evolDerivJet_eq_sum_pderiv]
  refine isNonlinearJet_add (isNonlinearJet_mul_right hQ _)
    (isNonlinearJet_sum _ _ fun i _ =>
      isNonlinearJet_mul_right (isNonlinearJet_iterate_totalDeriv _ hQ) _)

def pnatAddNat (m : PNat) (i : ℕ) : PNat :=
  ⟨(m : ℕ) + i, Nat.add_pos_left m.pos i⟩

lemma pnatAddNat_zero (m : PNat) : pnatAddNat m 0 = m := by
  apply PNat.eq
  change (m : ℕ) + 0 = (m : ℕ)
  omega

lemma pnatAddNat_succ (m : PNat) (i : ℕ) :
    pnatAddNat m (i + 1) = pnatAddNat m i + 1 := by
  apply PNat.eq
  change (m : ℕ) + (i + 1) = (m : ℕ) + i + 1
  omega

lemma isNonlinearJet_iterate_totalDeriv_sub_linear (m : PNat) (B : JetPoly K) :
    IsNonlinearJet
      ((totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ)] B -
        (MvPolynomial.X m * uDeriv K B +
          ∑ i ∈ B.vars, MvPolynomial.X (m + i) * MvPolynomial.pderiv i B)) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (m : ℕ) = r + 1 := ⟨(m : ℕ) - 1, by have := m.pos; omega⟩
  have hm_eq : m = pnatAddNat 1 r := by
    apply PNat.eq
    change (m : ℕ) = 1 + r
    omega
  rw [hm_eq]
  clear hm_eq hr m
  induction r with
  | zero =>
    rw [pnatAddNat_zero]
    change IsNonlinearJet
      (totalDeriv B -
        (MvPolynomial.X 1 * uDeriv K B +
          ∑ i ∈ B.vars, MvPolynomial.X (1 + i) * MvPolynomial.pderiv i B))
    have h0 : totalDeriv B =
        MvPolynomial.X 1 * uDeriv K B +
          ∑ i ∈ B.vars, MvPolynomial.X (1 + i) * MvPolynomial.pderiv i B := by
      conv_lhs => rw [← evolDerivJet_X_one]
      rw [evolDerivJet_eq_sum_pderiv]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iterate_totalDeriv_X]
      congr 1
    rw [h0, sub_self]
    exact isNonlinearJet_zero
  | succ r ih =>
    let k : PNat := pnatAddNat 1 r
    have hsucc : pnatAddNat 1 (r + 1) = k + 1 := pnatAddNat_succ 1 r
    have hk_val : ((k + 1 : PNat) : ℕ) = (k : ℕ) + 1 := rfl
    rw [hsucc, hk_val, Function.iterate_succ_apply']
    have hstep := isNonlinearJet_totalDeriv ih
    rw [map_sub] at hstep
    have hlin :
        IsNonlinearJet
          (totalDeriv
            (MvPolynomial.X k * uDeriv K B +
              ∑ i ∈ B.vars, MvPolynomial.X (k + i) * MvPolynomial.pderiv i B) -
          (MvPolynomial.X (k + 1) * uDeriv K B +
            ∑ i ∈ B.vars, MvPolynomial.X (k + 1 + i) * MvPolynomial.pderiv i B)) := by
      rw [map_add, add_sub_add_comm]
      refine isNonlinearJet_add ?_ ?_
      · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_X,
          mul_comm (uDeriv K B) (MvPolynomial.X (k + 1)), add_sub_cancel_right]
        exact isNonlinearJet_mul_of_constantCoeff_eq_zero
          (by simp) (constantCoeff_totalDeriv _)
      · rw [map_sum, ← Finset.sum_sub_distrib]
        refine isNonlinearJet_sum _ _ fun i _ => ?_
        have hki : k + i + 1 = k + 1 + i := by
          apply PNat.eq
          change (k : ℕ) + (i : ℕ) + 1 = (k : ℕ) + 1 + (i : ℕ)
          omega
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_X, hki,
          mul_comm (MvPolynomial.pderiv i B) (MvPolynomial.X (k + 1 + i)), add_sub_cancel_right]
        exact isNonlinearJet_mul_of_constantCoeff_eq_zero
          (by simp) (constantCoeff_totalDeriv _)
    dsimp only [k] at hlin ⊢
    rw [← sub_add_sub_cancel _ _ _]
    exact isNonlinearJet_add hstep hlin

lemma isNonlinearJet_iterate_totalDeriv_C_mul_X (g : CoeffSeries K) (m : PNat) (i : ℕ) :
    IsNonlinearJet
      ((totalDeriv : JetPoly K → JetPoly K)^[i] (MvPolynomial.C g * MvPolynomial.X m) -
        MvPolynomial.C g * MvPolynomial.X (pnatAddNat m i)) := by
  induction i with
  | zero =>
    rw [pnatAddNat_zero, Function.iterate_zero_apply, sub_self]
    exact isNonlinearJet_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply', pnatAddNat_succ]
    have h1 := isNonlinearJet_totalDeriv ih
    rw [map_sub] at h1
    have h2 :
        IsNonlinearJet
          (totalDeriv (MvPolynomial.C g * MvPolynomial.X (pnatAddNat m i)) -
            MvPolynomial.C g * MvPolynomial.X (pnatAddNat m i + 1)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_X, totalDeriv_C,
        add_sub_cancel_left]
      exact isNonlinearJet_mul_of_constantCoeff_eq_zero (by simp) (by simp)
    rw [← sub_add_sub_cancel _ _ _]
    exact isNonlinearJet_add h1 h2

lemma isNonlinearJet_evolDerivJet_C_mul_X (g : CoeffSeries K) (m : PNat) (B : JetPoly K) :
    IsNonlinearJet
      (evolDerivJet (MvPolynomial.C g * MvPolynomial.X m) B -
        MvPolynomial.C g * (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ)] B) := by
  rw [evolDerivJet_eq_sum_pderiv]
  have h1 :
      IsNonlinearJet
        ((MvPolynomial.C g * MvPolynomial.X m * uDeriv K B +
          ∑ i ∈ B.vars,
            ((totalDeriv : JetPoly K → JetPoly K)^[(i : ℕ)]
              (MvPolynomial.C g * MvPolynomial.X m)) * MvPolynomial.pderiv i B) -
        MvPolynomial.C g *
          (MvPolynomial.X m * uDeriv K B +
            ∑ i ∈ B.vars, MvPolynomial.X (m + i) * MvPolynomial.pderiv i B)) := by
    rw [mul_add, ← mul_assoc, add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine isNonlinearJet_sum _ _ fun i _ => ?_
    have hmi : pnatAddNat m (i : ℕ) = m + i := by
      apply PNat.eq
      rfl
    rw [← hmi, ← mul_assoc, ← sub_mul]
    exact isNonlinearJet_mul_right (isNonlinearJet_iterate_totalDeriv_C_mul_X g m (i : ℕ)) _
  have h2 :
      IsNonlinearJet
        (MvPolynomial.C g *
          (MvPolynomial.X m * uDeriv K B +
            ∑ i ∈ B.vars, MvPolynomial.X (m + i) * MvPolynomial.pderiv i B) -
        MvPolynomial.C g * (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ)] B) := by
    rw [← mul_sub, ← neg_sub]
    exact isNonlinearJet_mul_left (MvPolynomial.C g)
      (isNonlinearJet_neg (isNonlinearJet_iterate_totalDeriv_sub_linear m B))
  rw [← sub_add_sub_cancel _ _ _]
  exact isNonlinearJet_add h1 h2

lemma constantCoeff_coeff_pow_of_constantCoeff_eq_zero {δ : FormalJetSeries K}
    (hδc : ∀ n : ℕ, MvPolynomial.constantCoeff (PowerSeries.coeff n δ) = 0)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    MvPolynomial.constantCoeff (PowerSeries.coeff n (δ ^ r)) = 0 := by
  cases r with
  | zero => omega
  | succ m =>
    rw [pow_succ', PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [map_mul, hδc ab.1, zero_mul]

lemma isNonlinearJet_coeff_pow_of_constantCoeff_eq_zero {δ : FormalJetSeries K}
    (hδc : ∀ n : ℕ, MvPolynomial.constantCoeff (PowerSeries.coeff n δ) = 0)
    {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    IsNonlinearJet (PowerSeries.coeff n (δ ^ r)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  rw [pow_succ', PowerSeries.coeff_mul]
  refine isNonlinearJet_sum _ _ fun ab _ => ?_
  exact isNonlinearJet_mul_of_constantCoeff_eq_zero (hδc ab.1)
    (constantCoeff_coeff_pow_of_constantCoeff_eq_zero hδc (by omega) ab.2)

lemma constantCoeff_coeff_substJetVar_of_totalDerivSeries (f : FormalJetSeries K)
    (j : PNat) (n : ℕ) :
    MvPolynomial.constantCoeff (PowerSeries.coeff n (substJetVar (totalDerivSeries f) j)) = 0 := by
  unfold substJetVar
  rw [map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk, coeff_totalDerivSeries,
    constantCoeff_iterate_totalDeriv j.pos, add_zero]
  split_ifs with hn0
  · simp
  · exact map_zero _

lemma isNonlinearJet_substJetPoly_sub_evolDerivJet {f : FormalJetSeries K}
    (hf0 : PowerSeries.coeff 0 f = 0) (A : JetPoly K) {n : ℕ} (hn : 1 ≤ n) :
    IsNonlinearJet
      (PowerSeries.coeff n (substJetPoly (totalDerivSeries f) A) -
        evolDerivJet (totalDeriv A) (PowerSeries.coeff n f)) := by
  let δ := totalDerivSeries f
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by
    simp [δ, coeff_totalDerivSeries, hf0]
  have hδc : ∀ k : ℕ, MvPolynomial.constantCoeff (PowerSeries.coeff k δ) = 0 := by
    intro k
    rw [coeff_totalDerivSeries]
    exact constantCoeff_totalDeriv _
  induction A using MvPolynomial.induction_on' with
  | add A₁ A₂ h₁ h₂ =>
    rw [substJetPoly_add hδ0, map_add, map_add, evolDerivJet_add_left, add_sub_add_comm]
    exact isNonlinearJet_add h₁ h₂
  | monomial s g =>
    by_cases hs0 : s = 0
    · subst hs0
      have hC : MvPolynomial.monomial (0 : PNat →₀ ℕ) g = MvPolynomial.C g := rfl
      rw [hC, substJetPoly_C hδ0, totalDeriv_C]
      have hsub1 :
          IsNonlinearJet
            (PowerSeries.coeff n (substCoeffSeries δ g) -
              MvPolynomial.C (PowerSeries.derivative g) * PowerSeries.coeff n δ) := by
        rw [coeff_substCoeffSeries_eq_sum_range hδ0 g (le_refl n),
          Finset.sum_range_succ', pow_zero, PowerSeries.coeff_one]
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte, mul_zero, add_zero]
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_range_succ', pow_one]
        have hD1 : taylorDividedDeriv 1 g = PowerSeries.derivative g := by
          have h := taylorDividedDeriv_derivative 0 g
          simpa [taylorDividedDeriv_zero] using h.symm
        rw [hD1, add_sub_cancel_right]
        refine isNonlinearJet_sum _ _ fun r _ => ?_
        exact isNonlinearJet_mul_left _
          (isNonlinearJet_coeff_pow_of_constantCoeff_eq_zero hδc (by omega) (k + 1))
      have hsub2 := isNonlinearJet_evolDerivJet_C_mul_X (PowerSeries.derivative g) 1
        (PowerSeries.coeff n f)
      have h1eq : ((1 : PNat) : ℕ) = 1 := rfl
      rw [h1eq, Function.iterate_one] at hsub2
      dsimp only [δ] at hsub1 ⊢
      rw [coeff_totalDerivSeries] at hsub1
      rw [← sub_sub_sub_cancel_right _ _
        (MvPolynomial.C (PowerSeries.derivative g) * totalDeriv (PowerSeries.coeff n f))]
      exact isNonlinearJet_sub hsub1 hsub2
    · by_cases hsl1 : derivLength s = 1
      · have hex : ∃ m : PNat, s = Finsupp.single m 1 := by
          obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hs0
          refine ⟨m, ?_⟩
          have hle : s m ≤ derivLength s :=
            Finset.single_le_sum (f := fun i : PNat => s i) (fun _ _ => Nat.zero_le _) hm
          have hpos : 0 < s m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
          have hsm1 : s m = 1 := by omega
          ext i
          by_cases him : i = m
          · subst him; simp [hsm1]
          · rw [Finsupp.single_eq_of_ne him]
            by_contra hni
            have him_mem : i ∈ s.support := Finsupp.mem_support_iff.mpr hni
            have hpair : s m + s i ≤ derivLength s := by
              rw [← Finset.sum_pair (f := fun x : PNat => s x) (Ne.symm him)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact hm
              · rw [Finset.mem_singleton.mp hx2]; exact him_mem
            omega
        obtain ⟨m, rfl⟩ := hex
        have hmon : MvPolynomial.monomial (Finsupp.single m 1) g =
            MvPolynomial.C g * MvPolynomial.X m := by
          rw [← MvPolynomial.C_mul_X_pow_eq_monomial, pow_one]
        rw [hmon, substJetPoly_mul hδ0, substJetPoly_C hδ0, substJetPoly_X hδ0]
        have hLHS :
            IsNonlinearJet
              (PowerSeries.coeff n (substCoeffSeries δ g * substJetVar δ m) -
                MvPolynomial.C g *
                  (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ) + 1] (PowerSeries.coeff n f)) := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ', Nat.sub_zero, coeff_zero_substCoeffSeries]
          have hvar_n : PowerSeries.coeff n (substJetVar δ m) =
              (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ) + 1] (PowerSeries.coeff n f) := by
            unfold substJetVar
            have hn0 : n ≠ 0 := by omega
            rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk]
            simp only [hn0, ↓reduceIte, zero_add, δ, coeff_totalDerivSeries]
            rw [← Function.iterate_succ_apply]
          rw [hvar_n, add_sub_cancel_right]
          refine isNonlinearJet_sum _ _ fun a _ => ?_
          have hc1 : MvPolynomial.constantCoeff
              (PowerSeries.coeff (a + 1) (substCoeffSeries δ g)) = 0 := by
            unfold substCoeffSeries
            rw [PowerSeries.coeff_mk, map_sum]
            refine Finset.sum_eq_zero fun r _ => ?_
            cases r with
            | zero =>
              rw [pow_zero, PowerSeries.coeff_one]
              simp
            | succ r =>
              rw [map_mul, constantCoeff_coeff_pow_of_constantCoeff_eq_zero hδc (by omega),
                mul_zero]
          exact isNonlinearJet_mul_of_constantCoeff_eq_zero hc1
            (constantCoeff_coeff_substJetVar_of_totalDerivSeries f m _)
        have hRHS :
            IsNonlinearJet
              (evolDerivJet (totalDeriv (MvPolynomial.C g * MvPolynomial.X m))
                  (PowerSeries.coeff n f) -
                MvPolynomial.C g *
                  (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ) + 1] (PowerSeries.coeff n f)) := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, totalDeriv_X, totalDeriv_C,
            evolDerivJet_add_left, add_comm, add_sub_assoc]
          refine isNonlinearJet_add ?_ ?_
          · exact isNonlinearJet_evolDerivJet
              (isNonlinearJet_mul_of_constantCoeff_eq_zero (by simp) (by simp)) _
          · have hm1 : ((m + 1 : PNat) : ℕ) = (m : ℕ) + 1 := rfl
            have hRHS2 := isNonlinearJet_evolDerivJet_C_mul_X g (m + 1) (PowerSeries.coeff n f)
            rwa [hm1] at hRHS2
        rw [← sub_sub_sub_cancel_right _ _
          (MvPolynomial.C g *
            (totalDeriv : JetPoly K → JetPoly K)^[(m : ℕ) + 1] (PowerSeries.coeff n f))]
        exact isNonlinearJet_sub hLHS hRHS
      · have hsl2 : 2 ≤ derivLength s := by
          have h1 := derivLength_pos_of_ne_zero hs0
          omega
        refine isNonlinearJet_sub ?_ ?_
        · rw [substJetPoly_monomial hδ0, PowerSeries.coeff_mul]
          refine isNonlinearJet_sum _ _ fun ab _ => ?_
          suffices hprod : ∀ {t : PNat →₀ ℕ},
              (∀ k : ℕ, 2 ≤ derivLength t →
                IsNonlinearJet (PowerSeries.coeff k (t.prod fun j e => substJetVar δ j ^ e))) ∧
              (∀ k : ℕ, 1 ≤ derivLength t →
                MvPolynomial.constantCoeff
                  (PowerSeries.coeff k (t.prod fun j e => substJetVar δ j ^ e)) = 0) by
            exact isNonlinearJet_mul_left _ ((hprod (t := s)).1 ab.2 hsl2)
          intro t
          unfold derivLength
          induction t using Finsupp.induction with
          | zero =>
            simp
          | single_add j e u hju he ih =>
            have he_pos : 1 ≤ e := Nat.pos_of_ne_zero he
            have hpow_c : ∀ (p : ℕ), 1 ≤ p → ∀ k : ℕ,
                MvPolynomial.constantCoeff (PowerSeries.coeff k (substJetVar δ j ^ p)) = 0 := by
              intro p hp k
              exact constantCoeff_coeff_pow_of_constantCoeff_eq_zero
                (constantCoeff_coeff_substJetVar_of_totalDerivSeries f j) hp k
            have hpow_nl : ∀ (p : ℕ), 2 ≤ p → ∀ k : ℕ,
                IsNonlinearJet (PowerSeries.coeff k (substJetVar δ j ^ p)) := by
              intro p hp k
              exact isNonlinearJet_coeff_pow_of_constantCoeff_eq_zero
                (constantCoeff_coeff_substJetVar_of_totalDerivSeries f j) hp k
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.prod_single_index (h := fun x r => substJetVar δ x ^ r) (pow_zero _),
              Finsupp.sum_single_index (h := fun _ r => r) rfl]
            refine ⟨fun k hk => ?_, fun k _ => ?_⟩
            · rw [PowerSeries.coeff_mul]
              refine isNonlinearJet_sum _ _ fun pq _ => ?_
              by_cases he2 : 2 ≤ e
              · exact isNonlinearJet_mul_right (hpow_nl e he2 pq.1) _
              · have hu1 : 1 ≤ (u.sum fun _ r => r) := by omega
                exact isNonlinearJet_mul_of_constantCoeff_eq_zero
                  (hpow_c e he_pos pq.1) (ih.2 pq.2 hu1)
            · rw [PowerSeries.coeff_mul, map_sum]
              refine Finset.sum_eq_zero fun pq _ => ?_
              rw [map_mul, hpow_c e he_pos pq.1, zero_mul]
        · refine isNonlinearJet_evolDerivJet (isNonlinearJet_totalDeriv ?_) _
          intro t ht
          have hts : t = s := by
            rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at ht
            split_ifs at ht with h
            · subst h; rfl
            · exact False.elim (ht rfl)
          rwa [hts]

lemma isNonlinearJet_sub_of_current_miura {P Q f : FormalJetSeries K}
    (hf0 : PowerSeries.coeff 0 f = 0)
    (hPQ0 : PowerSeries.coeff 0 P = PowerSeries.coeff 0 Q)
    (hcur : jetSubst (totalDerivSeries f) Q = P + evolDeriv (totalDerivSeries P) f) :
    ∀ k : ℕ, IsNonlinearJet (PowerSeries.coeff k Q - PowerSeries.coeff k P) := by
  have hδ0 : PowerSeries.coeff 0 (totalDerivSeries f) = 0 := by
    simp [coeff_totalDerivSeries, hf0]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [hPQ0, sub_self]
      exact isNonlinearJet_zero
    | succ n =>
      have hk := congrArg (PowerSeries.coeff (n + 1)) hcur
      rw [coeff_jetSubst, Finset.sum_range_succ, Nat.sub_self, coeff_zero_substJetPoly hδ0,
        map_add, coeff_evolDeriv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
      rw [Finset.sum_range_succ
        (fun m => evolDerivJet (PowerSeries.coeff m (totalDerivSeries P))
          (PowerSeries.coeff (n + 1 - m) f)),
        Nat.sub_self, hf0, map_zero, add_zero,
        add_comm _ (PowerSeries.coeff (n + 1) Q),
        add_comm (PowerSeries.coeff (n + 1) P) _] at hk
      have hsub_hk :
          PowerSeries.coeff (n + 1) Q - PowerSeries.coeff (n + 1) P =
            (∑ m ∈ Finset.range (n + 1),
              evolDerivJet (PowerSeries.coeff m (totalDerivSeries P))
                (PowerSeries.coeff (n + 1 - m) f)) -
            (∑ m ∈ Finset.range (n + 1),
              PowerSeries.coeff (n + 1 - m)
                (substJetPoly (totalDerivSeries f) (PowerSeries.coeff m Q))) :=
        sub_eq_sub_iff_add_eq_add.mpr hk
      rw [hsub_hk, ← Finset.sum_sub_distrib]
      refine isNonlinearJet_sum _ _ fun m hm => ?_
      have hm_lt : m < n + 1 := Finset.mem_range.mp hm
      have hterm :
          evolDerivJet (PowerSeries.coeff m (totalDerivSeries P))
              (PowerSeries.coeff (n + 1 - m) f) -
            PowerSeries.coeff (n + 1 - m)
              (substJetPoly (totalDerivSeries f) (PowerSeries.coeff m Q)) =
          evolDerivJet (totalDeriv (PowerSeries.coeff m P - PowerSeries.coeff m Q))
              (PowerSeries.coeff (n + 1 - m) f) -
            (PowerSeries.coeff (n + 1 - m)
                (substJetPoly (totalDerivSeries f) (PowerSeries.coeff m Q)) -
              evolDerivJet (totalDeriv (PowerSeries.coeff m Q))
                (PowerSeries.coeff (n + 1 - m) f)) := by
        rw [coeff_totalDerivSeries, map_sub, evolDerivJet_sub_left, sub_sub_sub_cancel_right]
      rw [hterm]
      refine isNonlinearJet_sub ?_ ?_
      · rw [← neg_sub (PowerSeries.coeff m Q) (PowerSeries.coeff m P)]
        exact isNonlinearJet_evolDerivJet
          (isNonlinearJet_totalDeriv (isNonlinearJet_neg (ih m hm_lt))) _
      · exact isNonlinearJet_substJetPoly_sub_evolDerivJet hf0 _ (by omega)

theorem quasilinearCoeff_eq_of_conservationMiuraEquivalent
    {L : Type*} [CommRing L] [NoZeroDivisors L] [CharZero L]
    {P₁ Q₁ : FormalJetSeries L}
    (hP₁ : IsHomogeneousDeg 0 P₁) (hQ₁ : IsHomogeneousDeg 0 Q₁)
    (hPQ0 : PowerSeries.coeff 0 P₁ = PowerSeries.coeff 0 Q₁)
    (heq : ConservationMiuraEquivalent P₁ Q₁) (k : PNat) :
    quasilinearCoeff P₁ k = quasilinearCoeff Q₁ k := by
  obtain ⟨f, hf, hM⟩ := heq
  have hcur := (miuraTransformsFlow_totalDerivSeries_iff hP₁ hQ₁ hPQ0 hf).mp hM
  obtain ⟨hf0, _⟩ := isHomogeneousDeg_neg_one_iff.mp hf
  have hnl := isNonlinearJet_sub_of_current_miura hf0 hPQ0 hcur (k : ℕ)
  have h0 := coeff_single_of_isNonlinearJet hnl k
  have hsub : (PowerSeries.coeff (k : ℕ) Q₁ - PowerSeries.coeff (k : ℕ) P₁).coeff
      (Finsupp.single k 1) =
    quasilinearCoeff Q₁ k - quasilinearCoeff P₁ k := rfl
  rw [hsub] at h0
  exact (sub_eq_zero.mp h0).symm

theorem viscousCoeff_eq_of_conservationMiuraEquivalent
    {L : Type*} [CommRing L] [NoZeroDivisors L] [CharZero L]
    {P₁ Q₁ : FormalJetSeries L}
    (hP₁ : IsHomogeneousDeg 0 P₁) (hQ₁ : IsHomogeneousDeg 0 Q₁)
    (hPQ0 : PowerSeries.coeff 0 P₁ = PowerSeries.coeff 0 Q₁)
    (heq : ConservationMiuraEquivalent P₁ Q₁) :
    viscousCoeff P₁ = viscousCoeff Q₁ :=
  quasilinearCoeff_eq_of_conservationMiuraEquivalent hP₁ hQ₁ hPQ0 heq 1

theorem viscousCoeff_eq_of_hierarchyConservationMiuraEquivalent
    {K : Type*} [Field K] [CharZero K]
    {P Q : ℕ → FormalJetSeries K}
    (hP : IsRiemannConservationDeformation P)
    (hQ : IsRiemannConservationDeformation Q)
    (heq : HierarchyConservationMiuraEquivalent P Q) :
    viscousCoeff (P 1) = viscousCoeff (Q 1) := by
  obtain ⟨f, hf, hM⟩ := heq
  exact viscousCoeff_eq_of_conservationMiuraEquivalent (hP.1 1) (hQ.1 1)
    ((hP.2.1 1).trans (hQ.2.1 1).symm) ⟨f, hf, hM 1⟩

end QuasilinearInvariance

section NormalFormReduction

open Classical

variable {K : Type*} [Field K] [CharZero K]

lemma exists_hopfDelta_normalForm {k : ℕ} (hk : 2 ≤ k)
    {R : JetPoly K} (hRw : IsHomogeneousWeight k R) :
    ∃ β : JetPoly K,
      IsHomogeneousWeight (k - 1) β ∧
      MvPolynomial.pderiv (1 : PNat) (R + hopfDelta K β) = 0 := by
  suffices haux : ∀ (d : ℕ) (R : JetPoly K),
      IsHomogeneousWeight k R →
      (∀ v ∈ R.support, v 1 ≤ d) →
      ∃ β : JetPoly K,
        IsHomogeneousWeight (k - 1) β ∧
        MvPolynomial.pderiv (1 : PNat) (R + hopfDelta K β) = 0 by
    let d₀ : ℕ := R.support.sup (fun v => v 1)
    exact haux d₀ R hRw (fun v hv => Finset.le_sup (f := fun u : PNat →₀ ℕ => u 1) hv)
  intro d
  induction d with
  | zero =>
    intro R _ hd0
    refine ⟨0, isHomogeneousWeight_zero (k - 1), ?_⟩
    rw [map_zero, add_zero]
    apply MvPolynomial.ext
    intro t
    change (MvPolynomial.pderiv (1 : PNat) R).coeff t = 0
    rw [MvPolynomial.coeff_pderiv]
    by_cases hmem : t + Finsupp.single 1 1 ∈ R.support
    · exfalso
      have hle := hd0 _ hmem
      simp only [add_apply, Finsupp.single_eq_same] at hle
      omega
    · have hc0 : R.coeff (t + Finsupp.single 1 1) = 0 := by
        rwa [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hc0, zero_mul]
  | succ m ih =>
    intro R hRw hdm
    let T : Finset (PNat →₀ ℕ) :=
      (R.support.filter (fun v => v 1 = m + 1)).image (fun v => v - Finsupp.single 1 1)
    let β₀ : JetPoly K :=
      ∑ s ∈ T, MvPolynomial.monomial s
        (- (((hopfDiagonalMult s : K))⁻¹ • R.coeff (s + Finsupp.single 1 1)))
    have hcoeff_β₀ : ∀ s : PNat →₀ ℕ,
        β₀.coeff s =
          if s ∈ T then
            - (((hopfDiagonalMult s : K))⁻¹ • R.coeff (s + Finsupp.single 1 1))
          else 0 := by
      intro s
      simp only [β₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
    have hsupp_T : ∀ s ∈ β₀.support, s ∈ T := by
      intro s hs
      rw [MvPolynomial.mem_support_iff, hcoeff_β₀] at hs
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hs
      exact hs rfl
    have hT_props : ∀ s ∈ T, s 1 = m ∧ diffWeight s = k - 1 := by
      intro s hs
      obtain ⟨v, hv_filt, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hvR, hv1⟩ := Finset.mem_filter.mp hv_filt
      have hvw : diffWeight v = k := hRw v hvR
      have hle : Finsupp.single (1 : PNat) 1 ≤ v :=
        Finsupp.single_le_iff.mpr (by omega)
      have hadd : v - Finsupp.single 1 1 + Finsupp.single 1 1 = v :=
        tsub_add_cancel_of_le hle
      have hw_add : diffWeight (v - Finsupp.single 1 1) + 1 = k := by
        have h := congrArg diffWeight hadd
        rw [diffWeight_add, diffWeight_single, Nat.mul_one, hvw] at h
        exact h
      refine ⟨?_, by omega⟩
      simp only [Finsupp.tsub_apply, hv1, Finsupp.single_eq_same, Nat.add_sub_cancel]
    have hβ₀_w : IsHomogeneousWeight (k - 1) β₀ :=
      fun s hs => (hT_props s (hsupp_T s hs)).2
    have hR'_w : IsHomogeneousWeight k (R + hopfDelta K β₀) := by
      refine isHomogeneousWeight_add hRw ?_
      have hhw := isHomogeneousWeight_hopfDelta hβ₀_w
      rwa [show k - 1 + 1 = k by omega] at hhw
    have hR'_deg : ∀ w ∈ (R + hopfDelta K β₀).support, w 1 ≤ m := by
      intro w hw
      by_contra hgt
      have hw_ge : m + 1 ≤ w 1 := by omega
      let s : PNat →₀ ℕ := w - Finsupp.single 1 1
      have hle : Finsupp.single (1 : PNat) 1 ≤ w :=
        Finsupp.single_le_iff.mpr (by omega)
      have hs_add : s + Finsupp.single 1 1 = w := tsub_add_cancel_of_le hle
      have hs1_ge : m ≤ s 1 := by
        simp only [s, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have htop : ∀ t ∈ β₀.support, t 1 ≤ s 1 := by
        intro t ht
        rw [(hT_props t (hsupp_T t ht)).1]
        exact hs1_ge
      have hhopf : (hopfDelta K β₀).coeff w =
          (hopfDiagonalMult s : CoeffSeries K) * β₀.coeff s := by
        rw [← hs_add]
        exact coeff_hopfDelta_top_u1 β₀ htop
      have hsum_coeff : (R + hopfDelta K β₀).coeff w = 0 := by
        change R.coeff w + (hopfDelta K β₀).coeff w = 0
        rw [hhopf, hcoeff_β₀]
        by_cases hwm : w 1 = m + 1
        · by_cases hwR : w ∈ R.support
          · have hsT : s ∈ T :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwR, hwm⟩)
            simp only [hsT, ↓reduceIte, hs_add]
            have hs_ne : s ≠ 0 := by
              rintro h0
              have hdw := (hT_props s hsT).2
              rw [h0, diffWeight_zero] at hdw
              omega
            have hmult_pos : 0 < hopfDiagonalMult s := hopfDiagonalMult_pos hs_ne
            have hmult_ne : (hopfDiagonalMult s : K) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmult_pos)
            have hcancel :
                (hopfDiagonalMult s : CoeffSeries K) *
                  (- (((hopfDiagonalMult s : K))⁻¹ • R.coeff w)) = - R.coeff w := by
              apply PowerSeries.ext
              intro n
              have hcC : (hopfDiagonalMult s : CoeffSeries K) =
                  PowerSeries.C (hopfDiagonalMult s : K) := by simp
              rw [hcC, mul_neg, map_neg, map_neg]
              congr 1
              rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul,
                smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hmult_ne, one_mul]
            rw [hcancel, add_neg_cancel]
          · have hR0 : R.coeff w = 0 := by
              rwa [MvPolynomial.mem_support_iff, not_not] at hwR
            have hsnot : s ∉ T := by
              intro hsT
              obtain ⟨v, hv_filt, hv_eq⟩ := Finset.mem_image.mp hsT
              obtain ⟨hvR, hv1⟩ := Finset.mem_filter.mp hv_filt
              have hveq : v = w := by
                calc
                  v = (v - Finsupp.single 1 1) + Finsupp.single 1 1 :=
                    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))).symm
                  _ = s + Finsupp.single 1 1 := by rw [← hv_eq]
                  _ = w := hs_add
              exact hwR (hveq ▸ hvR)
            simp only [hsnot, ↓reduceIte, mul_zero, hR0, add_zero]
        · have hw_gt : m + 1 < w 1 := by omega
          have hwR : w ∉ R.support := fun h => absurd (hdm w h) (by omega)
          have hR0 : R.coeff w = 0 := by
            rwa [MvPolynomial.mem_support_iff, not_not] at hwR
          have hsnot : s ∉ T := by
            intro hsT
            have hs1_eq := (hT_props s hsT).1
            simp only [s, Finsupp.tsub_apply, Finsupp.single_eq_same] at hs1_eq
            omega
          simp only [hsnot, ↓reduceIte, mul_zero, hR0, add_zero]
      exact (MvPolynomial.mem_support_iff.mp hw) hsum_coeff
    obtain ⟨β₁, hβ₁_w, hβ₁_pd⟩ := ih (R + hopfDelta K β₀) hR'_w hR'_deg
    refine ⟨β₀ + β₁, isHomogeneousWeight_add hβ₀_w hβ₁_w, ?_⟩
    rw [map_add (hopfDelta K), ← add_assoc]
    exact hβ₁_pd

def normalFormStep {K : Type*} [Field K] [CharZero K]
    (P₁ : FormalJetSeries K) : ℕ → JetPoly K × JetPoly K :=
  WellFounded.fix Nat.lt_wfRel.wf fun k rec =>
    if _hk0 : k = 0 then (0, riemannCurrent K 1)
    else if _hk1 : k = 1 then (0, PowerSeries.coeff 1 P₁)
    else
      let f_prev : FormalJetSeries K :=
        PowerSeries.mk fun n =>
          if hnk : n < k then (rec n hnk).1 else 0
      let R_k : JetPoly K :=
        PowerSeries.coeff k P₁ +
          (∑ m ∈ Finset.attach (Finset.Ico 1 k),
            evolDerivJet (totalDeriv (PowerSeries.coeff m.1 P₁))
              (rec (k - m.1) (by
                obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.mp m.2
                exact Nat.sub_lt (by omega) (by omega))).1) -
          (∑ m ∈ Finset.attach (Finset.range k),
            PowerSeries.coeff (k - m.1)
              (substJetPoly (totalDerivSeries f_prev)
                (rec m.1 (Finset.mem_range.mp m.2)).2))
      if hRw : IsHomogeneousWeight k R_k then
        let hk2 : 2 ≤ k := by omega
        let β_k := Classical.choose (exists_hopfDelta_normalForm hk2 hRw)
        (β_k, R_k + hopfDelta K β_k)
      else (0, R_k)

lemma normalFormStep_zero (P₁ : FormalJetSeries K) :
    normalFormStep P₁ 0 = (0, riemannCurrent K 1) := by
  unfold normalFormStep
  rw [WellFounded.fix_eq]
  simp

lemma normalFormStep_one (P₁ : FormalJetSeries K) :
    normalFormStep P₁ 1 = (0, PowerSeries.coeff 1 P₁) := by
  unfold normalFormStep
  rw [WellFounded.fix_eq]
  simp

lemma coeff_substJetPoly_riemannCurrent_one_diff
    {f f_prev : FormalJetSeries K} {k : ℕ} (hk : 2 ≤ k)
    (hf0 : PowerSeries.coeff 0 f = 0) (hfp0 : PowerSeries.coeff 0 f_prev = 0)
    (hagree : ∀ n < k, PowerSeries.coeff n f = PowerSeries.coeff n f_prev)
    (hfpk : PowerSeries.coeff k f_prev = 0) :
    PowerSeries.coeff k (substJetPoly (totalDerivSeries f) (riemannCurrent K 1)) -
      PowerSeries.coeff k (substJetPoly (totalDerivSeries f_prev) (riemannCurrent K 1)) =
    evolDerivJet (totalDeriv (PowerSeries.coeff k f)) (riemannCurrent K 1) := by
  let δ := totalDerivSeries f
  let δ_p := totalDerivSeries f_prev
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by simp [δ, coeff_totalDerivSeries, hf0]
  have hδp0 : PowerSeries.coeff 0 δ_p = 0 := by simp [δ_p, coeff_totalDerivSeries, hfp0]
  have hδ_agree : ∀ n < k, PowerSeries.coeff n δ = PowerSeries.coeff n δ_p := by
    intro n hn
    simp only [δ, δ_p, coeff_totalDerivSeries, hagree n hn]
  have hδpk : PowerSeries.coeff k δ_p = 0 := by
    simp [δ_p, coeff_totalDerivSeries, hfpk]
  have hpow2 : PowerSeries.coeff k (δ ^ 2) = PowerSeries.coeff k (δ_p ^ 2) := by
    rw [pow_two, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_eq := Finset.mem_antidiagonal.mp hab
    by_cases ha0 : ab.1 = 0
    · rw [ha0, hδ0, hδp0, zero_mul, zero_mul]
    · by_cases hb0 : ab.2 = 0
      · rw [hb0, hδ0, hδp0, mul_zero, mul_zero]
      · rw [hδ_agree ab.1 (by omega), hδ_agree ab.2 (by omega)]
  have hfact : (Nat.factorial (1 + 1) : K) = 2 := by
    rw [show Nat.factorial (1 + 1) = 2 from rfl]; norm_num
  have hrc : riemannCurrent K 1 =
      MvPolynomial.C ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) := by
    unfold riemannCurrent
    rw [hfact, show (1 + 1 : ℕ) = 2 from rfl]
  have hD1 : taylorDividedDeriv 1 ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) =
      PowerSeries.X := by
    have hd := taylorDividedDeriv_derivative 0
      ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K))
    simp only [taylorDividedDeriv_zero, Nat.reduceAdd, Nat.cast_one, one_smul] at hd
    rw [← hd, Derivation.map_smul, show (2 : ℕ) = 1 + 1 from rfl,
      PowerSeries.derivative_X_pow_succ]
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul, pow_one,
      Nat.cast_one, show (1 : K) + 1 = 2 by norm_num]
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  have hDr : ∀ r : ℕ, 3 ≤ r →
      taylorDividedDeriv r ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) = 0 := by
    intro r hr
    apply PowerSeries.ext
    intro m
    rw [coeff_taylorDividedDeriv, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_X_pow]
    have hne : m + r ≠ 2 := by omega
    simp only [hne, ↓reduceIte, mul_zero, map_zero]
  have heval : ∀ (η : FormalJetSeries K), PowerSeries.coeff 0 η = 0 →
      PowerSeries.coeff k (substJetPoly η (riemannCurrent K 1)) =
        MvPolynomial.C PowerSeries.X * PowerSeries.coeff k η +
          MvPolynomial.C (taylorDividedDeriv 2 ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K))) *
            PowerSeries.coeff k (η ^ 2) := by
    intro η hη0
    rw [hrc, substJetPoly_C hη0, coeff_substCoeffSeries_eq_sum_range hη0 _ (N := max k 2) (le_max_left k 2)]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, max k 2 + 1 = t + 3 := ⟨max k 2 - 2, by omega⟩
    rw [ht, Finset.sum_range_succ', pow_zero, PowerSeries.coeff_one]
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, mul_zero, add_zero]
    rw [Finset.sum_range_succ', pow_one, hD1, Finset.sum_range_succ']
    have htail :
        ∑ r ∈ Finset.range t,
          MvPolynomial.C
            (taylorDividedDeriv (r + 3) ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K))) *
            PowerSeries.coeff k (η ^ (r + 3)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hDr (r + 3) (by omega), map_zero, zero_mul]
    rw [htail, zero_add, add_comm]
  rw [heval δ hδ0, heval δ_p hδp0, hpow2, hδpk, mul_zero, zero_add, add_sub_cancel_right]
  rw [hrc, evolDerivJet_C, Derivation.map_smul, show (2 : ℕ) = 1 + 1 from rfl,
    PowerSeries.derivative_X_pow_succ]
  have hderiv2 :
      ((2 : K)⁻¹ • (PowerSeries.C (((1 : ℕ) : K) + 1) * PowerSeries.X ^ 1)) = PowerSeries.X := by
    apply PowerSeries.ext
    intro n
    rw [pow_one, PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, Nat.cast_one,
      smul_eq_mul, show (1 : K) + 1 = 2 by norm_num, ← mul_assoc,
      inv_mul_cancel₀ (by norm_num), one_mul]
  rw [hderiv2, mul_comm]
  simp only [δ, coeff_totalDerivSeries]

theorem exists_normalForm_conservationDeformation
    (P : ℕ → FormalJetSeries K) (hP : IsRiemannConservationDeformation P) :
    ∃ Q : ℕ → FormalJetSeries K,
      IsRiemannConservationDeformation Q ∧
      IsInNormalForm (Q 1) ∧
      HierarchyConservationMiuraEquivalent P Q := by
  let step := normalFormStep (P 1)
  let f : FormalJetSeries K := PowerSeries.mk (fun k => (step k).1)
  let Q₁ : FormalJetSeries K := PowerSeries.mk (fun k => (step k).2)
  have hf0 : PowerSeries.coeff 0 f = 0 := by
    simp [f, step, normalFormStep_zero]
  have hf1 : PowerSeries.coeff 1 f = 0 := by
    simp [f, step, normalFormStep_one]
  have hQ₁0 : PowerSeries.coeff 0 Q₁ = riemannCurrent K 1 := by
    simp [Q₁, step, normalFormStep_zero]
  have hstep_props : ∀ k : ℕ,
      (k ≥ 1 → IsHomogeneousWeight (k - 1) (PowerSeries.coeff k f)) ∧
      IsHomogeneousWeight k (PowerSeries.coeff k Q₁) ∧
      (2 ≤ k → MvPolynomial.pderiv (1 : PNat) (PowerSeries.coeff k Q₁) = 0) ∧
      PowerSeries.coeff k (jetSubst (totalDerivSeries f) Q₁) =
        PowerSeries.coeff k (P 1 + evolDeriv (totalDerivSeries (P 1)) f) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hδ0 : PowerSeries.coeff 0 (totalDerivSeries f) = 0 := by
          simp [coeff_totalDerivSeries, hf0]
        refine ⟨fun h => by omega, ?_, fun h => by omega, ?_⟩
        · rw [hQ₁0]
          exact isHomogeneousWeight_C _
        · rw [coeff_zero_jetSubst hδ0, hQ₁0, map_add, hP.2.1 1, coeff_evolDeriv,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
            Nat.sub_zero, hf0, map_zero, add_zero]
      · by_cases hk1 : k = 1
        · subst hk1
          have hδ0 : PowerSeries.coeff 0 (totalDerivSeries f) = 0 := by
            simp [coeff_totalDerivSeries, hf0]
          have hQ₁1 : PowerSeries.coeff 1 Q₁ = PowerSeries.coeff 1 (P 1) := by
            simp [Q₁, step, normalFormStep_one]
          refine ⟨fun _ => by rw [hf1]; exact isHomogeneousWeight_zero 0,
            by rw [hQ₁1]; exact (isHomogeneousDeg_zero_iff.mp (hP.1 1)) 1,
            fun h => by omega, ?_⟩
          rw [coeff_jetSubst, Finset.sum_range_succ, Nat.sub_self, coeff_zero_substJetPoly hδ0,
            Finset.sum_range_one, Nat.sub_zero, hQ₁0, hQ₁1]
          have hsub1 : PowerSeries.coeff 1 (substJetPoly (totalDerivSeries f) (riemannCurrent K 1)) =
              0 := by
            have hfact : (Nat.factorial (1 + 1) : K) = 2 := by
              rw [show Nat.factorial (1 + 1) = 2 from rfl]; norm_num
            have hrc : riemannCurrent K 1 =
                MvPolynomial.C ((2 : K)⁻¹ • (PowerSeries.X ^ 2 : CoeffSeries K)) := by
              unfold riemannCurrent; rw [hfact, show (1 + 1 : ℕ) = 2 from rfl]
            rw [hrc, substJetPoly_C hδ0]
            unfold substCoeffSeries
            rw [PowerSeries.coeff_mk, Finset.sum_range_succ', pow_zero, PowerSeries.coeff_one]
            have h10 : (1 : ℕ) ≠ 0 := by decide
            simp only [h10, ↓reduceIte, mul_zero, add_zero, Finset.sum_range_one,
              Nat.zero_add, pow_one, coeff_totalDerivSeries, hf1, map_zero]
          have hev1 : PowerSeries.coeff 1 (evolDeriv (totalDerivSeries (P 1)) f) = 0 := by
            rw [coeff_evolDeriv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
              Finset.sum_range_succ, Nat.sub_self, hf0, map_zero, add_zero,
              Finset.sum_range_one, Nat.sub_zero, hf1, map_zero]
          rw [hsub1, zero_add, map_add, hev1, add_zero]
        · have hk2 : 2 ≤ k := by omega
          let f_prev : FormalJetSeries K :=
            PowerSeries.mk fun n => if n < k then (step n).1 else 0
          have hfp0 : PowerSeries.coeff 0 f_prev = 0 := by
            simp only [f_prev, PowerSeries.coeff_mk]
            have h0lt : 0 < k := by omega
            simp only [h0lt, ↓reduceIte, step, normalFormStep_zero]
          have hfp_deg : IsHomogeneousDeg (-1) f_prev := by
            rw [isHomogeneousDeg_neg_one_iff]
            refine ⟨hfp0, fun n => ?_⟩
            simp only [f_prev, PowerSeries.coeff_mk]
            split_ifs with hlt
            · simpa [f] using (ih (n + 1) hlt).1 (by omega)
            · exact isHomogeneousWeight_zero n
          have hδp0 : PowerSeries.coeff 0 (totalDerivSeries f_prev) = 0 := by
            simp [coeff_totalDerivSeries, hfp0]
          have hδp_deg : IsHomogeneousDeg 0 (totalDerivSeries f_prev) := by
            simpa using isHomogeneousDeg_totalDerivSeries hfp_deg
          let R_k : JetPoly K :=
            PowerSeries.coeff k (P 1) +
              (∑ m ∈ Finset.Ico 1 k,
                evolDerivJet (totalDeriv (PowerSeries.coeff m (P 1)))
                  (PowerSeries.coeff (k - m) f)) -
              (∑ m ∈ Finset.range k,
                PowerSeries.coeff (k - m)
                  (substJetPoly (totalDerivSeries f_prev) (PowerSeries.coeff m Q₁)))
          have hRw : IsHomogeneousWeight k R_k := by
            refine isHomogeneousWeight_sub (isHomogeneousWeight_add ?_ ?_) ?_
            · exact (isHomogeneousDeg_zero_iff.mp (hP.1 1)) k
            · intro s hs
              obtain ⟨m, hm_ico, hms⟩ := support_sum_subset hs
              obtain ⟨hm1, hmk⟩ := Finset.mem_Ico.mp hm_ico
              have hPm : IsHomogeneousWeight (m + 1) (totalDeriv (PowerSeries.coeff m (P 1))) :=
                isHomogeneousWeight_totalDeriv ((isHomogeneousDeg_zero_iff.mp (hP.1 1)) m)
              have hfk : IsHomogeneousWeight (k - m - 1) (PowerSeries.coeff (k - m) f) :=
                (ih (k - m) (by omega)).1 (by omega)
              have hevw := isHomogeneousWeight_evolDerivJet hPm hfk s hms
              omega
            · intro s hs
              obtain ⟨m, hm_range, hms⟩ := support_sum_subset hs
              have hmk : m < k := Finset.mem_range.mp hm_range
              have hQm : IsHomogeneousWeight m (PowerSeries.coeff m Q₁) := (ih m hmk).2.1
              have hsub := isHomogeneousDeg_substJetPoly hδp0 hδp_deg hQm (k - m) s hms
              omega
          let β_k := Classical.choose (exists_hopfDelta_normalForm hk2 hRw)
          have hβ_spec := Classical.choose_spec (exists_hopfDelta_normalForm hk2 hRw)
          have hstep_k : step k = (β_k, R_k + hopfDelta K β_k) := by
            have hfix :
                normalFormStep (P 1) k =
                  (let f_prev' : FormalJetSeries K :=
                    PowerSeries.mk fun n =>
                      if hnk : n < k then (normalFormStep (P 1) n).1 else 0
                  let R_k' : JetPoly K :=
                    PowerSeries.coeff k (P 1) +
                      (∑ m ∈ Finset.attach (Finset.Ico 1 k),
                        evolDerivJet (totalDeriv (PowerSeries.coeff m.1 (P 1)))
                          (normalFormStep (P 1) (k - m.1)).1) -
                      (∑ m ∈ Finset.attach (Finset.range k),
                        PowerSeries.coeff (k - m.1)
                          (substJetPoly (totalDerivSeries f_prev')
                            (normalFormStep (P 1) m.1).2))
                  if hRw' : IsHomogeneousWeight k R_k' then
                    let β_k' := Classical.choose (exists_hopfDelta_normalForm hk2 hRw')
                    (β_k', R_k' + hopfDelta K β_k')
                  else (0, R_k')) := by
              conv_lhs => unfold normalFormStep; rw [WellFounded.fix_eq]
              simp only [hk0, hk1, ↓reduceDIte]
              rfl
            dsimp only [step] at hfix ⊢
            rw [hfix]
            have hf_prev_eq :
                (PowerSeries.mk fun n =>
                  if hnk : n < k then (step n).1 else 0) = f_prev := by
              apply PowerSeries.ext
              intro n
              simp only [f_prev, PowerSeries.coeff_mk]
              by_cases hnk : n < k <;> simp [hnk]
            have hR_eq :
                (PowerSeries.coeff k (P 1) +
                  (∑ m ∈ Finset.attach (Finset.Ico 1 k),
                    evolDerivJet (totalDeriv (PowerSeries.coeff m.1 (P 1)))
                      (step (k - m.1)).1) -
                  (∑ m ∈ Finset.attach (Finset.range k),
                    PowerSeries.coeff (k - m.1)
                      (substJetPoly
                        (totalDerivSeries
                          (PowerSeries.mk fun n =>
                            if hnk : n < k then (step n).1 else 0))
                        (step m.1).2))) = R_k := by
              rw [hf_prev_eq]
              simp only [R_k, f, Q₁, PowerSeries.coeff_mk]
              rw [Finset.sum_attach (Finset.Ico 1 k)
                  (fun m => evolDerivJet (totalDeriv (PowerSeries.coeff m (P 1))) (step (k - m)).1),
                Finset.sum_attach (Finset.range k)
                  (fun m => PowerSeries.coeff (k - m)
                    (substJetPoly (totalDerivSeries f_prev) (step m).2))]
            rw [hR_eq]
            simp only [hRw, ↓reduceDIte]
            rfl
          have hfk_eq : PowerSeries.coeff k f = β_k := by
            simp only [f, PowerSeries.coeff_mk, hstep_k]
          have hQk_eq : PowerSeries.coeff k Q₁ = R_k + hopfDelta K β_k := by
            simp only [Q₁, PowerSeries.coeff_mk, hstep_k]
          refine ⟨fun _ => hfk_eq ▸ hβ_spec.1, ?_, fun _ => hQk_eq ▸ hβ_spec.2, ?_⟩
          · rw [hQk_eq]
            refine isHomogeneousWeight_add hRw ?_
            have hhw := isHomogeneousWeight_hopfDelta hβ_spec.1
            rwa [show k - 1 + 1 = k by omega] at hhw
          · have hδ0 : PowerSeries.coeff 0 (totalDerivSeries f) = 0 := by
              simp [coeff_totalDerivSeries, hf0]
            have hagree : ∀ n < k, PowerSeries.coeff n f = PowerSeries.coeff n f_prev := by
              intro n hn
              simp [f, f_prev, hn]
            have hfpk : PowerSeries.coeff k f_prev = 0 := by
              simp [f_prev]
            rw [coeff_jetSubst, Finset.sum_range_succ, Nat.sub_self, coeff_zero_substJetPoly hδ0,
              hQk_eq]
            have hsum_jet :
                (∑ m ∈ Finset.range k,
                  PowerSeries.coeff (k - m)
                    (substJetPoly (totalDerivSeries f) (PowerSeries.coeff m Q₁))) =
                (∑ m ∈ Finset.range k,
                  PowerSeries.coeff (k - m)
                    (substJetPoly (totalDerivSeries f_prev) (PowerSeries.coeff m Q₁))) +
                evolDerivJet (totalDeriv β_k) (riemannCurrent K 1) := by
              obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
              rw [hr, Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, ← hr, hQ₁0]
              have htail_eq :
                  (∑ m ∈ Finset.range r,
                    PowerSeries.coeff (k - (m + 1))
                      (substJetPoly (totalDerivSeries f) (PowerSeries.coeff (m + 1) Q₁))) =
                  (∑ m ∈ Finset.range r,
                    PowerSeries.coeff (k - (m + 1))
                      (substJetPoly (totalDerivSeries f_prev) (PowerSeries.coeff (m + 1) Q₁))) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                refine coeff_substJetPoly_congr hδ0 hδp0 (n := k - (m + 1))
                  (fun j hj => ?_) _ _ (le_refl _)
                simp only [coeff_totalDerivSeries, hagree j (by omega)]
              rw [htail_eq]
              have hdiff0 := coeff_substJetPoly_riemannCurrent_one_diff hk2 hf0 hfp0 hagree hfpk
              rw [hfk_eq] at hdiff0
              have h1 := eq_add_of_sub_eq hdiff0
              rw [h1]
              abel
            rw [hsum_jet]
            have hev_rhs :
                PowerSeries.coeff k (P 1 + evolDeriv (totalDerivSeries (P 1)) f) =
                PowerSeries.coeff k (P 1) +
                  evolDerivJet (totalDeriv (riemannCurrent K 1)) β_k +
                  ∑ m ∈ Finset.Ico 1 k,
                    evolDerivJet (totalDeriv (PowerSeries.coeff m (P 1)))
                      (PowerSeries.coeff (k - m) f) := by
              rw [map_add, coeff_evolDeriv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
                Finset.sum_range_succ, Nat.sub_self, hf0, map_zero, add_zero]
              have hsplit_ico : Finset.range k = insert 0 (Finset.Ico 1 k) := by
                ext x
                simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
                omega
              have h0not : (0 : ℕ) ∉ Finset.Ico 1 k := by simp
              rw [hsplit_ico, Finset.sum_insert h0not, Nat.sub_zero, coeff_totalDerivSeries,
                hP.2.1 1, hfk_eq]
              have hico_eq :
                  (∑ x ∈ Finset.Ico 1 k,
                    evolDerivJet (PowerSeries.coeff x (totalDerivSeries (P 1)))
                      (PowerSeries.coeff (k - x) f)) =
                  ∑ x ∈ Finset.Ico 1 k,
                    evolDerivJet (totalDeriv (PowerSeries.coeff x (P 1)))
                      (PowerSeries.coeff (k - x) f) := by
                refine Finset.sum_congr rfl fun x _ => by rw [coeff_totalDerivSeries]
              rw [hico_eq, add_assoc]
            rw [hev_rhs]
            simp only [R_k]
            rw [← almBracket_riemannCurrent_one]
            unfold almBracket
            abel
  have hf_deg : IsHomogeneousDeg (-1) f := by
    rw [isHomogeneousDeg_neg_one_iff]
    exact ⟨hf0, fun n => (hstep_props (n + 1)).1 (by omega)⟩
  have hQ₁_deg : IsHomogeneousDeg 0 Q₁ :=
    isHomogeneousDeg_zero_iff.mpr fun k => (hstep_props k).2.1
  have hQ₁_norm : IsInNormalForm Q₁ :=
    ⟨hQ₁_deg, hQ₁0, fun k hk => (hstep_props k).2.2.1 hk⟩
  have hQ₁_cur : jetSubst (totalDerivSeries f) Q₁ =
      P 1 + evolDeriv (totalDerivSeries (P 1)) f :=
    PowerSeries.ext fun k => (hstep_props k).2.2.2
  obtain ⟨g, hg_deg, _, hinv⟩ := exists_conservation_miura_inverse hf_deg
  let δ := totalDerivSeries f
  let δ' := totalDerivSeries g
  have hδ0 : PowerSeries.coeff 0 δ = 0 := by simp [δ, coeff_totalDerivSeries, hf0]
  obtain ⟨hg0, _⟩ := isHomogeneousDeg_neg_one_iff.mp hg_deg
  have hδ'0 : PowerSeries.coeff 0 δ' = 0 := by simp [δ', coeff_totalDerivSeries, hg0]
  have hδ'deg : IsHomogeneousDeg 0 δ' := by simpa using isHomogeneousDeg_totalDerivSeries hg_deg
  let Q : ℕ → FormalJetSeries K := fun d =>
    jetSubst δ' (P d + evolDeriv (totalDerivSeries (P d)) f)
  have hQ_cur : ∀ d : ℕ,
      jetSubst δ (Q d) = P d + evolDeriv (totalDerivSeries (P d)) f := by
    intro d
    simp only [Q]
    rw [jetSubst_jetSubst hδ0 hδ'0, show δ + jetSubst δ δ' = 0 from hinv, jetSubst_zero_disp]
  have hQ_one : Q 1 = Q₁ :=
    jetSubst_injective hδ0 ((hQ_cur 1).trans hQ₁_cur.symm)
  have hQ_deg : ∀ d : ℕ, IsHomogeneousDeg 0 (Q d) := by
    intro d
    refine isHomogeneousDeg_jetSubst hδ'0 hδ'deg ?_
    intro k s hs
    rw [map_add] at hs
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs1 | hs2
    · exact hP.1 d k s hs1
    · have hPtd : IsHomogeneousDeg 1 (totalDerivSeries (P d)) := by
        simpa using isHomogeneousDeg_totalDerivSeries (hP.1 d)
      have hevd := isHomogeneousDeg_evolDeriv hPtd hf_deg k s hs2
      omega
  have hQ_zero : ∀ d : ℕ, PowerSeries.coeff 0 (Q d) = riemannCurrent K d := by
    intro d
    simp only [Q]
    rw [coeff_zero_jetSubst hδ'0, map_add, hP.2.1 d, coeff_evolDeriv,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Nat.sub_zero, hf0, map_zero, add_zero]
  have hQ_miura : ∀ d : ℕ,
      MiuraTransformsFlow δ (totalDerivSeries (P d)) (totalDerivSeries (Q d)) := by
    intro d
    refine (miuraTransformsFlow_totalDerivSeries_iff (hP.1 d) (hQ_deg d) ?_ hf_deg).mpr
      (hQ_cur d)
    rw [hP.2.1 d, hQ_zero d]
  have hQ_comm : ∀ d₁ d₂ : ℕ,
      FlowsCommute (totalDerivSeries (Q d₁)) (totalDerivSeries (Q d₂)) := by
    intro d₁ d₂
    exact (miuraTransformsFlow_commute_iff (hQ_miura d₁) (hQ_miura d₂)).mp (hP.2.2 d₁ d₂)
  exact ⟨Q, ⟨hQ_deg, hQ_zero, hQ_comm⟩, hQ_one.symm ▸ hQ₁_norm, ⟨f, hf_deg, hQ_miura⟩⟩

end NormalFormReduction

end ConservationLaws

end


