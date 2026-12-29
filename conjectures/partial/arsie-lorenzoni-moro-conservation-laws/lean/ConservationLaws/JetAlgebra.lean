module

public import ConservationLaws.Statement
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ConservationLaws

section Derivations

variable {K : Type*} [CommRing K]

@[simp]
lemma coeff_uDeriv (P : JetPoly K) (s : PNat →₀ ℕ) :
    (uDeriv K P).coeff s = PowerSeries.derivative (P.coeff s) :=
  rfl

@[simp]
lemma uDeriv_monomial (s : PNat →₀ ℕ) (f : CoeffSeries K) :
    uDeriv K (MvPolynomial.monomial s f) =
      MvPolynomial.monomial s (PowerSeries.derivative f) :=
  uDerivLinear_monomial s f

@[simp]
lemma uDeriv_C (f : CoeffSeries K) :
    uDeriv K (MvPolynomial.C f) = MvPolynomial.C (PowerSeries.derivative f) :=
  uDerivLinear_monomial 0 f

@[simp]
lemma uDeriv_X (j : PNat) :
    uDeriv K (MvPolynomial.X j) = 0 := by
  rw [MvPolynomial.X, uDeriv_monomial, PowerSeries.derivative_one, map_zero]

lemma derivation_jet_ext {D₁ D₂ : Derivation K (JetPoly K) (JetPoly K)}
    (hC : ∀ f : CoeffSeries K, D₁ (MvPolynomial.C f) = D₂ (MvPolynomial.C f))
    (hX : ∀ j : PNat, D₁ (MvPolynomial.X j) = D₂ (MvPolynomial.X j)) :
    D₁ = D₂ := by
  apply Derivation.ext
  intro P
  induction P using MvPolynomial.induction_on with
  | C f => exact hC f
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [Derivation.leibniz, smul_eq_mul, hP, hX j]

def derivationCommutator {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ : Derivation R A A) : Derivation R A A where
  toLinearMap := D₁.toLinearMap ∘ₗ D₂.toLinearMap - D₂.toLinearMap ∘ₗ D₁.toLinearMap
  map_one_eq_zero' := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.map_one_eq_zero, map_zero, sub_self]
  leibniz' a b := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
      Derivation.leibniz, smul_eq_mul, map_add]
    ring

@[simp]
lemma derivationCommutator_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D₁ D₂ : Derivation R A A) (a : A) :
    derivationCommutator D₁ D₂ a = D₁ (D₂ a) - D₂ (D₁ a) :=
  rfl

@[simp]
lemma totalDeriv_C (f : CoeffSeries K) :
    totalDeriv (MvPolynomial.C f : JetPoly K) =
      MvPolynomial.C (PowerSeries.derivative f) * MvPolynomial.X 1 := by
  change (MvPolynomial.X (1 : PNat) : JetPoly K) * uDeriv K (MvPolynomial.C f) +
    MvPolynomial.mkDerivation (CoeffSeries K)
      (fun j : PNat => (MvPolynomial.X (j + 1) : JetPoly K)) (MvPolynomial.C f) = _
  rw [uDeriv_C, MvPolynomial.derivation_C, add_zero, mul_comm]

@[simp]
lemma totalDeriv_X (j : PNat) :
    totalDeriv (MvPolynomial.X j : JetPoly K) = MvPolynomial.X (j + 1) := by
  change (MvPolynomial.X (1 : PNat) : JetPoly K) * uDeriv K (MvPolynomial.X j) +
    MvPolynomial.mkDerivation (CoeffSeries K)
      (fun i : PNat => (MvPolynomial.X (i + 1) : JetPoly K)) (MvPolynomial.X j) = _
  rw [uDeriv_X, mul_zero, zero_add, MvPolynomial.mkDerivation_X]

lemma iterate_totalDeriv_X (n : ℕ) (j : PNat) :
    (totalDeriv : JetPoly K → JetPoly K)^[n] (MvPolynomial.X j) =
      MvPolynomial.X ⟨(j : ℕ) + n, Nat.add_pos_left j.pos n⟩ := by
  induction n generalizing j with
  | zero =>
    have hj : (⟨(j : ℕ) + 0, Nat.add_pos_left j.pos 0⟩ : PNat) = j :=
      PNat.eq (Nat.add_zero _)
    rw [Function.iterate_zero_apply, hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply, totalDeriv_X, ih]
    congr 1
    apply PNat.eq
    change ((j : ℕ) + 1) + n = (j : ℕ) + (n + 1)
    omega

@[simp]
lemma evolDerivJet_C (Q : JetPoly K) (f : CoeffSeries K) :
    evolDerivJet Q (MvPolynomial.C f) = Q * MvPolynomial.C (PowerSeries.derivative f) := by
  change Q * uDeriv K (MvPolynomial.C f) +
    MvPolynomial.mkDerivation (CoeffSeries K)
      (fun j : PNat => ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q))
      (MvPolynomial.C f) = _
  rw [uDeriv_C, MvPolynomial.derivation_C, add_zero]

@[simp]
lemma evolDerivJet_X (Q : JetPoly K) (j : PNat) :
    evolDerivJet Q (MvPolynomial.X j) =
      (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q := by
  change Q * uDeriv K (MvPolynomial.X j) +
    MvPolynomial.mkDerivation (CoeffSeries K)
      (fun i : PNat => ((totalDeriv : JetPoly K → JetPoly K)^[(i : ℕ)] Q))
      (MvPolynomial.X j) = _
  rw [uDeriv_X, mul_zero, zero_add, MvPolynomial.mkDerivation_X]

lemma evolDerivJet_X_one :
    evolDerivJet (MvPolynomial.X (1 : PNat) : JetPoly K) = totalDeriv := by
  apply derivation_jet_ext
  · intro f
    rw [evolDerivJet_C, totalDeriv_C, mul_comm]
  · intro j
    rw [evolDerivJet_X, totalDeriv_X, iterate_totalDeriv_X]
    congr 1
    apply PNat.eq
    change 1 + (j : ℕ) = (j : ℕ) + 1
    omega

lemma mkDerivation_eq_sum_pderiv {R σ : Type*} [CommRing R] [DecidableEq σ]
    (g : σ → MvPolynomial σ R) (P : MvPolynomial σ R) {S : Finset σ}
    (hS : P.vars ⊆ S) :
    MvPolynomial.mkDerivation R g P = ∑ i ∈ S, g i * MvPolynomial.pderiv i P := by
  have hsum_apply : ∀ (T : Finset σ) (Q : MvPolynomial σ R),
      (∑ i ∈ T, g i • MvPolynomial.pderiv i) Q = ∑ i ∈ T, g i * MvPolynomial.pderiv i Q := by
    intro T Q
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change g a * MvPolynomial.pderiv a Q + (∑ i ∈ s, g i • MvPolynomial.pderiv i) Q = _
      rw [ih]
  let D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
    ∑ i ∈ S, g i • MvPolynomial.pderiv i
  have hD : MvPolynomial.mkDerivation R g P = D₂ P := by
    apply MvPolynomial.derivation_eq_of_forall_mem_vars
    intro j hj
    have hjS : j ∈ S := hS hj
    rw [MvPolynomial.mkDerivation_X]
    change _ = (∑ i ∈ S, g i • MvPolynomial.pderiv i) (MvPolynomial.X j)
    rw [hsum_apply]
    have hterm : ∀ i ∈ S, g i * MvPolynomial.pderiv i (MvPolynomial.X j) =
        if j = i then g i else 0 := by
      intro i _
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with hij
      · exact mul_one _
      · exact mul_zero _
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp only [hjS, ↓reduceIte]
  rw [hD, hsum_apply]

lemma evolDerivJet_eq_sum_pderiv (Q P : JetPoly K) :
    evolDerivJet Q P =
      Q * uDeriv K P +
        ∑ j ∈ P.vars,
          ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q) * MvPolynomial.pderiv j P := by
  change Q * uDeriv K P +
    MvPolynomial.mkDerivation (CoeffSeries K)
      (fun j : PNat => ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q)) P = _
  rw [mkDerivation_eq_sum_pderiv _ P Finset.Subset.rfl]

lemma uDeriv_totalDeriv_comm (P : JetPoly K) :
    uDeriv K (totalDeriv P) = totalDeriv (uDeriv K P) := by
  suffices h : derivationCommutator (uDeriv K) (totalDeriv (K := K)) = 0 by
    exact sub_eq_zero.mp (congr($h P))
  apply derivation_jet_ext
  · intro f
    simp only [derivationCommutator_apply, totalDeriv_C, uDeriv_C, Derivation.leibniz,
      smul_eq_mul, uDeriv_X, mul_zero]
    change _ = (0 : JetPoly K)
    ring
  · intro j
    simp only [derivationCommutator_apply, totalDeriv_X, uDeriv_X, map_zero, sub_self]
    rfl

lemma uDeriv_iterate_totalDeriv_comm (n : ℕ) (P : JetPoly K) :
    uDeriv K ((totalDeriv : JetPoly K → JetPoly K)^[n] P) =
      (totalDeriv : JetPoly K → JetPoly K)^[n] (uDeriv K P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', uDeriv_totalDeriv_comm, ih]

lemma totalDeriv_evolDerivJet_comm (Q P : JetPoly K) :
    totalDeriv (evolDerivJet Q P) = evolDerivJet Q (totalDeriv P) := by
  suffices h : derivationCommutator (totalDeriv (K := K)) (evolDerivJet Q) = 0 by
    exact sub_eq_zero.mp (congr($h P))
  apply derivation_jet_ext
  · intro f
    simp only [derivationCommutator_apply, evolDerivJet_C, totalDeriv_C, Derivation.leibniz,
      smul_eq_mul, evolDerivJet_X]
    change _ = (0 : JetPoly K)
    have h1 : (1 : PNat).val = 1 := rfl
    rw [h1, Function.iterate_one]
    ring
  · intro j
    simp only [derivationCommutator_apply, evolDerivJet_X, totalDeriv_X]
    have h1 : (j + 1 : PNat).val = (j : ℕ) + 1 := rfl
    rw [h1, Function.iterate_succ_apply', sub_self]
    rfl

lemma iterate_totalDeriv_evolDerivJet_comm (n : ℕ) (Q P : JetPoly K) :
    (totalDeriv : JetPoly K → JetPoly K)^[n] (evolDerivJet Q P) =
      evolDerivJet Q ((totalDeriv : JetPoly K → JetPoly K)^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, totalDeriv_evolDerivJet_comm]

lemma evolDerivJet_add_left (Q₁ Q₂ P : JetPoly K) :
    evolDerivJet (Q₁ + Q₂) P = evolDerivJet Q₁ P + evolDerivJet Q₂ P := by
  suffices h : evolDerivJet (Q₁ + Q₂) = evolDerivJet Q₁ + evolDerivJet Q₂ by
    exact congr($h P)
  apply derivation_jet_ext
  · intro f
    change _ = evolDerivJet Q₁ (MvPolynomial.C f) + evolDerivJet Q₂ (MvPolynomial.C f)
    simp only [evolDerivJet_C, add_mul]
  · intro j
    change _ = evolDerivJet Q₁ (MvPolynomial.X j) + evolDerivJet Q₂ (MvPolynomial.X j)
    simp only [evolDerivJet_X]
    clear * -
    induction (j : ℕ) with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_add]

lemma evolDerivJet_zero_left (P : JetPoly K) :
    evolDerivJet (0 : JetPoly K) P = 0 := by
  suffices h : evolDerivJet (0 : JetPoly K) = 0 by
    exact congr($h P)
  apply derivation_jet_ext
  · intro f
    rw [evolDerivJet_C, zero_mul]
    rfl
  · intro j
    rw [evolDerivJet_X]
    change (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] 0 = 0
    induction (j : ℕ) with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

lemma evolDerivJet_neg_left (Q P : JetPoly K) :
    evolDerivJet (-Q) P = -evolDerivJet Q P := by
  rw [eq_neg_iff_add_eq_zero, ← evolDerivJet_add_left, neg_add_cancel, evolDerivJet_zero_left]

lemma evolDerivJet_sub_left (Q₁ Q₂ P : JetPoly K) :
    evolDerivJet (Q₁ - Q₂) P = evolDerivJet Q₁ P - evolDerivJet Q₂ P := by
  rw [sub_eq_add_neg, evolDerivJet_add_left, evolDerivJet_neg_left, sub_eq_add_neg]

lemma evolDerivJet_commutator (Q₁ Q₂ P : JetPoly K) :
    evolDerivJet Q₁ (evolDerivJet Q₂ P) - evolDerivJet Q₂ (evolDerivJet Q₁ P) =
      evolDerivJet (evolDerivJet Q₁ Q₂ - evolDerivJet Q₂ Q₁) P := by
  suffices h : derivationCommutator (evolDerivJet Q₁) (evolDerivJet Q₂) =
      evolDerivJet (evolDerivJet Q₁ Q₂ - evolDerivJet Q₂ Q₁) by
    exact congr($h P)
  apply derivation_jet_ext
  · intro f
    simp only [derivationCommutator_apply, evolDerivJet_C, Derivation.leibniz, smul_eq_mul]
    ring
  · intro j
    simp only [derivationCommutator_apply, evolDerivJet_X]
    rw [← iterate_totalDeriv_evolDerivJet_comm, ← iterate_totalDeriv_evolDerivJet_comm]
    clear * -
    induction (j : ℕ) with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← map_sub, ih]

lemma uDeriv_evolDerivJet (Q P : JetPoly K) :
    uDeriv K (evolDerivJet Q P) =
      evolDerivJet (uDeriv K Q) P + evolDerivJet Q (uDeriv K P) := by
  suffices h : derivationCommutator (uDeriv K) (evolDerivJet Q) = evolDerivJet (uDeriv K Q) by
    have hP := congr($h P)
    rw [derivationCommutator_apply] at hP
    rw [← hP, sub_add_cancel]
  apply derivation_jet_ext
  · intro f
    simp only [derivationCommutator_apply, evolDerivJet_C, uDeriv_C, Derivation.leibniz,
      smul_eq_mul]
    ring
  · intro j
    simp only [derivationCommutator_apply, evolDerivJet_X, uDeriv_X, map_zero, sub_zero,
      uDeriv_iterate_totalDeriv_comm]

end Derivations

section GradingAndKernel

variable {K : Type*} [CommRing K]

lemma diffWeight_zero : diffWeight 0 = 0 := by
  simp [diffWeight]

lemma diffWeight_add (s t : PNat →₀ ℕ) :
    diffWeight (s + t) = diffWeight s + diffWeight t := by
  unfold diffWeight
  exact Finsupp.sum_add_index' (fun _ => Nat.mul_zero _) (fun _ _ _ => Nat.mul_add _ _ _)

lemma derivLength_zero : derivLength 0 = 0 := by
  simp [derivLength]

lemma derivLength_add (s t : PNat →₀ ℕ) :
    derivLength (s + t) = derivLength s + derivLength t := by
  unfold derivLength
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

@[simp]
lemma diffWeight_single (j : PNat) (m : ℕ) :
    diffWeight (Finsupp.single j m) = (j : ℕ) * m := by
  unfold diffWeight
  exact Finsupp.sum_single_index (Nat.mul_zero _)

@[simp]
lemma derivLength_single (j : PNat) (m : ℕ) :
    derivLength (Finsupp.single j m) = m := by
  unfold derivLength
  exact Finsupp.sum_single_index rfl

lemma diffWeight_eq_zero_iff {s : PNat →₀ ℕ} :
    diffWeight s = 0 ↔ s = 0 := by
  constructor
  · intro h
    ext j
    change s j = 0
    by_contra hj
    have hmem : j ∈ s.support := Finsupp.mem_support_iff.mpr hj
    have hle : (j : ℕ) * s j ≤ diffWeight s :=
      Finset.single_le_sum (f := fun i : PNat => (i : ℕ) * s i) (fun _ _ => Nat.zero_le _) hmem
    have hpos : 0 < (j : ℕ) * s j := Nat.mul_pos j.pos (Nat.pos_of_ne_zero hj)
    omega
  · rintro rfl
    exact diffWeight_zero

lemma derivLength_eq_zero_iff {s : PNat →₀ ℕ} :
    derivLength s = 0 ↔ s = 0 := by
  constructor
  · intro h
    ext j
    change s j = 0
    by_contra hj
    have hmem : j ∈ s.support := Finsupp.mem_support_iff.mpr hj
    have hle : s j ≤ derivLength s :=
      Finset.single_le_sum (f := fun i : PNat => s i) (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl
    exact derivLength_zero

lemma isHomogeneousWeight_zero (w : ℕ) :
    IsHomogeneousWeight w (0 : JetPoly K) := by
  intro s hs
  simp at hs

lemma isHomogeneousWeight_C (f : CoeffSeries K) :
    IsHomogeneousWeight 0 (MvPolynomial.C f : JetPoly K) := by
  intro s hs
  rw [MvPolynomial.C_apply] at hs
  have hs0 : s = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  rw [hs0, diffWeight_zero]

lemma isHomogeneousWeight_X (j : PNat) :
    IsHomogeneousWeight (j : ℕ) (MvPolynomial.X j : JetPoly K) := by
  intro s hs
  rw [MvPolynomial.X] at hs
  have hs1 : s = Finsupp.single j 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hs)
  rw [hs1, diffWeight_single, Nat.mul_one]

lemma isHomogeneousWeight_add {w : ℕ} {P Q : JetPoly K}
    (hP : IsHomogeneousWeight w P) (hQ : IsHomogeneousWeight w Q) :
    IsHomogeneousWeight w (P + Q) := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsP | hsQ
  · exact hP s hsP
  · exact hQ s hsQ

lemma isHomogeneousWeight_neg {w : ℕ} {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight w (-P) := by
  intro s hs
  rw [MvPolynomial.mem_support_iff] at hs
  have hsP : s ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hs
    change -(P.coeff s) = 0
    rw [h0, neg_zero]
  exact hP s hsP

lemma isHomogeneousWeight_sub {w : ℕ} {P Q : JetPoly K}
    (hP : IsHomogeneousWeight w P) (hQ : IsHomogeneousWeight w Q) :
    IsHomogeneousWeight w (P - Q) := by
  rw [sub_eq_add_neg]
  exact isHomogeneousWeight_add hP (isHomogeneousWeight_neg hQ)

lemma isHomogeneousWeight_sum {ι : Type*} (S : Finset ι) (f : ι → JetPoly K) (w : ℕ)
    (hf : ∀ i ∈ S, IsHomogeneousWeight w (f i)) :
    IsHomogeneousWeight w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isHomogeneousWeight_zero w
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogeneousWeight_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHomogeneousWeight_mul {w₁ w₂ : ℕ} {P Q : JetPoly K}
    (hP : IsHomogeneousWeight w₁ P) (hQ : IsHomogeneousWeight w₂ Q) :
    IsHomogeneousWeight (w₁ + w₂) (P * Q) := by
  intro u hu
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hu
  obtain ⟨st, hst, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hP1 : st.1 ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hQ2 : st.2 ∈ Q.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← Finset.mem_antidiagonal.mp hst, diffWeight_add, hP _ hP1, hQ _ hQ2]

lemma isHomogeneousWeight_uDeriv {w : ℕ} {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight w (uDeriv K P) := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_uDeriv] at hs
  have hsP : s ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, map_zero] at hs
    exact hs rfl
  exact hP s hsP

lemma isHomogeneousWeight_totalDeriv {w : ℕ} {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight (w + 1) (totalDeriv P) := by
  rw [← evolDerivJet_X_one, evolDerivJet_eq_sum_pderiv]
  refine isHomogeneousWeight_add ?_ ?_
  · have h1 := isHomogeneousWeight_mul (isHomogeneousWeight_X (1 : PNat))
      (isHomogeneousWeight_uDeriv hP)
    simpa [Nat.add_comm] using h1
  · refine isHomogeneousWeight_sum P.vars _ (w + 1) ?_
    intro j _
    rw [iterate_totalDeriv_X]
    intro u hu
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hu
    obtain ⟨st, hst, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h1 : st.1 ∈ (MvPolynomial.X (⟨(1 : ℕ) + (j : ℕ), by positivity⟩ : PNat) : JetPoly K).support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : st.2 ∈ (MvPolynomial.pderiv j P).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hw1 : diffWeight st.1 = 1 + (j : ℕ) := isHomogeneousWeight_X _ _ h1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at h2
    have h2P : st.2 + Finsupp.single j 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at h2
      exact h2 rfl
    have hw2 := hP _ h2P
    rw [diffWeight_add, diffWeight_single, Nat.mul_one] at hw2
    rw [← Finset.mem_antidiagonal.mp hst, diffWeight_add, hw1]
    omega

lemma isHomogeneousWeight_iterate_totalDeriv {w : ℕ} (n : ℕ) {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    IsHomogeneousWeight (w + n) ((totalDeriv : JetPoly K → JetPoly K)^[n] P) := by
  induction n with
  | zero => simpa using hP
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact isHomogeneousWeight_totalDeriv ih

lemma isHomogeneousWeight_evolDerivJet {wQ wP : ℕ} {Q P : JetPoly K}
    (hQ : IsHomogeneousWeight (wQ + 1) Q) (hP : IsHomogeneousWeight wP P) :
    IsHomogeneousWeight (wQ + wP + 1) (evolDerivJet Q P) := by
  rw [evolDerivJet_eq_sum_pderiv]
  refine isHomogeneousWeight_add ?_ ?_
  · have hm := isHomogeneousWeight_mul hQ (isHomogeneousWeight_uDeriv hP)
    simpa [Nat.add_right_comm] using hm
  · refine isHomogeneousWeight_sum P.vars _ (wQ + wP + 1) ?_
    intro j _ u hu
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hu
    obtain ⟨st, hst, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h1 : st.1 ∈ ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] Q).support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have h2 : st.2 ∈ (MvPolynomial.pderiv j P).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have hw1 : diffWeight st.1 = wQ + 1 + (j : ℕ) :=
      isHomogeneousWeight_iterate_totalDeriv (j : ℕ) hQ _ h1
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at h2
    have h2P : st.2 + Finsupp.single j 1 ∈ P.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      rw [h0, zero_mul] at h2
      exact h2 rfl
    have hw2 := hP _ h2P
    rw [diffWeight_add, diffWeight_single, Nat.mul_one] at hw2
    rw [← Finset.mem_antidiagonal.mp hst, diffWeight_add, hw1]
    omega

lemma constantCoeff_of_isHomogeneousWeight_pos {w : ℕ} (hw : 0 < w) {P : JetPoly K}
    (hP : IsHomogeneousWeight w P) :
    MvPolynomial.constantCoeff P = 0 := by
  change P.coeff 0 = 0
  by_contra hne
  have hmem : (0 : PNat →₀ ℕ) ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hw0 := hP 0 hmem
  rw [diffWeight_zero] at hw0
  omega

lemma constantCoeff_totalDeriv (P : JetPoly K) :
    MvPolynomial.constantCoeff (totalDeriv P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C f =>
    rw [totalDeriv_C, map_mul, MvPolynomial.constantCoeff_X, mul_zero]
  | add P Q hP hQ =>
    rw [map_add, map_add, hP, hQ, add_zero]
  | mul_X P j _ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      totalDeriv_X, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X,
      mul_zero, zero_mul, add_zero]

lemma constantCoeff_evolDerivJet_totalDeriv (A B : JetPoly K) :
    MvPolynomial.constantCoeff (evolDerivJet (totalDeriv A) B) = 0 := by
  rw [evolDerivJet_eq_sum_pderiv, map_add, map_mul, constantCoeff_totalDeriv, zero_mul,
    zero_add, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul]
  have hiter : (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (totalDeriv A) =
      totalDeriv ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] A) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hiter, constantCoeff_totalDeriv, zero_mul]

lemma totalDeriv_eq_zero_of_constantCoeff_eq_zero [NoZeroDivisors K] [CharZero K] {P : JetPoly K}
    (h0 : MvPolynomial.constantCoeff P = 0) (hd : totalDeriv P = 0) :
    P = 0 := by
  by_contra hP
  have hvars : P.vars.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
      apply MvPolynomial.ext
      intro s
      rw [MvPolynomial.coeff_C]
      split_ifs with hs
      · subst hs
        rfl
      · by_contra hne
        have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hjv : j ∈ P.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨s, hmem, hj⟩
        rw [hempty] at hjv
        exact Finset.notMem_empty j hjv
    rw [h0, map_zero] at hC
    exact hP hC
  let jmax : PNat := P.vars.max' hvars
  have hjmax_mem : jmax ∈ P.vars := Finset.max'_mem P.vars hvars
  have hjmax_ex : ∃ s ∈ P.support, jmax ∈ s.support := by
    rwa [MvPolynomial.mem_vars_iff_mem_support] at hjmax_mem
  obtain ⟨s, hsP, hsjmax⟩ := hjmax_ex
  have hs_le : ∀ j ∈ P.vars, j ≤ jmax := fun j hj => Finset.le_max' P.vars j hj
  have hs_succ : s (jmax + 1) = 0 := by
    by_contra hne
    have hv : jmax + 1 ∈ P.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨s, hsP, Finsupp.mem_support_iff.mpr hne⟩
    have hle := hs_le (jmax + 1) hv
    exact Nat.not_succ_le_self (jmax : ℕ) hle
  let s' : PNat →₀ ℕ := s - Finsupp.single jmax 1 + Finsupp.single (jmax + 1) 1
  have hs'_succ : s' (jmax + 1) = 1 := by
    simp only [s', add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, hs_succ]
    have hne : jmax + 1 ≠ jmax := by
      intro heq
      have hval := congrArg PNat.val heq
      change (jmax : ℕ) + 1 = (jmax : ℕ) at hval
      omega
    rw [Finsupp.single_eq_of_ne hne]
    rfl
  have hcoeff0 : (totalDeriv P).coeff s' = 0 := by
    rw [hd]
    rfl
  have htd_eq : totalDeriv P =
      MvPolynomial.X 1 * uDeriv K P +
        ∑ j ∈ P.vars,
          ((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (MvPolynomial.X 1)) *
            MvPolynomial.pderiv j P := by
    conv_lhs => rw [← evolDerivJet_X_one]
    exact evolDerivJet_eq_sum_pderiv _ _
  have htd_decomp :
      (totalDeriv P).coeff s' =
        (MvPolynomial.X 1 * uDeriv K P).coeff s' +
          (∑ j ∈ P.vars,
            (((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (MvPolynomial.X 1)) *
              MvPolynomial.pderiv j P)).coeff s' := by
    rw [htd_eq]
    rfl
  rw [htd_decomp] at hcoeff0
  have hfirst : (MvPolynomial.X 1 * uDeriv K P).coeff s' = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with h1
    · by_contra hne
      rw [coeff_uDeriv] at hne
      let t₁ : PNat →₀ ℕ := s' - Finsupp.single 1 1
      have ht_mem : t₁ ∈ P.support := by
        rw [MvPolynomial.mem_support_iff]
        intro hzero
        rw [hzero, map_zero] at hne
        exact hne rfl
      have h1ne : jmax + 1 ≠ (1 : PNat) := by
        intro heq
        have hval := congrArg PNat.val heq
        change (jmax : ℕ) + 1 = 1 at hval
        exact Nat.ne_of_gt jmax.pos (by omega)
      have hv_succ : t₁ (jmax + 1) = 1 := by
        simp only [t₁, Finsupp.tsub_apply, hs'_succ]
        rw [Finsupp.single_eq_of_ne h1ne, Nat.sub_zero]
      have hv : jmax + 1 ∈ P.vars := by
        rw [MvPolynomial.mem_vars_iff_mem_support]
        exact ⟨t₁, ht_mem, Finsupp.mem_support_iff.mpr (by omega)⟩
      exact Nat.not_succ_le_self (jmax : ℕ) (hs_le _ hv)
    · rfl
  rw [hfirst, zero_add, MvPolynomial.coeff_sum] at hcoeff0
  have hsum : ∑ j ∈ P.vars,
      (((totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (MvPolynomial.X 1)) *
        MvPolynomial.pderiv j P).coeff s' =
      (MvPolynomial.X (jmax + 1) * MvPolynomial.pderiv jmax P).coeff s' := by
    rw [Finset.sum_eq_single jmax]
    · congr 2
      rw [iterate_totalDeriv_X]
      congr 1
      apply congrArg MvPolynomial.X
      apply PNat.eq
      change 1 + (jmax : ℕ) = (jmax : ℕ) + 1
      omega
    · intro j hjv hjne
      have hiter : (totalDeriv : JetPoly K → JetPoly K)^[(j : ℕ)] (MvPolynomial.X 1) =
          MvPolynomial.X (j + 1) := by
        rw [iterate_totalDeriv_X]
        apply congrArg MvPolynomial.X
        apply PNat.eq
        change 1 + (j : ℕ) = (j : ℕ) + 1
        omega
      rw [hiter, MvPolynomial.coeff_X_mul']
      split_ifs with hmem
      · by_contra hne
        rw [MvPolynomial.coeff_pderiv] at hne
        let t₂ : PNat →₀ ℕ := s' - Finsupp.single (j + 1) 1 + Finsupp.single j 1
        have ht_mem : t₂ ∈ P.support := by
          rw [MvPolynomial.mem_support_iff]
          intro hzero
          rw [hzero, zero_mul] at hne
          exact hne rfl
        have hjlt : (j : ℕ) < (jmax : ℕ) :=
          lt_of_le_of_ne (hs_le j hjv) (fun h => hjne (PNat.eq h))
        have hne1 : j + 1 ≠ jmax + 1 := by
          intro heq
          have hv := congrArg PNat.val heq
          change (j : ℕ) + 1 = (jmax : ℕ) + 1 at hv
          omega
        have hne2 : j ≠ jmax + 1 := by
          intro heq
          have hv := congrArg PNat.val heq
          change (j : ℕ) = (jmax : ℕ) + 1 at hv
          omega
        have hv_succ : t₂ (jmax + 1) = 1 := by
          simp only [t₂, add_apply, Finsupp.tsub_apply, hs'_succ]
          rw [Finsupp.single_eq_of_ne (Ne.symm hne1), Finsupp.single_eq_of_ne (Ne.symm hne2)]
          rfl
        have hv : jmax + 1 ∈ P.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨t₂, ht_mem, Finsupp.mem_support_iff.mpr (by omega)⟩
        exact Nat.not_succ_le_self (jmax : ℕ) (hs_le _ hv)
      · rfl
    · intro hnot
      exact False.elim (hnot hjmax_mem)
  rw [hsum, MvPolynomial.coeff_X_mul'] at hcoeff0
  have hmem_succ : jmax + 1 ∈ s'.support := Finsupp.mem_support_iff.mpr (by omega)
  simp only [hmem_succ, ↓reduceIte] at hcoeff0
  have hsub_succ : s' - Finsupp.single (jmax + 1) 1 = s - Finsupp.single jmax 1 := by
    simp only [s', add_tsub_cancel_right]
  have hadd_jmax : s - Finsupp.single jmax 1 + Finsupp.single jmax 1 = s := by
    apply tsub_add_cancel_of_le
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsjmax)
  rw [hsub_succ, MvPolynomial.coeff_pderiv, hadd_jmax, ← Nat.cast_add_one] at hcoeff0
  have hm_pos : 0 < s jmax := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsjmax)
  have hsub1 : (s - Finsupp.single jmax 1 : PNat →₀ ℕ) jmax + 1 = s jmax := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  rw [hsub1] at hcoeff0
  have hPs : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hsP
  obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k (P.coeff s) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPs
    apply PowerSeries.ext
    intro n
    rw [hall n, map_zero]
  have hk0 := congrArg (PowerSeries.coeff k) hcoeff0
  have hsc : P.coeff s * ((s jmax : ℕ) : CoeffSeries K) = (s jmax : K) • P.coeff s := by
    apply PowerSeries.ext
    intro n
    simp [mul_comm]
  rw [hsc, PowerSeries.coeff_smul, smul_eq_mul, map_zero] at hk0
  rcases mul_eq_zero.mp hk0 with hm0 | hck0
  · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)) hm0
  · exact hk hck0

theorem ker_totalDeriv_iff [NoZeroDivisors K] [CharZero K] {P : JetPoly K} :
    totalDeriv P = 0 ↔ ∃ c : K, P = MvPolynomial.C (PowerSeries.C c) := by
  have hadd_coeff : ∀ (A B : JetPoly K) (s : PNat →₀ ℕ), (A + B).coeff s = A.coeff s + B.coeff s :=
    fun _ _ _ => rfl
  constructor
  · intro hd
    let f₀ : CoeffSeries K := MvPolynomial.constantCoeff P
    have hsub0 : MvPolynomial.constantCoeff (P - MvPolynomial.C f₀) = 0 := by
      simp [f₀]
    have h1_supp : (1 : PNat) ∈ (Finsupp.single (1 : PNat) 1).support := by
      simp
    have hdf₀ : PowerSeries.derivative f₀ = 0 := by
      have h1 : totalDeriv P = totalDeriv (MvPolynomial.C f₀) +
          totalDeriv (P - MvPolynomial.C f₀) := by
        rw [← map_add, add_sub_cancel]
      rw [hd, totalDeriv_C] at h1
      have hc : (totalDeriv (P - MvPolynomial.C f₀)).coeff (Finsupp.single 1 1) = 0 := by
        have htd_eq : totalDeriv (P - MvPolynomial.C f₀) =
            MvPolynomial.X 1 * uDeriv K (P - MvPolynomial.C f₀) +
              ∑ j ∈ (P - MvPolynomial.C f₀).vars,
                ((totalDeriv : JetPoly K → JetPoly K)^[(j.val)] (MvPolynomial.X 1)) *
                  MvPolynomial.pderiv j (P - MvPolynomial.C f₀) := by
          conv_lhs => rw [← evolDerivJet_X_one]
          exact evolDerivJet_eq_sum_pderiv _ _
        rw [htd_eq, hadd_coeff]
        have ha : (MvPolynomial.X 1 * uDeriv K (P - MvPolynomial.C f₀)).coeff
            (Finsupp.single 1 1) = 0 := by
          rw [MvPolynomial.coeff_X_mul']
          simp only [h1_supp, ↓reduceIte, tsub_self, coeff_uDeriv]
          change PowerSeries.derivative (MvPolynomial.constantCoeff (P - MvPolynomial.C f₀)) = 0
          rw [hsub0, map_zero]
        rw [ha, zero_add, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hiter : (totalDeriv : JetPoly K → JetPoly K)^[j.val] (MvPolynomial.X 1) =
            MvPolynomial.X (j + 1) := by
          rw [iterate_totalDeriv_X]
          congr 1
          apply PNat.eq
          change 1 + (j : ℕ) = (j : ℕ) + 1
          omega
        rw [hiter, MvPolynomial.coeff_X_mul']
        split_ifs with hmem
        · exfalso
          have hne : (1 : PNat) ≠ j + 1 := by
            intro heq
            have hv := congrArg PNat.val heq
            change 1 = (j : ℕ) + 1 at hv
            exact Nat.ne_of_gt j.pos (by omega)
          have hval : (Finsupp.single (1 : PNat) 1) (j + 1) = 0 :=
            Finsupp.single_eq_of_ne (Ne.symm hne)
          exact (Finsupp.mem_support_iff.mp hmem) hval
        · rfl
      have hc1 := congrArg (fun Q => Q.coeff (Finsupp.single 1 1)) h1
      rw [hadd_coeff] at hc1
      have hc0 : (0 : JetPoly K).coeff (Finsupp.single 1 1) = 0 := rfl
      rw [hc0, hc, add_zero, mul_comm, MvPolynomial.coeff_X_mul'] at hc1
      simp only [h1_supp, ↓reduceIte, tsub_self, MvPolynomial.coeff_C] at hc1
      exact hc1.symm
    have hdsub : totalDeriv (P - MvPolynomial.C f₀) = 0 := by
      rw [map_sub, hd, totalDeriv_C, hdf₀, map_zero, zero_mul, sub_self]
    have hPeq : P = MvPolynomial.C f₀ :=
      sub_eq_zero.mp (totalDeriv_eq_zero_of_constantCoeff_eq_zero hsub0 hdsub)
    refine ⟨PowerSeries.constantCoeff f₀, ?_⟩
    rw [hPeq]
    congr 1
    apply PowerSeries.ext
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k))]
      have hdk := congrArg (PowerSeries.coeff k) hdf₀
      rw [PowerSeries.coeff_derivative, map_zero] at hdk
      have hk1 : ((k : K) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hmul : PowerSeries.coeff (k + 1) f₀ * ((k : K) + 1) = 0 := by
        simpa using hdk
      rcases mul_eq_zero.mp hmul with h0 | hbad
      · exact h0
      · exact False.elim (hk1 hbad)
  · rintro ⟨c, rfl⟩
    rw [totalDeriv_C, PowerSeries.derivative_C, map_zero, zero_mul]

end GradingAndKernel

section ALMBracket

variable {K : Type*} [CommRing K]

def almBracket (A B : JetPoly K) : JetPoly K :=
  evolDerivJet (totalDeriv A) B - evolDerivJet (totalDeriv B) A

def almBracketSeries (A B : FormalJetSeries K) : FormalJetSeries K :=
  evolDeriv (totalDerivSeries A) B - evolDeriv (totalDerivSeries B) A

lemma almBracket_self (A : JetPoly K) :
    almBracket A A = 0 :=
  sub_self _

lemma almBracket_skew (A B : JetPoly K) :
    almBracket A B = -almBracket B A := by
  simp [almBracket]

lemma almBracket_add_left (A₁ A₂ B : JetPoly K) :
    almBracket (A₁ + A₂) B = almBracket A₁ B + almBracket A₂ B := by
  simp only [almBracket, map_add, evolDerivJet_add_left]
  ring

lemma almBracket_add_right (A B₁ B₂ : JetPoly K) :
    almBracket A (B₁ + B₂) = almBracket A B₁ + almBracket A B₂ := by
  simp only [almBracket, map_add, evolDerivJet_add_left]
  ring

lemma almBracket_sub_left (A₁ A₂ B : JetPoly K) :
    almBracket (A₁ - A₂) B = almBracket A₁ B - almBracket A₂ B := by
  simp only [almBracket, map_sub, evolDerivJet_sub_left]
  ring

lemma almBracket_sub_right (A B₁ B₂ : JetPoly K) :
    almBracket A (B₁ - B₂) = almBracket A B₁ - almBracket A B₂ := by
  simp only [almBracket, map_sub, evolDerivJet_sub_left]
  ring

lemma almBracket_C_X (A : JetPoly K) :
    almBracket (MvPolynomial.C PowerSeries.X : JetPoly K) A = 0 := by
  simp only [almBracket, totalDeriv_C, PowerSeries.derivative_X, map_one, one_mul,
    evolDerivJet_X_one, evolDerivJet_C, mul_one, sub_self]

lemma almBracket_C_const (c : K) (A : JetPoly K) :
    almBracket (MvPolynomial.C (PowerSeries.C c) : JetPoly K) A = 0 := by
  simp only [almBracket, totalDeriv_C, PowerSeries.derivative_C, map_zero, zero_mul,
    evolDerivJet_zero_left, evolDerivJet_C, mul_zero, sub_self]

lemma uDeriv_almBracket (A B : JetPoly K) :
    uDeriv K (almBracket A B) =
      almBracket (uDeriv K A) B + almBracket A (uDeriv K B) := by
  simp only [almBracket, map_sub, uDeriv_evolDerivJet, uDeriv_totalDeriv_comm]
  ring

lemma totalDeriv_almBracket (A B : JetPoly K) :
    totalDeriv (almBracket A B) =
      evolDerivJet (totalDeriv A) (totalDeriv B) -
        evolDerivJet (totalDeriv B) (totalDeriv A) := by
  simp only [almBracket, map_sub, totalDeriv_evolDerivJet_comm]

lemma constantCoeff_almBracket (A B : JetPoly K) :
    MvPolynomial.constantCoeff (almBracket A B) = 0 := by
  simp only [almBracket, map_sub, constantCoeff_evolDerivJet_totalDeriv, sub_self]

lemma isHomogeneousWeight_almBracket {wA wB : ℕ} {A B : JetPoly K}
    (hA : IsHomogeneousWeight wA A) (hB : IsHomogeneousWeight wB B) :
    IsHomogeneousWeight (wA + wB + 1) (almBracket A B) := by
  refine isHomogeneousWeight_sub
    (isHomogeneousWeight_evolDerivJet (isHomogeneousWeight_totalDeriv hA) hB) ?_
  have hBA := isHomogeneousWeight_evolDerivJet (isHomogeneousWeight_totalDeriv hB) hA
  simpa [Nat.add_comm wB wA] using hBA

@[simp]
lemma coeff_totalDerivSeries (P : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k (totalDerivSeries P) = totalDeriv (PowerSeries.coeff k P) := by
  simp [totalDerivSeries]

@[simp]
lemma coeff_evolDeriv (Q P : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k (evolDeriv Q P) =
      ∑ ab ∈ Finset.antidiagonal k,
        evolDerivJet (PowerSeries.coeff ab.1 Q) (PowerSeries.coeff ab.2 P) := by
  simp [evolDeriv]

@[simp]
lemma coeff_almBracketSeries (A B : FormalJetSeries K) (k : ℕ) :
    PowerSeries.coeff k (almBracketSeries A B) =
      ∑ ab ∈ Finset.antidiagonal k,
        almBracket (PowerSeries.coeff ab.1 A) (PowerSeries.coeff ab.2 B) := by
  simp only [almBracketSeries, map_sub, coeff_evolDeriv, coeff_totalDerivSeries]
  have hswap :
      (∑ ab ∈ Finset.antidiagonal k,
        evolDerivJet (totalDeriv (PowerSeries.coeff ab.1 B)) (PowerSeries.coeff ab.2 A)) =
      ∑ ab ∈ Finset.antidiagonal k,
        evolDerivJet (totalDeriv (PowerSeries.coeff ab.2 B)) (PowerSeries.coeff ab.1 A) := by
    refine Finset.sum_bij (fun ab _ => (ab.2, ab.1)) ?_ ?_ ?_ ?_
    · intro ab hab
      rw [Finset.mem_antidiagonal] at hab ⊢
      omega
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨b, a⟩ hab
      rw [Finset.mem_antidiagonal] at hab
      exact ⟨(a, b), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
    · intro _ _
      rfl
  rw [hswap, ← Finset.sum_sub_distrib]
  rfl

lemma evolDeriv_baseFieldSeries (Q : FormalJetSeries K) :
    evolDeriv Q (baseFieldSeries K) = Q := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single k]
  · simp only [Nat.sub_self, baseFieldSeries, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C, evolDerivJet_C, PowerSeries.derivative_X, map_one, mul_one]
  · intro i hi hik
    have hpos : k - i ≠ 0 := by
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      omega
    simp only [baseFieldSeries, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hpos),
      map_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))

lemma evolDeriv_zero_left (R : FormalJetSeries K) :
    evolDeriv (0 : FormalJetSeries K) R = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_evolDeriv, map_zero]
  refine Finset.sum_eq_zero fun ab _ => ?_
  rw [map_zero, evolDerivJet_zero_left]

lemma evolDeriv_commutator (Q₁ Q₂ R : FormalJetSeries K) :
    evolDeriv Q₁ (evolDeriv Q₂ R) - evolDeriv Q₂ (evolDeriv Q₁ R) =
      evolDeriv (evolDeriv Q₁ Q₂ - evolDeriv Q₂ Q₁) R := by
  apply PowerSeries.ext
  intro k
  simp only [map_sub, coeff_evolDeriv]
  have hL : ∀ A B : FormalJetSeries K,
      (∑ ab ∈ Finset.antidiagonal k,
        evolDerivJet (PowerSeries.coeff ab.1 A)
          (∑ cd ∈ Finset.antidiagonal ab.2,
            evolDerivJet (PowerSeries.coeff cd.1 B) (PowerSeries.coeff cd.2 R))) =
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        if p.1 + p.2 ≤ k then
          evolDerivJet (PowerSeries.coeff p.1 A)
            (evolDerivJet (PowerSeries.coeff p.2 B) (PowerSeries.coeff (k - p.1 - p.2) R))
        else 0 := by
    intro A B
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hale : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : Finset.range (k + 1) =
        Finset.range (k - a + 1) ∪ Finset.Ico (k - a + 1) (k + 1) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (k - a + 1)) (Finset.Ico (k - a + 1) (k + 1)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_range, Finset.mem_Ico] at hb1 hb2
      omega
    conv_rhs =>
      arg 1
      rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hzero : ∑ b ∈ Finset.Ico (k - a + 1) (k + 1),
        (if a + b ≤ k then
          evolDerivJet (PowerSeries.coeff a A)
            (evolDerivJet (PowerSeries.coeff b B) (PowerSeries.coeff (k - a - b) R))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hgt : ¬ (a + b ≤ k) := by
        simp only [Finset.mem_Ico] at hb
        omega
      simp only [hgt, ↓reduceIte]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hle : a + b ≤ k := by
      simp only [Finset.mem_range] at hb
      omega
    simp only [hle, ↓reduceIte]
  rw [hL Q₁ Q₂, hL Q₂ Q₁]
  have hswap :
      (∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        if p.1 + p.2 ≤ k then
          evolDerivJet (PowerSeries.coeff p.1 Q₂)
            (evolDerivJet (PowerSeries.coeff p.2 Q₁) (PowerSeries.coeff (k - p.1 - p.2) R))
        else 0) =
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        if p.1 + p.2 ≤ k then
          evolDerivJet (PowerSeries.coeff p.2 Q₂)
            (evolDerivJet (PowerSeries.coeff p.1 Q₁) (PowerSeries.coeff (k - p.1 - p.2) R))
        else 0 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨hp.2, hp.1⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · rintro ⟨b, a⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.2,
        Finset.mem_range.mpr hp.1⟩, rfl⟩
    · rintro ⟨a, b⟩ _
      dsimp
      have hadd : a + b = b + a := Nat.add_comm a b
      have hsub : k - a - b = k - b - a := by omega
      rw [hadd, hsub]
  rw [hswap, ← Finset.sum_sub_distrib]
  have hLHS :
      (∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        ((if p.1 + p.2 ≤ k then
            evolDerivJet (PowerSeries.coeff p.1 Q₁)
              (evolDerivJet (PowerSeries.coeff p.2 Q₂) (PowerSeries.coeff (k - p.1 - p.2) R))
          else 0) -
         (if p.1 + p.2 ≤ k then
            evolDerivJet (PowerSeries.coeff p.2 Q₂)
              (evolDerivJet (PowerSeries.coeff p.1 Q₁) (PowerSeries.coeff (k - p.1 - p.2) R))
          else 0))) =
      ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (k + 1),
        if p.1 + p.2 ≤ k then
          evolDerivJet
            (evolDerivJet (PowerSeries.coeff p.1 Q₁) (PowerSeries.coeff p.2 Q₂) -
             evolDerivJet (PowerSeries.coeff p.2 Q₂) (PowerSeries.coeff p.1 Q₁))
            (PowerSeries.coeff (k - p.1 - p.2) R)
        else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · exact evolDerivJet_commutator _ _ _
    · exact sub_zero 0
  rw [hLHS]
  symm
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hRHS :
      (∑ m ∈ Finset.range (k + 1),
        evolDerivJet
          (∑ cd ∈ Finset.antidiagonal (m, k - m).1,
            evolDerivJet (PowerSeries.coeff cd.1 Q₁) (PowerSeries.coeff cd.2 Q₂) -
           ∑ cd ∈ Finset.antidiagonal (m, k - m).1,
            evolDerivJet (PowerSeries.coeff cd.1 Q₂) (PowerSeries.coeff cd.2 Q₁))
          (PowerSeries.coeff (m, k - m).2 R)) =
      ∑ m ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (k + 1),
        if a ≤ m then
          evolDerivJet
            (evolDerivJet (PowerSeries.coeff a Q₁) (PowerSeries.coeff (m - a) Q₂) -
             evolDerivJet (PowerSeries.coeff (m - a) Q₂) (PowerSeries.coeff a Q₁))
            (PowerSeries.coeff (k - m) R)
        else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrev :
        (∑ a ∈ Finset.range (m + 1),
          evolDerivJet (PowerSeries.coeff a Q₂) (PowerSeries.coeff (m - a) Q₁)) =
        ∑ a ∈ Finset.range (m + 1),
          evolDerivJet (PowerSeries.coeff (m - a) Q₂) (PowerSeries.coeff a Q₁) := by
      refine Finset.sum_bij (fun a _ => m - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_range] at ha ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [Finset.mem_range] at ha₁ ha₂
        omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        exact ⟨m - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro a ha
        simp only [Finset.mem_range] at ha
        have hma : m - (m - a) = a := by omega
        rw [hma]
    rw [hrev, ← Finset.sum_sub_distrib]
    have hlin : ∀ T : Finset ℕ,
        evolDerivJet
          (∑ a ∈ T,
            (evolDerivJet (PowerSeries.coeff a Q₁) (PowerSeries.coeff (m - a) Q₂) -
             evolDerivJet (PowerSeries.coeff (m - a) Q₂) (PowerSeries.coeff a Q₁)))
          (PowerSeries.coeff (k - m) R) =
        ∑ a ∈ T,
          evolDerivJet
            (evolDerivJet (PowerSeries.coeff a Q₁) (PowerSeries.coeff (m - a) Q₂) -
             evolDerivJet (PowerSeries.coeff (m - a) Q₂) (PowerSeries.coeff a Q₁))
            (PowerSeries.coeff (k - m) R) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, evolDerivJet_zero_left]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, evolDerivJet_add_left, ih]
    rw [hlin]
    have hsplit : Finset.range (k + 1) =
        Finset.range (m + 1) ∪ Finset.Ico (m + 1) (k + 1) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (k + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [Finset.mem_range, Finset.mem_Ico] at ha1 ha2
      omega
    conv_rhs =>
      arg 1
      rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hzero : ∑ a ∈ Finset.Ico (m + 1) (k + 1),
        (if a ≤ m then
          evolDerivJet
            (evolDerivJet (PowerSeries.coeff a Q₁) (PowerSeries.coeff (m - a) Q₂) -
             evolDerivJet (PowerSeries.coeff (m - a) Q₂) (PowerSeries.coeff a Q₁))
            (PowerSeries.coeff (k - m) R)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hgt : ¬ (a ≤ m) := by
        simp only [Finset.mem_Ico] at ha
        omega
      simp only [hgt, ↓reduceIte]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hale : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [hale, ↓reduceIte]
  rw [hRHS, ← Finset.sum_product']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨m, a⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · rintro ⟨m₁, a₁⟩ hp₁ ⟨m₂, a₂⟩ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq] at hp₁ hp₂ h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨(a + b, a), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · exact Prod.ext rfl (by dsimp; omega)
  · rintro ⟨m, a⟩ hp
    simp only [Finset.mem_filter] at hp
    dsimp
    have hsub : k - a - (m - a) = k - m := by omega
    rw [hsub]

lemma flowsCommute_iff_evolDeriv_eq {Q₁ Q₂ : FormalJetSeries K} :
    FlowsCommute Q₁ Q₂ ↔ evolDeriv Q₁ Q₂ = evolDeriv Q₂ Q₁ := by
  constructor
  · intro h
    have h0 := h (baseFieldSeries K)
    rwa [evolDeriv_baseFieldSeries, evolDeriv_baseFieldSeries] at h0
  · intro h R
    apply sub_eq_zero.mp
    rw [evolDeriv_commutator, h, sub_self, evolDeriv_zero_left]

lemma totalDerivSeries_almBracketSeries (A B : FormalJetSeries K) :
    totalDerivSeries (almBracketSeries A B) =
      evolDeriv (totalDerivSeries A) (totalDerivSeries B) -
        evolDeriv (totalDerivSeries B) (totalDerivSeries A) := by
  apply PowerSeries.ext
  intro k
  simp only [almBracketSeries, coeff_totalDerivSeries, map_sub, coeff_evolDeriv, map_sum,
    totalDeriv_evolDerivJet_comm]

theorem flowsCommute_totalDerivSeries_iff_almBracketSeries_eq_zero [NoZeroDivisors K] [CharZero K]
    (A B : FormalJetSeries K) :
    FlowsCommute (totalDerivSeries A) (totalDerivSeries B) ↔ almBracketSeries A B = 0 := by
  rw [flowsCommute_iff_evolDeriv_eq, ← sub_eq_zero, ← totalDerivSeries_almBracketSeries]
  constructor
  · intro h
    apply PowerSeries.ext
    intro k
    rw [map_zero]
    have hk := congrArg (PowerSeries.coeff k) h
    rw [coeff_totalDerivSeries, map_zero] at hk
    apply totalDeriv_eq_zero_of_constantCoeff_eq_zero _ hk
    simp only [coeff_almBracketSeries, map_sum, constantCoeff_almBracket, Finset.sum_const_zero]
  · intro h
    rw [h]
    apply PowerSeries.ext
    intro k
    rw [coeff_totalDerivSeries, map_zero, map_zero]

end ALMBracket

section HopfDelta

def pnatMax1 (n : ℕ) : PNat :=
  ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right n 1)⟩

def jetVarOrU (K : Type*) [CommRing K] : ℕ → JetPoly K
  | 0 => MvPolynomial.C PowerSeries.X
  | m + 1 => MvPolynomial.X (pnatMax1 (m + 1))

lemma jetVarOrU_eq_X_pnatMax1 {K : Type*} [CommRing K] {n : ℕ} (hn : 0 < n) :
    jetVarOrU K n = MvPolynomial.X (pnatMax1 n) := by
  cases n with
  | zero => omega
  | succ m => rfl

lemma totalDeriv_jetVarOrU {K : Type*} [CommRing K] (m : ℕ) :
    totalDeriv (jetVarOrU K m) = jetVarOrU K (m + 1) := by
  cases m with
  | zero =>
    simp only [jetVarOrU, totalDeriv_C, PowerSeries.derivative_X, map_one, one_mul]
    congr 1
  | succ m =>
    dsimp only [jetVarOrU]
    rw [totalDeriv_X]
    congr 1
    apply PNat.eq
    change max (m + 1) 1 + 1 = max (m + 1 + 1) 1
    omega

lemma iterate_totalDeriv_u_mul_X1 {K : Type*} [CommRing K] (n : ℕ) :
    (totalDeriv : JetPoly K → JetPoly K)^[n]
      (MvPolynomial.C PowerSeries.X * MvPolynomial.X 1) =
    ∑ a ∈ Finset.range (n + 1),
      (Nat.choose n a : JetPoly K) * jetVarOrU K a * jetVarOrU K (n + 1 - a) := by
  have h1 : (MvPolynomial.X 1 : JetPoly K) = jetVarOrU K 1 := rfl
  rw [h1]
  change (totalDeriv : JetPoly K → JetPoly K)^[n] (jetVarOrU K 0 * jetVarOrU K 1) = _
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep :
        (∑ a ∈ Finset.range (n + 1),
          totalDeriv ((Nat.choose n a : JetPoly K) * jetVarOrU K a * jetVarOrU K (n + 1 - a))) =
        (∑ a ∈ Finset.range (n + 1),
          (Nat.choose n a : JetPoly K) * jetVarOrU K (a + 1) * jetVarOrU K (n + 1 - a)) +
        (∑ a ∈ Finset.range (n + 1),
          (Nat.choose n a : JetPoly K) * jetVarOrU K a * jetVarOrU K (n + 2 - a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hle : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : n + 1 - a + 1 = n + 2 - a := by omega
      simp only [mul_assoc, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero,
        add_zero, totalDeriv_jetVarOrU, hsub]
      ring
    rw [hstep]
    rw [Finset.sum_range_succ (fun a => (Nat.choose n a : JetPoly K) *
      jetVarOrU K (a + 1) * jetVarOrU K (n + 1 - a))]
    rw [Finset.sum_range_succ' (fun a => (Nat.choose n a : JetPoly K) *
      jetVarOrU K a * jetVarOrU K (n + 2 - a))]
    symm
    rw [Finset.sum_range_succ' (fun a => (Nat.choose (n + 1) a : JetPoly K) *
      jetVarOrU K a * jetVarOrU K (n + 2 - a))]
    rw [Finset.sum_range_succ (fun b => (Nat.choose (n + 1) (b + 1) : JetPoly K) *
      jetVarOrU K (b + 1) * jetVarOrU K (n + 2 - (b + 1)))]
    have hmid :
        (∑ b ∈ Finset.range n,
          (Nat.choose (n + 1) (b + 1) : JetPoly K) * jetVarOrU K (b + 1) *
            jetVarOrU K (n + 2 - (b + 1))) =
        (∑ b ∈ Finset.range n,
          (Nat.choose n b : JetPoly K) * jetVarOrU K (b + 1) * jetVarOrU K (n + 1 - b)) +
        (∑ b ∈ Finset.range n,
          (Nat.choose n (b + 1) : JetPoly K) * jetVarOrU K (b + 1) *
            jetVarOrU K (n + 2 - (b + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsub : n + 2 - (b + 1) = n + 1 - b := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hmid]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
      show n + 1 - n = 1 by omega, show n + 2 - 0 = n + 2 by omega,
      show n + 2 - (n + 1) = 1 by omega]
    ring

def hopfDeltaGen (K : Type*) [CommRing K] (j : PNat) : JetPoly K :=
  ∑ b ∈ Finset.range (j : ℕ),
    (Nat.choose (j : ℕ) (b + 1) : JetPoly K) *
      jetVarOrU K (b + 1) * jetVarOrU K ((j : ℕ) - b)

def hopfDelta (K : Type*) [CommRing K] :
    Derivation (CoeffSeries K) (JetPoly K) (JetPoly K) :=
  MvPolynomial.mkDerivation (CoeffSeries K) (hopfDeltaGen K)

lemma totalDeriv_riemannCurrent_one (K : Type*) [Field K] [CharZero K] :
    totalDeriv (riemannCurrent K 1) =
      MvPolynomial.C PowerSeries.X * MvPolynomial.X 1 := by
  unfold riemannCurrent
  rw [totalDeriv_C]
  congr 1
  congr 1
  have hfact : (Nat.factorial (1 + 1) : K) = 2 := by norm_num
  rw [hfact, show (1 + 1 : ℕ) = 2 from rfl, Derivation.map_smul, PowerSeries.derivative_X_sq]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul]

lemma almBracket_riemannCurrent_one {K : Type*} [Field K] [CharZero K] (P : JetPoly K) :
    almBracket (riemannCurrent K 1) P = hopfDelta K P := by
  let D₁ : Derivation K (JetPoly K) (JetPoly K) :=
    evolDerivJet (MvPolynomial.C PowerSeries.X * MvPolynomial.X 1) -
      (MvPolynomial.C PowerSeries.X : JetPoly K) • totalDeriv
  have hLHS : almBracket (riemannCurrent K 1) P = D₁ P := by
    unfold almBracket
    rw [totalDeriv_riemannCurrent_one]
    congr 1
    unfold riemannCurrent
    rw [evolDerivJet_C]
    have hfact : (Nat.factorial (1 + 1) : K) = 2 := by norm_num
    have hderiv : PowerSeries.derivative (((2 : K)⁻¹) • (PowerSeries.X ^ 2 : CoeffSeries K)) =
        PowerSeries.X := by
      rw [Derivation.map_smul, PowerSeries.derivative_X_sq]
      apply PowerSeries.ext
      intro n
      simp only [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul, ← mul_assoc]
      rw [inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul]
    rw [hfact, show (1 + 1 : ℕ) = 2 from rfl, hderiv, mul_comm]
    rfl
  rw [hLHS]
  let D₂ : Derivation K (JetPoly K) (JetPoly K) := (hopfDelta K).restrictScalars K
  suffices h : D₁ = D₂ by
    exact congr($h P)
  apply derivation_jet_ext
  · intro f
    change evolDerivJet (MvPolynomial.C PowerSeries.X * MvPolynomial.X 1) (MvPolynomial.C f) -
        MvPolynomial.C PowerSeries.X * totalDeriv (MvPolynomial.C f) =
      hopfDelta K (MvPolynomial.C f)
    rw [evolDerivJet_C, totalDeriv_C, MvPolynomial.derivation_C]
    ring
  · intro j
    change evolDerivJet (MvPolynomial.C PowerSeries.X * MvPolynomial.X 1) (MvPolynomial.X j) -
        MvPolynomial.C PowerSeries.X * totalDeriv (MvPolynomial.X j) =
      hopfDelta K (MvPolynomial.X j)
    have hhopf : hopfDelta K (MvPolynomial.X j) = hopfDeltaGen K j :=
      MvPolynomial.mkDerivation_X (CoeffSeries K) (hopfDeltaGen K) j
    rw [evolDerivJet_X, totalDeriv_X, hhopf, iterate_totalDeriv_u_mul_X1,
      Finset.sum_range_succ']
    have h0 : (Nat.choose (j : ℕ) 0 : JetPoly K) * jetVarOrU K 0 * jetVarOrU K ((j : ℕ) + 1 - 0) =
        MvPolynomial.C PowerSeries.X * MvPolynomial.X (j + 1) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, jetVarOrU]
      congr 2
      apply PNat.eq
      change max ((j : ℕ) + 1) 1 = (j : ℕ) + 1
      omega
    rw [h0]
    have hsum :
        (∑ k ∈ Finset.range (j : ℕ),
          (Nat.choose (j : ℕ) (k + 1) : JetPoly K) * jetVarOrU K (k + 1) *
            jetVarOrU K ((j : ℕ) + 1 - (k + 1))) = hopfDeltaGen K j := by
      unfold hopfDeltaGen
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsub : (j : ℕ) + 1 - (b + 1) = (j : ℕ) - b := by omega
      rw [hsub]
    rw [hsum]
    ring

lemma coeff_monomial_sub_mul_hopfDeltaGen {K : Type*} [CommRing K]
    {t s : PNat →₀ ℕ} (hts : t 1 ≤ s 1) {i : PNat} (hi : i ∈ t.support) :
    (MvPolynomial.monomial (t - Finsupp.single i 1) (t i : CoeffSeries K) *
      hopfDeltaGen K i).coeff (s + Finsupp.single 1 1) =
    if t = s then
      (((if i = 1 then 1 else (i : ℕ) + 1) * s i : ℕ) : CoeffSeries K)
    else 0 := by
  have hti_pos : 0 < t i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have htle : Finsupp.single i 1 ≤ t := Finsupp.single_le_iff.mpr hti_pos
  unfold hopfDeltaGen
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ b ∈ Finset.range (i : ℕ),
      (MvPolynomial.monomial (t - Finsupp.single i 1) (t i : CoeffSeries K) *
        ((Nat.choose (i : ℕ) (b + 1) : JetPoly K) *
          jetVarOrU K (b + 1) * jetVarOrU K ((i : ℕ) - b))).coeff (s + Finsupp.single 1 1) =
      if (t - Finsupp.single i 1) + Finsupp.single (pnatMax1 (b + 1)) 1 +
          Finsupp.single (pnatMax1 ((i : ℕ) - b)) 1 = s + Finsupp.single 1 1 then
        ((t i * Nat.choose (i : ℕ) (b + 1) : ℕ) : CoeffSeries K)
      else 0 := by
    intro b hb
    have hlt : b < (i : ℕ) := Finset.mem_range.mp hb
    rw [jetVarOrU_eq_X_pnatMax1 (Nat.succ_pos b), jetVarOrU_eq_X_pnatMax1 (Nat.sub_pos_of_lt hlt)]
    have hcast : (Nat.choose (i : ℕ) (b + 1) : JetPoly K) =
        MvPolynomial.monomial 0 ((Nat.choose (i : ℕ) (b + 1) : ℕ) : CoeffSeries K) := by
      rw [← MvPolynomial.C_apply, map_natCast]
    have hX1 : (MvPolynomial.X (pnatMax1 (b + 1)) : JetPoly K) =
        MvPolynomial.monomial (Finsupp.single (pnatMax1 (b + 1)) 1) 1 := rfl
    have hX2 : (MvPolynomial.X (pnatMax1 ((i : ℕ) - b)) : JetPoly K) =
        MvPolynomial.monomial (Finsupp.single (pnatMax1 ((i : ℕ) - b)) 1) 1 := rfl
    rw [hcast, hX1, hX2, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, zero_add,
      mul_one, mul_one, ← Nat.cast_mul, MvPolynomial.coeff_monomial, ← add_assoc]
    split_ifs with heq1 heq2 heq2
    · rfl
    · exact False.elim (heq2 heq1.symm)
    · exact False.elim (heq1 heq2.symm)
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hi1 : i = 1
  · subst hi1
    have hr1 : (1 : PNat).val = 1 := rfl
    rw [hr1, Finset.sum_range_one]
    have hp1 : pnatMax1 1 = 1 := PNat.eq rfl
    rw [show 0 + 1 = 1 from rfl, show 1 - 0 = 1 from rfl, hp1]
    have hsimp : t - Finsupp.single 1 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
        t + Finsupp.single 1 1 := by
      rw [tsub_add_cancel_of_le htle]
    rw [hsimp]
    simp only [add_right_cancel_iff]
    split_ifs with hts_eq
    · subst hts_eq
      simp
    · rfl
  · have hi2 : 2 ≤ (i : ℕ) := by
      have hipos := i.pos
      have hine : (i : ℕ) ≠ 1 := fun h => hi1 (PNat.eq h)
      omega
    obtain ⟨m, hm⟩ : ∃ m, (i : ℕ) = m + 2 := ⟨(i : ℕ) - 2, by omega⟩
    have hrange : Finset.range (i : ℕ) = insert 0 (insert (m + 1)
        (((Finset.range (m + 1)).image Nat.succ).erase (m + 1))) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase, Finset.mem_image, hm]
      constructor
      · intro hb
        by_cases hb0 : b = 0
        · exact Or.inl hb0
        · by_cases hbm : b = m + 1
          · exact Or.inr (Or.inl hbm)
          · exact Or.inr (Or.inr ⟨hbm, b - 1, by omega, by omega⟩)
      · rintro (rfl | rfl | ⟨_, a, ha, rfl⟩) <;> omega
    have h0_not : (0 : ℕ) ∉ insert (m + 1)
        (((Finset.range (m + 1)).image Nat.succ).erase (m + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, not_or]
      exact ⟨by omega, fun ⟨_, _, _, h⟩ => by omega⟩
    have hm1_not : m + 1 ∉ (((Finset.range (m + 1)).image Nat.succ).erase (m + 1)) :=
      Finset.notMem_erase _ _
    rw [hrange, Finset.sum_insert h0_not, Finset.sum_insert hm1_not]
    have hrest :
        ∑ b ∈ (((Finset.range (m + 1)).image Nat.succ).erase (m + 1)),
          (if (t - Finsupp.single i 1) + Finsupp.single (pnatMax1 (b + 1)) 1 +
              Finsupp.single (pnatMax1 ((i : ℕ) - b)) 1 = s + Finsupp.single 1 1 then
            ((t i * Nat.choose (i : ℕ) (b + 1) : ℕ) : CoeffSeries K)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range] at hb
      obtain ⟨hbm1, a, ha, rfl⟩ := hb
      split_ifs with heq
      · exfalso
        have hv1 := congrArg (fun u => u 1) heq
        have hne_i : (1 : PNat) ≠ i := Ne.symm hi1
        have hne_b : (1 : PNat) ≠ pnatMax1 (a + 1 + 1) := by
          intro h
          have hv := congrArg PNat.val h
          change 1 = max (a + 1 + 1) 1 at hv
          omega
        have hne_ib : (1 : PNat) ≠ pnatMax1 ((i : ℕ) - (a + 1)) := by
          intro h
          have hv := congrArg PNat.val h
          change 1 = max ((i : ℕ) - (a + 1)) 1 at hv
          omega
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hne_i, Finsupp.single_eq_of_ne hne_b,
          Finsupp.single_eq_of_ne hne_ib, Nat.sub_zero, add_zero] at hv1
        omega
      · rfl
    rw [hrest, add_zero]
    have hp1 : pnatMax1 (0 + 1) = 1 := PNat.eq rfl
    have hpi0 : pnatMax1 ((i : ℕ) - 0) = i := by
      apply PNat.eq
      change max ((i : ℕ) - 0) 1 = (i : ℕ)
      omega
    have hpm1 : pnatMax1 (m + 1 + 1) = i := by
      apply PNat.eq
      change max (m + 1 + 1) 1 = (i : ℕ)
      omega
    have hpim : pnatMax1 ((i : ℕ) - (m + 1)) = 1 := by
      apply PNat.eq
      change max ((i : ℕ) - (m + 1)) 1 = 1
      omega
    rw [hp1, hpi0, hpm1, hpim]
    have hv1 : (t - Finsupp.single i 1) + Finsupp.single 1 1 + Finsupp.single i 1 =
        t + Finsupp.single 1 1 := by
      rw [add_right_comm, tsub_add_cancel_of_le htle]
    have hv2 : (t - Finsupp.single i 1) + Finsupp.single i 1 + Finsupp.single 1 1 =
        t + Finsupp.single 1 1 := by
      rw [tsub_add_cancel_of_le htle]
    have hch : Nat.choose (i : ℕ) (m + 1 + 1) = 1 := by
      rw [show m + 1 + 1 = (i : ℕ) by omega, Nat.choose_self]
    rw [hv1, hv2, Nat.choose_one_right, hch]
    simp only [add_right_cancel_iff, hi1, ↓reduceIte]
    split_ifs with hts_eq
    · subst hts_eq
      rw [← Nat.cast_add]
      congr 1
      ring
    · simp

def hopfDiagonalMult (s : PNat →₀ ℕ) : ℕ :=
  ∑ i ∈ s.support, (if i = 1 then 1 else (i : ℕ) + 1) * s i

lemma hopfDiagonalMult_pos {s : PNat →₀ ℕ} (hs : s ≠ 0) :
    0 < hopfDiagonalMult s := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hs
  have hle : (if i = 1 then 1 else (i : ℕ) + 1) * s i ≤ hopfDiagonalMult s :=
    Finset.single_le_sum (f := fun j : PNat => (if j = 1 then 1 else (j : ℕ) + 1) * s j)
      (fun _ _ => Nat.zero_le _) hi
  have hsi : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hfi : 0 < (if i = 1 then 1 else (i : ℕ) + 1) := by
    split_ifs <;> omega
  exact lt_of_lt_of_le (Nat.mul_pos hfi hsi) hle

lemma coeff_hopfDelta_top_u1 {K : Type*} [CommRing K] (P : JetPoly K)
    {s : PNat →₀ ℕ} (hs : ∀ t ∈ P.support, t 1 ≤ s 1) :
    (hopfDelta K P).coeff (s + Finsupp.single 1 1) =
      (hopfDiagonalMult s : CoeffSeries K) * P.coeff s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ t ∈ P.support,
      (hopfDelta K (MvPolynomial.monomial t (P.coeff t))).coeff (s + Finsupp.single 1 1) =
        if t = s then (hopfDiagonalMult s : CoeffSeries K) * P.coeff s else 0 := by
    intro t ht
    unfold hopfDelta
    rw [MvPolynomial.mkDerivation_monomial]
    change P.coeff t * (∑ i ∈ t.support,
      MvPolynomial.monomial (t - Finsupp.single i 1) (t i : CoeffSeries K) *
        hopfDeltaGen K i).coeff (s + Finsupp.single 1 1) = _
    rw [MvPolynomial.coeff_sum]
    have hinner : ∀ i ∈ t.support,
        (MvPolynomial.monomial (t - Finsupp.single i 1) (t i : CoeffSeries K) *
          hopfDeltaGen K i).coeff (s + Finsupp.single 1 1) =
        if t = s then (((if i = 1 then 1 else (i : ℕ) + 1) * s i : ℕ) : CoeffSeries K) else 0 :=
      fun i hi => coeff_monomial_sub_mul_hopfDeltaGen (hs t ht) hi
    rw [Finset.sum_congr rfl hinner]
    split_ifs with hts
    · subst hts
      rw [← Nat.cast_sum, mul_comm]
      rfl
    · rw [Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hsP
  · rfl
  · have hPs0 : P.coeff s = 0 := by
      rwa [MvPolynomial.mem_support_iff, not_not] at hsP
    rw [hPs0, mul_zero]

theorem pderiv_one_hopfDelta_ne_zero {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    {P : JetPoly K} (h0 : MvPolynomial.constantCoeff P = 0) (hP : P ≠ 0) :
    MvPolynomial.pderiv (1 : PNat) (hopfDelta K P) ≠ 0 := by
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨s, hsP, hsmax⟩ := P.support.exists_max_image (fun t => t 1) hsupp
  have hs_ne : s ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.mp hsP) h0
  intro hp0
  have hcoeff0 : (MvPolynomial.pderiv (1 : PNat) (hopfDelta K P)).coeff s = 0 := by
    rw [hp0]
    rfl
  rw [MvPolynomial.coeff_pderiv, coeff_hopfDelta_top_u1 P hsmax] at hcoeff0
  have hPs : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hsP
  obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k (P.coeff s) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPs
    apply PowerSeries.ext
    intro n
    rw [hall n, map_zero]
  have hk0 := congrArg (PowerSeries.coeff k) hcoeff0
  rw [← Nat.cast_add_one] at hk0
  have hscalar :
      ((hopfDiagonalMult s : CoeffSeries K) * P.coeff s * ((s 1 + 1 : ℕ) : CoeffSeries K)) =
        ((hopfDiagonalMult s * (s 1 + 1) : ℕ) : K) • P.coeff s := by
    apply PowerSeries.ext
    intro n
    have hcomm :
        (hopfDiagonalMult s : CoeffSeries K) * P.coeff s * ((s 1 + 1 : ℕ) : CoeffSeries K) =
          PowerSeries.C ((hopfDiagonalMult s * (s 1 + 1) : ℕ) : K) * P.coeff s := by
      rw [Nat.cast_mul, map_mul, map_natCast, map_natCast]
      ring
    rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
  rw [hscalar, PowerSeries.coeff_smul, smul_eq_mul, map_zero] at hk0
  have hpos : 0 < hopfDiagonalMult s * (s 1 + 1) :=
    Nat.mul_pos (hopfDiagonalMult_pos hs_ne) (Nat.succ_pos _)
  rcases mul_eq_zero.mp hk0 with hm0 | hck0
  · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)) hm0
  · exact hk hck0

theorem hopfDelta_eq_zero_of_constantCoeff {K : Type*} [CommRing K] [NoZeroDivisors K] [CharZero K]
    {P : JetPoly K} (h0 : MvPolynomial.constantCoeff P = 0) (hd : hopfDelta K P = 0) :
    P = 0 := by
  by_contra hP
  apply pderiv_one_hopfDelta_ne_zero h0 hP
  rw [hd, map_zero]

theorem centralizer_unique {K : Type*} [Field K] [CharZero K]
    {P₁ H₁ H₂ : FormalJetSeries K}
    (hP₁0 : PowerSeries.coeff 0 P₁ = riemannCurrent K 1)
    (hH₁ : IsHomogeneousDeg 0 H₁)
    (hH₂ : IsHomogeneousDeg 0 H₂)
    (h0 : PowerSeries.coeff 0 H₁ = PowerSeries.coeff 0 H₂)
    (hcomm₁ : almBracketSeries P₁ H₁ = 0)
    (hcomm₂ : almBracketSeries P₁ H₂ = 0) :
    H₁ = H₂ := by
  apply PowerSeries.ext
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact h0
    | succ m =>
      let D : JetPoly K := PowerSeries.coeff (m + 1) H₁ - PowerSeries.coeff (m + 1) H₂
      suffices hD : D = 0 from sub_eq_zero.mp hD
      have hDw : IsHomogeneousWeight (m + 1) D := by
        refine isHomogeneousWeight_sub (fun s hs => ?_) (fun s hs => ?_)
        · have hdeg := hH₁ (m + 1) s hs
          omega
        · have hdeg := hH₂ (m + 1) s hs
          omega
      have hD0 : MvPolynomial.constantCoeff D = 0 :=
        constantCoeff_of_isHomogeneousWeight_pos (Nat.succ_pos m) hDw
      apply hopfDelta_eq_zero_of_constantCoeff hD0
      rw [← almBracket_riemannCurrent_one]
      have hbr : PowerSeries.coeff (m + 1) (almBracketSeries P₁ H₁) -
          PowerSeries.coeff (m + 1) (almBracketSeries P₁ H₂) = 0 := by
        rw [hcomm₁, hcomm₂, map_zero, sub_self]
      rw [coeff_almBracketSeries, coeff_almBracketSeries,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_sub_distrib] at hbr
      rw [Finset.sum_range_succ' (fun a =>
        almBracket (PowerSeries.coeff a P₁) (PowerSeries.coeff (m + 1 - a) H₁) -
          almBracket (PowerSeries.coeff a P₁) (PowerSeries.coeff (m + 1 - a) H₂))] at hbr
      have htail :
          ∑ a ∈ Finset.range (m + 1),
            (almBracket (PowerSeries.coeff (a + 1) P₁) (PowerSeries.coeff (m + 1 - (a + 1)) H₁) -
             almBracket (PowerSeries.coeff (a + 1) P₁) (PowerSeries.coeff (m + 1 - (a + 1)) H₂)) =
          0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hlt : m + 1 - (a + 1) < m + 1 := by omega
        rw [ih _ hlt, sub_self]
      rw [htail, zero_add, Nat.sub_zero, hP₁0, ← almBracket_sub_right] at hbr
      exact hbr

lemma riemannConservation_zero_eq_baseField {K : Type*} [Field K] [CharZero K]
    {P : ℕ → FormalJetSeries K} (hP : IsRiemannConservationDeformation P) :
    P 0 = baseFieldSeries K := by
  have hcomm10 : almBracketSeries (P 1) (P 0) = 0 :=
    (flowsCommute_totalDerivSeries_iff_almBracketSeries_eq_zero (P 1) (P 0)).mp (hP.2.2 1 0)
  have hcomm1u : almBracketSeries (P 1) (baseFieldSeries K) = 0 := by
    apply PowerSeries.ext
    intro k
    rw [coeff_almBracketSeries, map_zero, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hka : k - a = 0
    · rw [hka, baseFieldSeries, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C, almBracket_skew, almBracket_C_X, neg_zero]
    · have h0 : PowerSeries.coeff (k - a) (baseFieldSeries K) =
          MvPolynomial.C (PowerSeries.C 0) := by
        unfold baseFieldSeries
        rw [PowerSeries.coeff_C, ite_eq_right hka, map_zero, map_zero]
      rw [h0, almBracket_skew, almBracket_C_const, neg_zero]
  have hu_hom : IsHomogeneousDeg 0 (baseFieldSeries K) := by
    intro k s hs
    by_cases hk : k = 0
    · subst hk
      simp only [baseFieldSeries, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C] at hs
      have hs0 : diffWeight s = 0 := isHomogeneousWeight_C _ s hs
      omega
    · unfold baseFieldSeries at hs
      rw [PowerSeries.coeff_C, ite_eq_right hk] at hs
      simp at hs
  have hu0 : PowerSeries.coeff 0 (P 0) = PowerSeries.coeff 0 (baseFieldSeries K) := by
    rw [hP.2.1 0, riemannCurrent]
    simp [baseFieldSeries]
  exact centralizer_unique (hP.2.1 1) (hP.1 0) hu_hom hu0 hcomm10 hcomm1u

end HopfDelta

end ConservationLaws

end
