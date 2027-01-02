module

public import ConservationLaws.JetAlgebra

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace ConservationLaws

section StatementEquivalences

lemma isHomogeneousDeg_zero_iff {K : Type*} [CommRing K] {P : FormalJetSeries K} :
    IsHomogeneousDeg 0 P ↔ ∀ k : ℕ, IsHomogeneousWeight k (PowerSeries.coeff k P) := by
  constructor
  · intro h k s hs
    have hk := h k s hs
    omega
  · intro h k s hs
    have hk := h k s hs
    omega

lemma isHomogeneousDeg_one_iff {K : Type*} [CommRing K] {Q : FormalJetSeries K} :
    IsHomogeneousDeg 1 Q ↔ ∀ k : ℕ, IsHomogeneousWeight (k + 1) (PowerSeries.coeff k Q) := by
  constructor
  · intro h k s hs
    have hk := h k s hs
    omega
  · intro h k s hs
    have hk := h k s hs
    omega

lemma isHomogeneousDeg_neg_one_iff {K : Type*} [CommRing K] {f : FormalJetSeries K} :
    IsHomogeneousDeg (-1) f ↔
      PowerSeries.coeff 0 f = 0 ∧
        ∀ k : ℕ, IsHomogeneousWeight k (PowerSeries.coeff (k + 1) f) := by
  constructor
  · intro h
    refine ⟨?_, fun k s hs => ?_⟩
    · apply MvPolynomial.ext
      intro s
      by_contra hne
      have hs : s ∈ (PowerSeries.coeff 0 f).support := MvPolynomial.mem_support_iff.mpr hne
      have h0 := h 0 s hs
      omega
    · have hk := h (k + 1) s hs
      omega
  · rintro ⟨h0, hk⟩ k s hs
    cases k with
    | zero =>
      rw [h0] at hs
      simp at hs
    | succ m =>
      have hm := hk m s hs
      omega

lemma diffWeight_eq_one_iff {s : PNat →₀ ℕ} :
    diffWeight s = 1 ↔ s = Finsupp.single 1 1 := by
  constructor
  · intro hw
    have hne : s ≠ 0 := by
      rintro rfl
      rw [diffWeight_zero] at hw
      omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hle : (j : ℕ) * s j ≤ diffWeight s :=
      Finset.single_le_sum (f := fun i : PNat => (i : ℕ) * s i) (fun _ _ => Nat.zero_le _) hj
    have hpos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hjpos := j.pos
    have hj1 : (j : ℕ) = 1 := by nlinarith
    have hsj1 : s j = 1 := by nlinarith
    have hjeq : j = 1 := PNat.eq hj1
    subst hjeq
    ext i
    by_cases hi1 : i = 1
    · subst hi1
      simp [hsj1]
    · rw [Finsupp.single_eq_of_ne hi1]
      by_contra hni
      have himem : i ∈ s.support := Finsupp.mem_support_iff.mpr hni
      have hsum2 : ((1 : PNat) : ℕ) * s 1 + (i : ℕ) * s i ≤ diffWeight s := by
        rw [← Finset.sum_pair (f := fun x : PNat => (x : ℕ) * s x) (Ne.symm hi1)]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hj
        · rw [Finset.mem_singleton.mp hx2]
          exact himem
      have hipos := i.pos
      have hsipos : 0 < s i := Nat.pos_of_ne_zero hni
      change 1 * s 1 + (i : ℕ) * s i ≤ diffWeight s at hsum2
      nlinarith
  · rintro rfl
    rw [diffWeight_single, Nat.mul_one]
    rfl

lemma totalDeriv_riemannCurrent_eq_riemannFlow (K : Type*) [Field K] [CharZero K] (d : ℕ) :
    totalDeriv (riemannCurrent K d) = riemannFlow K d := by
  unfold riemannCurrent riemannFlow
  rw [totalDeriv_C]
  congr 1
  congr 1
  rw [Derivation.map_smul, PowerSeries.derivative_X_pow_succ, Nat.factorial_succ]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_C_mul, smul_eq_mul, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_inv_rev]
  have hd1 : ((d : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  rw [mul_assoc ((Nat.factorial d : K)⁻¹), ← mul_assoc ((d : K) + 1)⁻¹,
    inv_mul_cancel₀ hd1, one_mul]

theorem isRiemannDeformation_of_conservation {K : Type*} [Field K] [CharZero K]
    {P : ℕ → FormalJetSeries K} (hP : IsRiemannConservationDeformation P) :
    IsRiemannDeformation (fun d => totalDerivSeries (P d)) := by
  refine ⟨?_, ?_, hP.2.2⟩
  · intro d
    rw [isHomogeneousDeg_one_iff]
    intro k
    rw [coeff_totalDerivSeries]
    exact isHomogeneousWeight_totalDeriv ((isHomogeneousDeg_zero_iff.mp (hP.1 d)) k)
  · intro d
    rw [coeff_totalDerivSeries, hP.2.1 d, totalDeriv_riemannCurrent_eq_riemannFlow]

theorem isInNormalForm_iff_support {K : Type*} [Field K] [CharZero K]
    (P₁ : FormalJetSeries K) :
    IsInNormalForm P₁ ↔
      IsHomogeneousDeg 0 P₁ ∧
      PowerSeries.coeff 0 P₁ = riemannCurrent K 1 ∧
      PowerSeries.coeff 1 P₁ = MvPolynomial.C (viscousCoeff P₁) * MvPolynomial.X 1 ∧
      ∀ k : ℕ, 2 ≤ k →
        ∀ s ∈ (PowerSeries.coeff k P₁).support, diffWeight s = k ∧ s 1 = 0 := by
  constructor
  · rintro ⟨hdeg, h0, hp⟩
    refine ⟨hdeg, h0, ?_, ?_⟩
    · apply MvPolynomial.ext
      intro s
      have hX : (MvPolynomial.C (viscousCoeff P₁) * MvPolynomial.X 1 : JetPoly K).coeff s =
          if s = Finsupp.single 1 1 then viscousCoeff P₁ else 0 := by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial]
        split_ifs with hs1
        · subst hs1
          simp
        · simp
      rw [hX]
      split_ifs with hs1
      · subst hs1
        rfl
      · by_contra hne
        have hmem : s ∈ (PowerSeries.coeff 1 P₁).support := MvPolynomial.mem_support_iff.mpr hne
        have hw1 : diffWeight s = 1 := (isHomogeneousDeg_zero_iff.mp hdeg) 1 s hmem
        exact hs1 (diffWeight_eq_one_iff.mp hw1)
    · intro k hk s hs
      refine ⟨(isHomogeneousDeg_zero_iff.mp hdeg) k s hs, ?_⟩
      by_contra hs1
      have hs1_pos : 0 < s 1 := Nat.pos_of_ne_zero hs1
      have hle : Finsupp.single (1 : PNat) 1 ≤ s := Finsupp.single_le_iff.mpr hs1_pos
      have hpd0 : (MvPolynomial.pderiv (1 : PNat) (PowerSeries.coeff k P₁)).coeff
          (s - Finsupp.single 1 1) = 0 := by
        rw [hp k hk]
        rfl
      have hsub1 : (s - Finsupp.single 1 1 : PNat →₀ ℕ) 1 + 1 = s 1 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [MvPolynomial.coeff_pderiv, tsub_add_cancel_of_le hle, ← Nat.cast_add_one, hsub1] at hpd0
      have hPs : (PowerSeries.coeff k P₁).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n ((PowerSeries.coeff k P₁).coeff s) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hPs
        apply PowerSeries.ext
        intro m
        rw [hall m, map_zero]
      have hn0 := congrArg (PowerSeries.coeff n) hpd0
      have hsc :
          (PowerSeries.coeff k P₁).coeff s * ((s 1 : ℕ) : CoeffSeries K) =
            (s 1 : K) • (PowerSeries.coeff k P₁).coeff s := by
        apply PowerSeries.ext
        intro m
        simp [mul_comm]
      rw [hsc, PowerSeries.coeff_smul, smul_eq_mul, map_zero] at hn0
      rcases mul_eq_zero.mp hn0 with hm0 | hcn0
      · exact (Nat.cast_ne_zero.mpr hs1) hm0
      · exact hn hcn0
  · rintro ⟨hdeg, h0, _, hsupp⟩
    refine ⟨hdeg, h0, fun k hk => ?_⟩
    apply MvPolynomial.ext
    intro t
    change (MvPolynomial.pderiv (1 : PNat) (PowerSeries.coeff k P₁)).coeff t = 0
    rw [MvPolynomial.coeff_pderiv]
    by_cases hmem : t + Finsupp.single 1 1 ∈ (PowerSeries.coeff k P₁).support
    · exfalso
      have hs1 := (hsupp k hk _ hmem).2
      simp only [add_apply, Finsupp.single_eq_same] at hs1
      omega
    · have hc0 : (PowerSeries.coeff k P₁).coeff (t + Finsupp.single 1 1) = 0 := by
        rwa [MvPolynomial.mem_support_iff, not_not] at hmem
      rw [hc0, zero_mul]

lemma evenQuasilinearCoeff_eq_iff {K : Type*} [CommRing K]
    (P₁ Q₁ : FormalJetSeries K) :
    (∀ g : PNat, evenQuasilinearCoeff P₁ g = evenQuasilinearCoeff Q₁ g) ↔
      ∀ k : PNat, Even (k : ℕ) → quasilinearCoeff P₁ k = quasilinearCoeff Q₁ k := by
  constructor
  · intro h k ⟨m, hm⟩
    have hm_pos : 0 < m := by
      have hk := k.pos
      omega
    have hk_eq : k = ⟨2 * m, Nat.mul_pos Nat.zero_lt_two hm_pos⟩ := by
      apply PNat.eq
      change (k : ℕ) = 2 * m
      omega
    rw [hk_eq]
    exact h ⟨m, hm_pos⟩
  · intro h g
    exact h ⟨2 * (g : ℕ), Nat.mul_pos Nat.zero_lt_two g.pos⟩
      ⟨(g : ℕ), by change 2 * (g : ℕ) = (g : ℕ) + (g : ℕ); omega⟩

end StatementEquivalences

end ConservationLaws

end
