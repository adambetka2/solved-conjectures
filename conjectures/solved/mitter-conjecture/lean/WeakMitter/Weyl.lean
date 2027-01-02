module

public import WeakMitter.Order

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem multi_induction {V : (Fin n → ℕ) → Prop} (h0 : V 0)
    (hs : ∀ α i, V α → V (α + unitIdx i)) (α : Fin n → ℕ) : V α := by
  induction α using WellFounded.induction (measure (multiDeg (n := n))).wf with
  | h α ih =>
    by_cases h : α = 0
    · exact h.symm ▸ h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change α i ≠ 0 at hi
    let β := α - unitIdx i
    have he : α = β + unitIdx i := by
      ext j
      change α j = α j - unitIdx i j + unitIdx i j
      by_cases hj : j = i
      · subst j
        rw [unitIdx_same]
        omega
      · rw [unitIdx_ne hj]
        simp
    rw [he]
    apply hs
    apply ih
    change multiDeg β < multiDeg α
    rw [he, multiDeg_add_unitIdx]
    omega

theorem iterPartial_right (α : Fin n → ℕ) (i : Fin n) {g : Field n} (hg : Smooth g) :
    iterPartial α (partialDeriv i g) = iterPartial (α + unitIdx i) g := by
  rw [iterPartial_add_unitIdx i α hg]
  induction α using multi_induction with
  | h0 => rw [iterPartial_zero, iterPartial_zero]
  | hs α j ih =>
    rw [iterPartial_add_unitIdx j α (contDiff_partialDeriv i hg), ih,
      iterPartial_add_unitIdx j α hg]
    exact funext (partialDeriv_comm j i (contDiff_iterPartial α hg))

def monomialOp (α : Fin n → ℕ) (b : SmoothFn n) :=
  evalDiffOp (Finsupp.single α b)

def derivativeOp (i : Fin n) := monomialOp (unitIdx i) (oneFn n)

theorem derivativeOp_val (i : Fin n) (φ : SmoothFn n) :
    (derivativeOp i φ).1 = partialDeriv i φ.1 := by
  funext x
  have he := iterPartial_add_unitIdx i 0 (mem_smoothFn.mp φ.2)
  rw [zero_add, iterPartial_zero] at he
  rw [derivativeOp, monomialOp, evalDiffOp_single_val, he]
  exact one_mul _

theorem monomial_zero (b : SmoothFn n) :
    monomialOp 0 b = mulOp b.val (mem_smoothFn.mp b.property) :=
  evalDiffOp_mulDiffOp0 _ _

theorem monomial_right (α : Fin n → ℕ) (b : SmoothFn n) (i : Fin n) :
    monomialOp α b * derivativeOp i = monomialOp (α + unitIdx i) b := by
  ext φ x
  rw [mul_apply_eq_comp, monomialOp, monomialOp, evalDiffOp_single_val,
    evalDiffOp_single_val, derivativeOp_val, iterPartial_right _ _ (mem_smoothFn.mp φ.2)]

theorem monomial_left (α : Fin n → ℕ) (b : SmoothFn n) (i : Fin n) :
    derivativeOp i * monomialOp α b =
      monomialOp α (smoothFnPartial i b) + monomialOp (α + unitIdx i) b := by
  ext φ x
  rw [mul_apply_eq_comp, derivativeOp_val]
  have h : (monomialOp α b φ).1 = fun y => b.val y * iterPartial α φ.val y :=
    funext (evalDiffOp_single_val α b φ)
  rw [h, partialDeriv_mul _ (mem_smoothFn.mp b.2) (contDiff_iterPartial α (mem_smoothFn.mp φ.2))]
  change _ = (monomialOp α _ φ).val x + (monomialOp _ b φ).val x
  rw [monomialOp, monomialOp, evalDiffOp_single_val, evalDiffOp_single_val,
    iterPartial_add_unitIdx i α (mem_smoothFn.mp φ.2)]
  rfl

theorem derivative_mul (i : Fin n) {g : Field n} (hg : Smooth g) :
    ⁅derivativeOp i, mulOp g hg⁆ = mulOp (partialDeriv i g) (contDiff_partialDeriv i hg) := by
  let b : SmoothFn n := ⟨g, mem_smoothFn.mpr hg⟩
  change derivativeOp i * mulOp g hg - mulOp g hg * derivativeOp i = _
  rw [← show monomialOp 0 b = mulOp g hg from monomial_zero b,
    monomial_left, monomial_right, add_sub_cancel_right, monomial_zero]
  rfl

def weightedJet (x : Point n) (α : Fin n → ℕ) : SmoothFn n →ₗ[ℝ] ℝ where
  toFun b := (-(1/2) : ℝ) ^ multiDeg α * iterPartial α b.val x
  map_add' b c := by
    change _ * iterPartial α (b.val + c.val) x = _
    rw [iterPartial_add_fn α (mem_smoothFn.mp b.2) (mem_smoothFn.mp c.2), Pi.add_apply, mul_add]
  map_smul' t b := by
    change _ * iterPartial α (t • b.val) x = _
    rw [iterPartial_smul_fn α t (mem_smoothFn.mp b.2), Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem exists_weyl (x : Point n) : ∃ T : Operator n →ₗ[ℝ] ℝ,
    ∀ α b, T (monomialOp α b) = (-(1/2) : ℝ) ^ multiDeg α * iterPartial α b.val x := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (K := ℝ) (V := DiffOp n)
    (V' := Operator n) (@evalDiffOpLinear n)
    ((LinearMap.ker_eq_bot (f := @evalDiffOpLinear n) (M := DiffOp n)
      (M₂ := Operator n) (R := ℝ) (R₂ := ℝ) (τ₁₂ := RingHom.id ℝ)).mpr evalDiffOp_injective)
  refine ⟨(Finsupp.lsum ℝ (weightedJet x)).comp L, ?_⟩
  intro α b
  rw [LinearMap.comp_apply, show L (monomialOp α b) = Finsupp.single α b from
    DFunLike.congr_fun hL _, Finsupp.lsum_single]
  rfl

def weyl (x : Point n) : Operator n →ₗ[ℝ] ℝ := (exists_weyl x).choose

theorem weyl_term (x : Point n) (α : Fin n → ℕ) (b : SmoothFn n) :
    weyl x (monomialOp α b) = (-(1/2) : ℝ) ^ multiDeg α * iterPartial α b.val x :=
  (exists_weyl x).choose_spec α b

theorem weyl_mul (x : Point n) {g : Field n} (hg : Smooth g) : weyl x (mulOp g hg) = g x := by
  have H := weyl_term x 0 ⟨g, mem_smoothFn.mpr hg⟩
  rw [monomial_zero, iterPartial_zero] at H
  simpa [multiDeg] using H

theorem weyl_derivative (x : Point n) (i : Fin n) (P : DiffOp n) :
    weyl x (derivativeOp i * evalDiffOp P + evalDiffOp P * derivativeOp i) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero => simp [evalDiffOp_zero]
  | add P Q hp hq =>
    rw [evalDiffOp_add, mul_add, add_mul, add_add_add_comm, map_add, hp, hq, zero_add]
  | single α b =>
    change weyl x (derivativeOp i * monomialOp α b + monomialOp α b * derivativeOp i) = 0
    rw [monomial_left, monomial_right, map_add, map_add, weyl_term, weyl_term,
      multiDeg_add_unitIdx, pow_succ]
    change _ * iterPartial α (partialDeriv i b.val) x + _ + _ = 0
    rw [iterPartial_right α i (mem_smoothFn.mp b.2)]
    ring

end WeakMitter
