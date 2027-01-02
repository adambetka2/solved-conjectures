module

public import WeakMitter.Weyl
public import WeakMitter.QuadraticWeights

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem symmetrized_induction (U : Operator n → ℝ)
    (hadd : ∀ P Q, U (P + Q) = U P + U Q)
    (hm : ∀ g (hg : Smooth g), U (mulOp g hg) = 0)
    (hd : ∀ (i : Fin n) (P : DiffOp n),
      U (derivativeOp i * evalDiffOp P + evalDiffOp P * derivativeOp i) = 0)
    (P : DiffOp n) : U (evalDiffOp P) = 0 := by
  induction P using Finsupp.induction_linear with
  | zero =>
    rw [evalDiffOp_zero]
    have h := hadd 0 0
    rw [zero_add] at h
    linarith
  | add P Q hp hq => rw [evalDiffOp_add, hadd, hp, hq, zero_add]
  | single α b =>
    change U (monomialOp α b) = 0
    induction α using multi_induction generalizing b with
    | h0 => rw [monomial_zero]; exact hm _ _
    | hs α i ih =>
      have h := hd i (Finsupp.single α b)
      change U (derivativeOp i * monomialOp α b + monomialOp α b * derivativeOp i) = 0 at h
      rw [monomial_right, monomial_left, hadd, hadd, ih] at h
      linarith

theorem mulOp_product {a b : Field n} (ha : Smooth a) (hb : Smooth b) :
    mulOp a ha * mulOp b hb = mulOp (fun y => a y * b y) (ha.mul hb) := by
  ext φ x
  exact (mul_assoc (a x) (b x) (φ.val x)).symm

theorem mulOp_const (c : ℝ) : mulOp (n := n) (fun _ => c) contDiff_const = c • (1 : Operator n) := by
  ext φ x
  rfl

theorem swap_plus {R : Type*} [Ring R] (D T M : R) :
    (D*T + T*D)*M + M*(D*T + T*D) =
    D*(T*M + M*T) + (T*M + M*T)*D + (T*(D*M - M*D) - (D*M - M*D)*T) := by
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
  abel

theorem swap_minus {R : Type*} [Ring R] (D T M : R) :
    (D*T + T*D)*M - M*(D*T + T*D) =
    D*(T*M - M*T) + (T*M - M*T)*D + (T*(D*M - M*D) + (D*M - M*D)*T) := by
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
  abel

theorem weyl_affine (x : Point n) {g : Field n} (hg : Smooth g) (hx : g x = 0)
    (hl : ∀ i, ∃ c : ℝ, partialDeriv i g = fun _ => c) (P : DiffOp n) :
    weyl x (evalDiffOp P * mulOp g hg + mulOp g hg * evalDiffOp P) = 0 := by
  let M := mulOp g hg
  refine symmetrized_induction (fun Q => weyl x (Q * M + M * Q)) ?_ ?_ ?_ P
  · intro U V
    rw [add_mul, mul_add, add_add_add_comm, map_add]
  · intro f hf
    unfold M
    rw [map_add, mulOp_product, mulOp_product, weyl_mul, weyl_mul, hx]
    ring
  · intro i Q
    let D := derivativeOp i
    let T := evalDiffOp Q
    let A := T * M + M * T
    have hT : weyl x (D * A + A * D) = 0 := by
      have h := weyl_derivative x i
        (mulDiffOp Q (mulDiffOp0 g hg) + mulDiffOp (mulDiffOp0 g hg) Q)
      rw [evalDiffOp_add, evalDiffOp_mulDiffOp, evalDiffOp_mulDiffOp, evalDiffOp_mulDiffOp0] at h
      exact h
    obtain ⟨c, hc⟩ := hl i
    have hD : D * M - M * D = c • (1 : Operator n) := by
      change ⁅derivativeOp i, mulOp g hg⁆ = _
      rw [derivative_mul]
      convert mulOp_const c using 1
      congr 1
    have he : (D * T + T * D) * M + M * (D * T + T * D) =
        D * A + A * D + (T * (D*M - M*D) - (D*M - M*D)*T) := swap_plus D T M
    rw [he, hD, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, add_zero]
    exact hT

theorem weyl_quadratic (x : Point n) {g : Field n} (hg : Smooth g)
    (hx : ∀ i, partialDeriv i g x = 0)
    (hl : ∀ i j, ∃ c : ℝ, partialDeriv j (partialDeriv i g) = fun _ => c)
    (P : DiffOp n) : weyl x ⁅evalDiffOp P, mulOp g hg⁆ = 0 := by
  let M := mulOp g hg
  refine symmetrized_induction (fun Q => weyl x ⁅Q, M⁆) ?_ ?_ ?_ P
  · intro U V
    rw [add_lie, map_add]
  · intro f hf
    unfold M
    rw [mulOp_commute, map_zero]
  · intro i Q
    let D := derivativeOp i
    let T := evalDiffOp Q
    let A := T * M - M * T
    have hT : weyl x (D * A + A * D) = 0 := by
      have h := weyl_derivative x i (bracketDiffOp Q (mulDiffOp0 g hg))
      rw [evalDiffOp_bracketDiffOp, evalDiffOp_mulDiffOp0] at h
      exact h
    have hD : D * M - M * D = mulOp (partialDeriv i g) (contDiff_partialDeriv i hg) :=
      derivative_mul i hg
    have he : (D * T + T * D) * M - M * (D * T + T * D) =
        D * A + A * D + (T * (D*M - M*D) + (D*M - M*D)*T) := swap_minus D T M
    change weyl x ((D * T + T * D) * M - M * (D * T + T * D)) = 0
    rw [he, map_add, hT, zero_add, hD]
    exact weyl_affine x _ (hx i) (hl i) Q

theorem dir_unit (g : Field n) (i : Fin n) (x : Point n) :
    dirDeriv (unitVec i) g x = partialDeriv i g x := by
  simp [dirDeriv, unitVec, Pi.single_apply, ite_mul]

theorem Axes.constant_hessian (U : Axes n) (d b : Point n) (c : ℝ) (i j : Fin n) :
    ∃ a : ℝ, partialDeriv j (partialDeriv i (U.diag d b c)) = fun _ => a := by
  have he : partialDeriv i (U.diag d b c) = fun y => U.first d b y (unitVec i) := by
    funext y
    rw [← dir_unit, U.diag_direction]
  refine ⟨∑ k, d k * U.axis k j * U.view (unitVec i) k, ?_⟩
  rw [he]
  funext x
  unfold first
  rw [partialDeriv_sum Finset.univ j (fun k y => U.slope d b k y * U.view (unitVec i) k)
    (fun k _ => (U.slope_smooth d b k).mul contDiff_const)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [partialDeriv_mul _ (U.slope_smooth d b k) contDiff_const,
    partialDeriv_const, mul_zero, add_zero]
  unfold slope
  rw [deriv_sum j (contDiff_const.mul (U.view_smooth k)) contDiff_const,
    partialDeriv_const, add_zero, deriv_const_mul j _ (U.view_smooth k), U.deriv_view]

theorem Model.critical_value (S : Model n m) (hS : S.finite)
    {g r : Field n} {hg : Smooth g} {hr : Smooth r}
    (hm : mulOp g hg ∈ S.algebra) (P : S.algebra)
    (he : ⁅P.val, mulOp g hg⁆ = mulOp r hr)
    (x : Point n) (hx : ∀ i, partialDeriv i g x = 0) : r x = 0 := by
  obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS (g := g) ⟨hg, hm⟩
  have H := weyl_quadratic x hg hx (U.constant_hessian d b c) (S.coefficients P)
  rwa [eval_coefficients, he, weyl_mul] at H

end WeakMitter
