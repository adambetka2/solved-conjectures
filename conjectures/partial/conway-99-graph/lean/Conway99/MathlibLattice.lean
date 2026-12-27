module

public import Conway99.RannouLattice
public import Conway99.OddEigenvectors
public import Conway99.MathlibAutomorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_ofMathlib (K : _root_.SimpleGraph V) [DecidableRel K.Adj] (R : Type*)
    [Zero R] [One R] : (SimpleGraph.ofMathlib K).adjMatrix R = K.adjMatrix R := by
  ext u v
  simp only [SimpleGraph.adjMatrix, _root_.SimpleGraph.adjMatrix_apply, Matrix.of_apply]
  by_cases hk : K.Adj u v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (SimpleGraph.ofMathlib K).Adj u v from hk)),
      ite_eq_left_of_eq_true _ _ (eq_true hk)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (SimpleGraph.ofMathlib K).Adj u v from hk)),
      ite_eq_right_of_eq_false _ _ (eq_false hk)]

theorem graph_rannou_det_49 (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    ∃ m : Fin 44 → V → ℚ,
      (∀ i v, ∑ w, K.adjMatrix ℚ v w * m i w = -4 * m i v) ∧
      (∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
        ∃ a : Fin 44 → ℤ, ∀ v, ((9 * c v - 3 * ∑ w, K.adjMatrix ℤ v w * c w + k : ℤ) : ℚ) =
          ∑ i, (a i : ℚ) * m i v) ∧
      (∀ i j, ∃ t : ℤ, ∑ v, m i v * m j v = 63 * t) ∧
      (∀ i, ∃ t : ℤ, ∑ v, m i v * m i v = 126 * t) ∧
      (Matrix.of fun i j => (∑ v, m i v * m j v) / 63).det = 49 ∧
      (∀ x : V → ℚ, (∀ v, ∑ w, K.adjMatrix ℚ v w * x w = -4 * x v) →
        (∀ j, ∃ t : ℤ, ∑ v, x v * m j v = 63 * t) → x ≠ 0 → 126 ≤ ∑ v, x v ^ 2) ∧
      (∀ a b : Fin 44 → ℤ, ∑ v, (∑ i, (a i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (b i : ℚ) * m i v) ^ 2 = 126 →
        ∑ v, (∑ i, (a i : ℚ) * m i v) * (∑ i, (b i : ℚ) * m i v) = 0 ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => ∑ i, (b i : ℚ) * m i v) ∨
        ((fun v => ∑ i, (a i : ℚ) * m i v) = fun v => -∑ i, (b i : ℚ) * m i v)) ∧
      (∀ a : Fin 4 → Fin 44 → ℤ,
        (∀ k, ∑ v, (∑ i, (a k i : ℚ) * m i v) ^ 2 = 126) →
        ∃ k l, k ≠ l ∧ (((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => ∑ i, (a l i : ℚ) * m i v) ∨
          ((fun v => ∑ i, (a k i : ℚ) * m i v) = fun v => -∑ i, (a l i : ℚ) * m i v))) := by
  have hG := isConway99_ofMathlib K h
  have h1 := rannou_det_49_dual hG
  simp only [adjMatrix_ofMathlib] at h1
  simpa [canonicalVector, neighborSum, adjMatrix_ofMathlib] using h1

theorem graph_odd_eigenvector_norm (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) (σ : K ≃g K) (hord : orderOf σ = 2) (φ : V → ℤ)
    (hφ : ∀ v, ∑ w, K.adjMatrix ℤ v w * φ w = -4 * φ v) (hodd : ∀ v, φ (σ v) = -φ v)
    (h0 : φ ≠ 0) : 16 ≤ ∑ v, φ v ^ 2 := by
  have hG := isConway99_ofMathlib K h
  have hord' : orderOf ((autMulEquiv K).symm σ) = 2 := by
    rw [MulEquiv.orderOf_eq]
    exact hord
  refine odd_eigenvector_norm hG hord' (fun v => ?_) (fun v => hodd v) h0
  unfold neighborSum
  rw [adjMatrix_ofMathlib]
  exact hφ v

end Conway99
