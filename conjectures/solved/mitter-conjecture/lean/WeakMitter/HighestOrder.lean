module

public import WeakMitter.Dilation
public import WeakMitter.Scaling
public import WeakMitter.PhaseMaximum

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Filter Topology

theorem at_zero_eq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, t ≠ 0 → f t = g t) : f 0 = g 0 := by
  have he : f =ᶠ[𝓝[≠] (0 : ℝ)] g :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht
  exact tendsto_nhds_unique ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
    (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem double_symbol (s : Block n) {P : DiffOp n} {d : ℕ} {a : ℝ}
    (hn : symbol P d ≠ 0) (ha : a ≠ 0) (hq : shear s (symbol P d) = 0)
    (hw : shear s (transport s (symbol P d)) = a • symbol P d) :
    poisson (transport s (symbol P d)) (symbol P d) ≠ 0 := by
  intro hz
  obtain ⟨l, A, hA, h0, h⟩ := scaled_symbol s hn
  let B := symbol P d
  have hB : Regular B := symbol_regular P d
  have hT := hA.transport' s
  have hs : shear s (A 0) = 0 := by
    funext x p
    refine at_zero_eq ((hA.shear' s).at_point x p) (continuous_const (y := 0)) ?_
    intro t ht
    have H := scale_shear s hB (hA.regular t) (h t) x p
    rw [hq, Pi.zero_apply, Pi.zero_apply, mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht)
  have hd : bracketOn s (transport s (A 0)) (A 0) = 0 := by
    funext x p
    have hc := ((hT.bracket hA s).at_point x p).add
      (continuous_id.mul ((hT.bracket hA sᶜ).at_point x p))
    have HH : ∀ t : ℝ, t ≠ 0 →
        bracketOn s (transport s (A t)) (A t) x p +
          t * bracketOn sᶜ (transport s (A t)) (A t) x p = 0 := by
      intro t ht
      have H := scale_bracket s (hB.transport' s) (hT.regular t) hB (hA.regular t)
        (scale_transport s (hA.regular t) (h t)) (h t) x p
      rw [hz, Pi.zero_apply, Pi.zero_apply, mul_zero] at H
      exact (mul_eq_zero.mp H.symm).resolve_left
        (mul_ne_zero (mul_ne_zero ht (pow_ne_zero _ ht)) (pow_ne_zero _ ht))
    simpa using at_zero_eq hc continuous_const HH
  have ht := transport_zero s (hA.regular 0) hs hd
  have hw' : shear s (transport s (A 0)) = a • A 0 := by
    funext x p
    refine at_zero_eq ((hT.shear' s).at_point x p) (continuous_const.mul (hA.at_point x p)) ?_
    intro t hn'
    have H := scale_shear s (hB.transport' s) (hT.regular t)
      (scale_transport s (hA.regular t) (h t)) x p
    rw [hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, h] at H
    apply mul_left_cancel₀ (mul_ne_zero hn' (pow_ne_zero l hn'))
    rw [← H, Pi.mul_apply]
    ring
  have hz' : shear s (0 : Phase n) = 0 := by
    funext x p
    simp [shear, dp, partialDeriv]
  rw [ht, hz'] at hw'
  exact h0 ((smul_eq_zero.mp hw'.symm).resolve_left ha)

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem double_degree {P : S.algebra} {a : ℝ} (hp : Highest R.H R.e a P)
    (ha : a ≠ 0) (hd : 0 < S.degree P) :
    S.degree ⁅⁅R.lower, P⁆, P⁆ = 2 * S.degree P := by
  obtain ⟨hq, hw, hle, he⟩ := R.principal_equations hp le_rfl hd
  apply S.degree_exact hle
  rw [he, neg_ne_zero]
  exact double_symbol s (symbol_nonzero rfl hd) ha hq hw

theorem highest_zero_order (hS : S.finite) {P : S.algebra} {k : ℕ}
    (hp : Highest R.H R.e k P) (hk : 2 ≤ k) : S.degree P ≤ 0 := by
  by_contra! hd
  obtain ⟨M, hM⟩ := S.degree_bound hS
  have H (j : ℕ) : ∃ (i : ℕ) (Q : S.algebra), 2 ≤ i ∧ Highest R.H R.e i Q ∧
      j < S.degree Q := by
    induction j with
    | zero => exact ⟨_, _, hk, hp, hd⟩
    | succ j ih =>
      obtain ⟨i, Q, hi, hq, hj⟩ := ih
      refine ⟨_, _, ?_, hq.double_lower R.triple hi, ?_⟩
      · omega
      · rw [R.double_degree hq (by exact_mod_cast (show i ≠ 0 by omega)) (by omega)]
        omega
  obtain ⟨_, Q, _, _, hQ⟩ := H M
  exact hQ.not_ge (hM Q)

theorem highest_two (hS : S.finite) {P : S.algebra}
    (hp : Highest R.H R.e 2 P) : S.degree P ≤ 0 :=
  R.highest_zero_order hS (k := 2) (by simpa using hp) le_rfl

end Dilation

end WeakMitter
