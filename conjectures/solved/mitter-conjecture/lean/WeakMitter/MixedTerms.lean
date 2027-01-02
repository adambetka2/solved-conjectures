module

public import WeakMitter.Rank

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem Axes.radial_constant (U : Axes n) (d b : Point n) (c : ℝ)
    (s : Block n) (x : Point n) :
    U.diag d b c (part sᶜ x) =
    U.diag d b c x + (-(3/2) : ℝ) * radialDeriv s (U.diag d b c) x +
      1/2 * radialDeriv s (radialDeriv s (U.diag d b c)) x := by
  let g := U.diag d b c
  have hg : Smooth (radialDeriv s g) := quad_radial s g ▸
    pairing_smooth (quad_smooth s) (U.diag_smooth d b c)
  have he := scale_derivative s hg x 1
  have ht := ((((hasDerivAt_id' (1 : ℝ)).pow 2).const_mul
    (2 * U.second d (part s x))).add
    ((hasDerivAt_id' 1).const_mul (U.first d b (part sᶜ x) (part s x))))
  unfold g at he
  simp_rw [U.diag_radial] at he
  have H := he.unique ht
  have h₀ := U.diag_scale d b c s x 1
  have h₁ := U.diag_radial d b c s x 1
  rw [scale_one] at h₀ h₁ H
  rw [radialDeriv_eq s (radialDeriv _ _)]
  norm_num at H
  linarith

theorem Axes.deriv_midpoint (U : Axes n) (d b : Point n) (c : ℝ)
    (x : Point n) (i : Fin n) :
    partialDeriv i (U.diag d b c) x + partialDeriv i (U.diag d b c) (-x) =
    2 * partialDeriv i (U.diag d b c) 0 := by
  simp only [← dir_unit, U.diag_direction, Axes.first, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₀ : U.view 0 j = 0 := by simp [Axes.view]
  have h₁ : U.view (-x) j = -U.view x j := by simp [Axes.view]
  simp only [Axes.slope, h₀, h₁]
  ring

theorem affine_midpoint {g : Field n} (hg : IsAffine g) (x : Point n) :
    g x + g (-x) = 2 * g 0 := by
  obtain ⟨a, b, h⟩ := hg
  rw [h, h, h]
  simp
  ring

theorem norm_midpoint {a b c : Point n} (h : ∀ i, a i + b i = 2 * c i)
    (he : lengthSq a + lengthSq b = 2 * lengthSq c) : a = c := by
  have H : ∑ i, (a i - c i)^2 = 0 := by
    have hh : 2 * ∑ i, (a i - c i)^2 = lengthSq a + lengthSq b - 2 * lengthSq c := by
      simp only [lengthSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show b i = 2 * c i - a i by linarith [h i]]
      ring
    linarith
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp H i (Finset.mem_univ _)))

namespace Model

variable (S : Model n m) {s : Block n}

theorem radial_contains (hq : S.Contains (quad s)) {g : Field n} (hg : S.Contains g) :
    S.Contains (radialDeriv s g) := by
  rw [← quad_radial]
  exact S.closed.pair hq hg

theorem restricted_independent (hS : S.finite) (hq : S.Contains (quad s))
    {g : Field n} (hg : S.Contains g) : S.Independent s (fun x => g (part sᶜ x)) := by
  constructor
  · have h₁ := S.radial_contains hq hg
    have h₂ := S.radial_contains hq h₁
    have H := S.closed.add (S.closed.add hg (S.closed.smul (-(3/2)) h₁))
      (S.closed.smul (1/2) h₂)
    convert H using 1
    obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
    exact funext (U.radial_constant d b c s)
  · intro i hi
    have hs : Smooth (fun x => g (part sᶜ x)) := hg.choose.comp (part_smooth sᶜ)
    funext x
    exact part_deriv sᶜ hs (fun y => by rw [part_idem]) (by simpa using hi) x

theorem no_mixed_linear (hS : S.finite) (hmax : S.MaxProjection s)
    (hq : S.Contains (quad s)) {g : Field n} (hg : S.Contains g) (hw : radialDeriv s g = g) :
    ∃ a : Point n, part s a = a ∧ g = dot s a := by
  have h := S.independent_affine hS hmax hq
    (S.restricted_independent hS hq (S.closed.pair hg hg))
  have he (x : Point n) : gradient g (part sᶜ x) = gradient g 0 := by
    apply norm_midpoint (b := gradient g (-(part sᶜ x)))
    · obtain ⟨U, d, b, c, rfl⟩ := S.diagonalize hS hg
      exact U.deriv_midpoint d b c _
    · have h' := affine_midpoint h x
      have hn : part sᶜ (-x) = -(part sᶜ x) := by
        funext i
        by_cases hi : i ∈ sᶜ <;> simp [part, hi]
      have h₀ : part sᶜ (0 : Point n) = 0 := by ext; simp [part]
      simp only [hn, h₀, pairing, ← sq] at h'
      exact h'
  refine ⟨part s (gradient g 0), part_idem _ _, ?_⟩
  funext x
  rw [S.weight_one_value hS hg hw, dot_flip]
  change ∑ i, part s x i * gradient g (part sᶜ x) i = _
  rw [he x, dot_part]
  exact Finset.sum_congr rfl fun i hi => by rw [part_mem s hi]

end Model

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem one_radical (hS : S.finite) (hmax : S.MaxProjection s) {P : S.algebra}
    (hp : Highest R.H R.e 1 P) (hd : S.degree P ≤ 0) : P ∈ LieAlgebra.radical ℝ S.algebra := by
  obtain ⟨g, hg, he⟩ := S.multiplier hd
  have h := R.multiplier_weight he hp.2
  rw [one_smul] at h
  obtain ⟨a, ha, rfl⟩ := S.no_mixed_linear hS hmax (S.contains R.radial) (S.contains he) h
  exact R.linear_radical hS ha he

end Dilation

end WeakMitter
