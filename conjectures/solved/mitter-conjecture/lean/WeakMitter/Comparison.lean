module

public import WeakMitter.Growth

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set Filter Topology

theorem second_test {f g h : ℝ → ℝ} (hm : IsLocalMax f 0)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hh : Continuous h) : h 0 ≤ 0 := by
  by_contra! h₀
  have H : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 ∧ 0 < h t :=
    Filter.Eventually.and hm (hh.continuousAt.eventually (lt_mem_nhds h₀))
  obtain ⟨r, hr, hR⟩ := Metric.eventually_nhds_iff.mp H
  have h₁ : 0 < r / 2 := by linarith
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g h₁
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  obtain ⟨v, hv, he'⟩ := exists_hasDerivAt_eq_slope g h hu.1
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hp := (hR (y := v) (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]
                              exact hv.2.trans (hu.2.trans (by linarith)))).2
  have hq := (hR (y := r/2) (by rw [Real.dist_eq, sub_zero, abs_of_pos h₁]; linarith)).1
  rw [he', hm.hasDerivAt_eq_zero (hf 0), sub_zero, sub_zero, he, sub_zero] at hp
  exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) h₁.le) hu.1.le)

theorem laplacian_test {g : Field n} (hg : Smooth g) {x : Point n}
    (hm : IsLocalMax g x) : laplacian g x ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => ?_
  let y := fun t : ℝ => x + t • unitVec i
  have hy : Continuous y := continuous_const.add (continuous_id.smul continuous_const)
  have he : y 0 = x := by simp [y]
  have h₀ : IsLocalMax (fun t => g (y t)) 0 :=
    (show IsLocalMax g (y 0) from he.symm ▸ hm).comp_continuous (g := y) hy.continuousAt
  have hl (u : Field n) (hu : Smooth u) (t : ℝ) :
      HasDerivAt (fun v => u (y v)) (partialDeriv i u (y t)) t := by
    rw [← dir_unit]
    exact hasDerivAt_line _ _ hu _
  have H := second_test h₀ (hl g hg) (hl _ (contDiff_partialDeriv i hg))
    ((contDiff_partialDeriv i (contDiff_partialDeriv i hg)).continuous.comp hy)
  simpa only [he] using H

namespace Model

variable (S : Model n m) (s : Block n)

theorem contact_nonpos {g : Field n} (hg : Smooth g) {x : Point n} (c : ℝ)
    (he : g x = c * (S.positive s).val x)
    (hm : IsLocalMax (fun y => g y - c * (S.positive s).val y) x) :
    S.adjoint s g x ≤ 0 := by
  let k := fun y => g y - c * (S.positive s).val y
  have hk : Smooth k := hg.sub (contDiff_const.mul (mem_smoothFn.mp (S.positive s).2))
  have hz : k x = 0 := sub_eq_zero.mpr he
  have hd : dirDeriv (S.drift s x) k x = 0 := by
    have H : fderiv ℝ k x = 0 := hm.fderiv_eq_zero
    simp [dirDeriv, partialDeriv, H]
  rw [← S.adjoint_compare s hg c]
  change S.adjoint s k x ≤ 0
  rw [adjoint, hz, hd]
  linarith [laplacian_test hk hm]

theorem comparison {K : Set (Point n)} (hK : IsCompact K) {g : Field n} (hg : Smooth g)
    {x : Point n} (hx : x ∈ K) (hp : 0 < g x)
    (hi : ∀ y ∈ K, 0 < g y → K ∈ 𝓝 y) :
    ∃ y ∈ K, 0 < g y ∧ S.adjoint s g y ≤ 0 := by
  let f := fun y => g y / (S.positive s).val y
  have hc : Continuous f := hg.continuous.div (mem_smoothFn.mp (S.positive s).2).continuous
    (S.positive_ne s)
  have hpos (y : Point n) : 0 < (S.positive s).val y := Real.exp_pos _
  obtain ⟨y, hy, hm⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hfy : 0 < f y := lt_of_lt_of_le (div_pos hp (hpos x)) (hm hx)
  have he : g y = f y * (S.positive s).val y := (div_mul_cancel₀ _ (S.positive_ne s y)).symm
  have hgy : 0 < g y := he.symm ▸ mul_pos hfy (hpos y)
  refine ⟨y, hy, hgy, S.contact_nonpos s hg (f y) he ?_⟩
  have H := hi y hy hgy
  filter_upwards [H] with z hz
  change g z - _ ≤ g y - _
  rw [sub_eq_zero.mpr he, sub_nonpos]
  exact (div_le_iff₀ (hpos z)).mp (hm hz)

end Model

end WeakMitter
