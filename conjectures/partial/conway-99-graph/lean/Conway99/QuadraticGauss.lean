module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Complex Filter Topology

theorem norm_theta_term_real {z : ℂ} (hz : z.im = 0) (n : ℤ) (a T : ℝ) :
    ‖jacobiTheta₂_term n z (a + I * T)‖ = Real.exp (-Real.pi * n ^ 2 * T) := by
  rw [norm_jacobiTheta₂_term, hz]
  congr 1
  simp

theorem tendsto_theta_one {z : ℂ} (hz : z.im = 0) (a : ℝ) :
    Tendsto (fun T : ℝ => jacobiTheta₂ z (a + I * T)) atTop (𝓝 1) := by
  have hsum : Summable fun n : ℤ => Real.exp (-Real.pi * n ^ 2 * 1) := by
    have h := ((summable_jacobiTheta₂_term_iff 0 (((0 : ℝ) : ℂ) + I * ((1 : ℝ) : ℂ))).mpr
      (by simp)).norm
    refine h.congr fun n => ?_
    exact norm_theta_term_real (z := 0) (by simp) n 0 1
  have h1 : Tendsto (fun T : ℝ => ∑' n : ℤ, jacobiTheta₂_term n z (a + I * T)) atTop
      (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) ?_
    · by_cases hn : n = 0
      · subst hn
        simp only [↓reduceIte]
        refine tendsto_const_nhds.congr fun T => ?_
        simp [jacobiTheta₂_term]
      · simp only [hn, ↓reduceIte]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_theta_term_real hz]
        have hpos : 0 < Real.pi * (n : ℝ) ^ 2 := by
          have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          positivity
        have h2 : Tendsto (fun T : ℝ => -(Real.pi * (n : ℝ) ^ 2) * T) atTop atBot :=
          tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hpos)
        refine (Real.tendsto_exp_atBot.comp h2).congr fun T => ?_
        simp only [Function.comp_apply]
        ring_nf
    · filter_upwards [eventually_ge_atTop 1] with T hT n
      rw [norm_theta_term_real hz]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
      nlinarith
  rw [tsum_ite_eq] at h1
  exact h1

theorem term_split (m : ℕ) (hm : 0 < m) (q : ℤ) (x : ℕ) (y : ℝ) :
    jacobiTheta₂_term (q * ((2 * m : ℕ) : ℤ) + x) 0 (1 / ((2 * m : ℕ) : ℂ) + I * y) =
      cexp (Real.pi * I * x ^ 2 / ((2 * m : ℕ) : ℂ)) * cexp (-Real.pi * y * x ^ 2) *
        jacobiTheta₂_term q (I * ((2 * m : ℕ) : ℂ) * x * y) (I * ((2 * m : ℕ) : ℂ) ^ 2 * y) := by
  have hc : ((2 * m : ℕ) : ℂ) ≠ 0 := by
    have : (2 * m : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  unfold jacobiTheta₂_term
  rw [← Complex.exp_add, ← Complex.exp_add]
  have h : 2 * ↑Real.pi * I * ((q * ((2 * m : ℕ) : ℤ) + x : ℤ) : ℂ) * 0 +
      ↑Real.pi * I * ((q * ((2 * m : ℕ) : ℤ) + x : ℤ) : ℂ) ^ 2 *
        (1 / ((2 * m : ℕ) : ℂ) + I * y) =
      ↑Real.pi * I * x ^ 2 / ((2 * m : ℕ) : ℂ) + -↑Real.pi * y * x ^ 2 +
        (2 * ↑Real.pi * I * q * (I * ((2 * m : ℕ) : ℂ) * x * y) +
          ↑Real.pi * I * q ^ 2 * (I * ((2 * m : ℕ) : ℂ) ^ 2 * y)) +
      ((q ^ 2 * m + q * x : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [h, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem fiber_theta (c : ℂ) (hc : c ≠ 0) (x : ℂ) (y : ℝ) (hy : y ≠ 0) :
    jacobiTheta₂ (I * c * x * y) (I * c ^ 2 * y) =
      cexp (Real.pi * y * x ^ 2) * (1 / (c ^ 2 * y) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ (x / c) (I / (c ^ 2 * y)) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  rw [jacobiTheta₂_functional_equation]
  have h1 : -I * (I * c ^ 2 * y) = c ^ 2 * y := by
    ring_nf
    rw [I_sq]
    ring
  have h2 : -Real.pi * I * (I * c * x * y) ^ 2 / (I * c ^ 2 * y) = Real.pi * y * x ^ 2 := by
    field_simp
    ring_nf
    rw [I_sq]
    ring_nf
  have h3 : I * c * x * y / (I * c ^ 2 * y) = x / c := by
    field_simp
  have h4 : -1 / (I * c ^ 2 * y) = I / (c ^ 2 * y) := by
    field_simp
    rw [I_sq]
  rw [h1, h2, h3, h4]
  ring

theorem theta_split (m : ℕ) (hm : 0 < m) (y : ℝ) (hy : 0 < y) :
    jacobiTheta₂ 0 (1 / ((2 * m : ℕ) : ℂ) + I * y) =
      ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / ((2 * m : ℕ) : ℂ)) *
        (1 / (((2 * m : ℕ) : ℂ) ^ 2 * y) ^ (1 / 2 : ℂ)) *
          jacobiTheta₂ (((x : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ)) (I / (((2 * m : ℕ) : ℂ) ^ 2 * y)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  set c : ℂ := ((2 * m : ℕ) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    have : (2 * m : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hτ : 0 < (1 / c + I * y).im := by simp [hcdef, hy]
  have hA := hasSum_jacobiTheta₂_term 0 hτ
  have hB := (Equiv.hasSum_iff (Int.divModEquiv (2 * m)).symm).mpr hA
  have hC := (Equiv.hasSum_iff (Equiv.prodComm (Fin (2 * m)) ℤ)).mpr hB
  have hfib : ∀ x : Fin (2 * m), HasSum
      (fun q : ℤ => (((fun n => jacobiTheta₂_term n 0 (1 / c + I * y)) ∘
        (Int.divModEquiv (2 * m)).symm) ∘ Equiv.prodComm (Fin (2 * m)) ℤ) (x, q))
      (cexp (Real.pi * I * (x : ℕ) ^ 2 / c) * (1 / (c ^ 2 * y) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I / (c ^ 2 * y))) := by
    intro x
    have hτ' : 0 < (I * c ^ 2 * y).im := by
      have h1 : (I * c ^ 2 * (y : ℂ)).im = ((2 * m : ℕ) : ℝ) ^ 2 * y := by
        simp [hcdef, Complex.mul_im, pow_two]
      rw [h1]
      have : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
        have : 0 < 2 * m := by omega
        exact_mod_cast this
      positivity
    have h2 := (hasSum_jacobiTheta₂_term (I * c * ((x : ℕ) : ℂ) * y) hτ').mul_left
      (cexp (Real.pi * I * (x : ℕ) ^ 2 / c) * cexp (-Real.pi * y * ((x : ℕ) : ℂ) ^ 2))
    rw [fiber_theta c hc _ y hy.ne'] at h2
    convert h2 using 1
    · funext q
      simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Int.divModEquiv]
      simp only [Equiv.coe_fn_symm_mk]
      rw [hcdef]
      exact_mod_cast term_split m hm q x y
    · have h3 : cexp (-Real.pi * y * ((x : ℕ) : ℂ) ^ 2) * cexp (Real.pi * y * ((x : ℕ) : ℂ) ^ 2) = 1 := by
        rw [← Complex.exp_add]
        simp
      linear_combination (cexp (Real.pi * I * (x : ℕ) ^ 2 / c) * (1 / (c ^ 2 * y) ^ (1 / 2 : ℂ)) *
        jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I / (c ^ 2 * y))) * h3.symm
  have hD := hC.prod_fiberwise hfib
  exact (hD.unique (hasSum_fintype _))

theorem theta_add_even (z τ : ℂ) (k : ℕ) : jacobiTheta₂ z (τ + 2 * k) = jacobiTheta₂ z τ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show τ + 2 * ((k + 1 : ℕ) : ℂ) = (τ + 2 * k) + 2 by push_cast; ring, jacobiTheta₂_add_right,
      ih]

theorem theta_zero_fe (τ : ℂ) : jacobiTheta₂ 0 τ = 1 / (-I * τ) ^ (1 / 2 : ℂ) *
    jacobiTheta₂ 0 (-1 / τ) := by
  rw [jacobiTheta₂_functional_equation]
  simp

theorem theta_modular (m : ℕ) (hm : 0 < m) (y : ℝ) (hy : 0 < y) :
    jacobiTheta₂ 0 (1 / ((2 * m : ℕ) : ℂ) + I * y) =
      1 / (-I * (1 / ((2 * m : ℕ) : ℂ) + I * y)) ^ (1 / 2 : ℂ) *
        (1 / (-I * (I * ((2 * m : ℕ) : ℂ) ^ 2 * y / (1 + I * ((2 * m : ℕ) : ℂ) * y))) ^
          (1 / 2 : ℂ)) *
        jacobiTheta₂ 0 (-1 / ((2 * m : ℕ) : ℂ) + I / (((2 * m : ℕ) : ℂ) ^ 2 * y)) := by
  set c : ℂ := ((2 * m : ℕ) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef]
    have : (2 * m : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hτ : (1 / c + I * y) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hcdef] at this
    linarith
  have hu : (1 + I * c * y) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hcdef] at this
  have hw : -1 / (1 / c + I * y) + 2 * (m : ℂ) = I * c ^ 2 * y / (1 + I * c * y) := by
    have h2m : (2 * (m : ℂ)) = c := by rw [hcdef]; push_cast; ring
    rw [h2m]
    have h1 : 1 / c + I * y = (1 + I * c * y) / c := by field_simp
    rw [h1]
    field_simp
    ring
  have hw0 : I * c ^ 2 * y / (1 + I * c * y) ≠ 0 := by
    have : I * c ^ 2 * y ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero I_ne_zero (pow_ne_zero 2 hc)) hy'
    exact div_ne_zero this hu
  have hw' : -1 / (I * c ^ 2 * y / (1 + I * c * y)) = -1 / c + I / (c ^ 2 * y) := by
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [theta_zero_fe (1 / c + I * y), ← theta_add_even 0 (-1 / (1 / c + I * y)) m, hw,
    theta_zero_fe (I * c ^ 2 * y / (1 + I * c * y)), hw']
  ring

theorem gauss_identity (m : ℕ) (hm : 0 < m) (T : ℝ) (hT : 0 < T) :
    ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / ((2 * m : ℕ) : ℂ)) *
        jacobiTheta₂ (((x : ℕ) : ℂ) / ((2 * m : ℕ) : ℂ)) (I * T) =
      1 / (-I * (1 / ((2 * m : ℕ) : ℂ) + I * ((1 / (((2 * m : ℕ) : ℝ) ^ 2 * T) : ℝ) : ℂ))) ^
          (1 / 2 : ℂ) *
        (1 + I / (((2 * m : ℕ) : ℂ) * T)) ^ (1 / 2 : ℂ) *
        jacobiTheta₂ 0 (-1 / ((2 * m : ℕ) : ℂ) + I * T) := by
  set c : ℂ := ((2 * m : ℕ) : ℂ) with hcdef
  have hcr : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : 0 < 2 * m := by omega
    exact_mod_cast this
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact_mod_cast hcr.ne'
  set y : ℝ := 1 / (((2 * m : ℕ) : ℝ) ^ 2 * T) with hydef
  have hy : 0 < y := by positivity
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hcy : c ^ 2 * (y : ℂ) = ((1 / T : ℝ) : ℂ) := by
    rw [hydef, hcdef]
    push_cast
    field_simp
  have hIT : I / (c ^ 2 * y) = I * T := by
    rw [hcy]
    push_cast
    field_simp
  have hsplit := theta_split m hm y hy
  have hmod := theta_modular m hm y hy
  rw [← hcdef, hIT] at hsplit
  rw [← hcdef, hIT] at hmod
  have hK : 1 / (c ^ 2 * (y : ℂ)) ^ (1 / 2 : ℂ) = 1 / ((1 / T : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [hcy]
  have hs0 : ((1 / T : ℝ) : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast (one_div_pos.mpr hT).ne')
  have hu : (1 + I / (c * T)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hcdef, Complex.div_re] at this
  have hw : -I * (I * c ^ 2 * y / (1 + I * c * y)) = ((1 / T : ℝ) : ℂ) * (1 + I / (c * T))⁻¹ := by
    have h1 : I * c * (y : ℂ) = I / (c * T) := by
      rw [hydef, hcdef]
      push_cast
      field_simp
    rw [h1]
    have h2 : -I * (I * c ^ 2 * y / (1 + I / (c * T))) = (c ^ 2 * y) / (1 + I / (c * T)) := by
      ring_nf
      rw [I_sq]
      ring
    rw [h2, hcy, div_eq_mul_inv]
  have harg : (1 + I / (c * T)).arg ≠ Real.pi := by
    intro h
    have h1 := Complex.arg_eq_pi_iff.mp h
    have h2 : (1 + I / (c * T)).re = 1 := by
      simp [hcdef, Complex.div_re]
    linarith [h1.1]
  have hw2 : 1 / (-I * (I * c ^ 2 * y / (1 + I * c * y))) ^ (1 / 2 : ℂ) =
      (1 + I / (c * T)) ^ (1 / 2 : ℂ) / ((1 / T : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    rw [hw, Complex.ofReal_mul_cpow (one_div_pos.mpr hT).le, Complex.inv_cpow _ _ harg]
    have h3 : (1 + I / (c * T)) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      push Not
      intro h
      exact absurd h hu
    field_simp
  rw [hmod, hw2] at hsplit
  have hsum : ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / c) *
      (1 / (c ^ 2 * y) ^ (1 / 2 : ℂ)) * jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I * T) =
      (1 / ((1 / T : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * ∑ x : Fin (2 * m),
        cexp (Real.pi * I * (x : ℕ) ^ 2 / c) * jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I * T) := by
    rw [Finset.mul_sum, hK]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum] at hsplit
  set S := ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / c) *
    jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I * T)
  set s := ((1 / T : ℝ) : ℂ) ^ (1 / 2 : ℂ)
  calc S = s * (1 / s * S) := by field_simp
    _ = s * (1 / (-I * (1 / c + I * ↑y)) ^ (1 / 2 : ℂ) * ((1 + I / (c * ↑T)) ^ (1 / 2 : ℂ) / s) *
          jacobiTheta₂ 0 (-1 / c + I * ↑T)) := by rw [hsplit]
    _ = _ := by field_simp

theorem gauss_sum_even (m : ℕ) (hm : 0 < m) :
    ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / ((2 * m : ℕ) : ℂ)) =
      1 / (-I / ((2 * m : ℕ) : ℂ)) ^ (1 / 2 : ℂ) := by
  set c : ℂ := ((2 * m : ℕ) : ℂ) with hcdef
  have hcr : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : 0 < 2 * m := by omega
    exact_mod_cast this
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact_mod_cast hcr.ne'
  have hL : Tendsto (fun T : ℝ => ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / c) *
      jacobiTheta₂ (((x : ℕ) : ℂ) / c) (I * T)) atTop
      (𝓝 (∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / c) * 1)) := by
    refine tendsto_finsetSum _ fun x _ => (tendsto_theta_one (z := ((x : ℕ) : ℂ) / c) ?_ 0
      |>.congr fun T => by simp).const_mul _
    rw [hcdef]
    simp [Complex.div_im]
  simp only [mul_one] at hL
  have hy : Tendsto (fun T : ℝ => ((1 / (((2 * m : ℕ) : ℝ) ^ 2 * T) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 1 / (((2 * m : ℕ) : ℝ) ^ 2 * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simp only [Complex.ofReal_zero] at h2
    exact h2
  have hA0 : (-I / c) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    rw [hcdef]
    simp [Complex.div_im]
    omega
  have hA : Tendsto (fun T : ℝ => 1 / (-I * (1 / c + I *
      ((1 / (((2 * m : ℕ) : ℝ) ^ 2 * T) : ℝ) : ℂ))) ^ (1 / 2 : ℂ)) atTop
      (𝓝 (1 / (-I / c) ^ (1 / 2 : ℂ))) := by
    have h1 : Tendsto (fun T : ℝ => -I * (1 / c + I *
        ((1 / (((2 * m : ℕ) : ℝ) ^ 2 * T) : ℝ) : ℂ))) atTop (𝓝 (-I / c)) := by
      have h2 := ((tendsto_const_nhds (x := 1 / c)).add (hy.const_mul I)).const_mul (-I)
      simpa [div_eq_mul_inv] using h2
    have h3 := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hA0).tendsto.comp h1
    have h4 : (-I / c) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      push Not
      intro h
      exact absurd h (div_ne_zero (neg_ne_zero.mpr I_ne_zero) hc)
    exact tendsto_const_nhds.div h3 h4
  have hU : Tendsto (fun T : ℝ => (1 + I / (c * T)) ^ (1 / 2 : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ => (1 + I / (c * T) : ℂ)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun T : ℝ => ((T : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
        simp only [Complex.ofReal_zero] at h3
        exact h3.congr fun T => by simp
      have h4 := (h2.const_mul (I / c)).const_add 1
      simp only [mul_zero, add_zero] at h4
      refine h4.congr fun T => ?_
      field_simp
    have h5 := (continuousAt_cpow_const (b := (1 / 2 : ℂ))
      (Complex.one_mem_slitPlane)).tendsto.comp h1
    rw [Complex.one_cpow] at h5
    exact h5
  have hTh : Tendsto (fun T : ℝ => jacobiTheta₂ 0 (-1 / c + I * T)) atTop (𝓝 1) := by
    refine (tendsto_theta_one (z := 0) (by simp) (-1 / ((2 * m : ℕ) : ℝ))).congr fun T => ?_
    rw [hcdef]
    push_cast
    ring_nf
  have hR := (hA.mul hU).mul hTh
  simp only [mul_one] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with T hT
  exact (gauss_identity m hm T hT).symm

theorem inv_cpow_neg_I_div (r : ℝ) (hr : 0 < r) :
    1 / (-I / (r : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * cexp (Real.pi * I / 4) := by
  have h1 : -I / (r : ℂ) = ((1 / r : ℝ) : ℂ) * (-I) := by
    push_cast
    ring
  rw [h1, Complex.ofReal_mul_cpow (one_div_pos.mpr hr).le]
  have h2 : (-I) ^ (1 / 2 : ℂ) = cexp (-(Real.pi * I / 4)) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]
    congr 1
    ring
  have h3 : ((1 / r : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt r : ℝ) : ℂ)⁻¹ := by
    have h6 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← h6, ← Complex.ofReal_cpow (one_div_pos.mpr hr).le, ← Real.sqrt_eq_rpow,
      Real.sqrt_div' 1 hr.le, Real.sqrt_one]
    push_cast
    ring
  rw [h2, h3, Complex.exp_neg]
  have h4 : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hr).ne'
  have h5 := Complex.exp_ne_zero (Real.pi * I / 4)
  field_simp

theorem gauss_sum_even_eq (m : ℕ) (hm : 0 < m) :
    ∑ x : Fin (2 * m), cexp (Real.pi * I * (x : ℕ) ^ 2 / ((2 * m : ℕ) : ℂ)) =
      (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) * cexp (Real.pi * I / 4) := by
  have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    have : 0 < 2 * m := by omega
    exact_mod_cast this
  rw [gauss_sum_even m hm, ← inv_cpow_neg_I_div _ hpos]
  push_cast
  rfl

