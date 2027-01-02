module

public import Digitization.Capacity.ProjectionLoss

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped InnerProductSpace
open Finset Module
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R ι : Type} [Fintype R] [Fintype ι]

variable {D m : ℕ}

lemma pure_test (w x : H) :
    expect (InnerProductSpace.rankOne ℂ w w).toLinearMap x = ‖⟪w,x⟫_ℂ‖ ^ 2 := by
  change (⟪x, ⟪w,x⟫_ℂ • w⟫_ℂ).re = _
  rw [inner_smul_right, ← inner_conj_symm x w, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

private lemma pure_effect (w : H) (hw : ‖w‖ ^ 2 = 1) :
    IsEffect (InnerProductSpace.rankOne ℂ w w).toLinearMap := by
  intro x
  rw [pure_test]
  refine ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_⟩
  rw [mul_pow, hw, one_mul]

section Branch

variable [FiniteDimensional ℂ H]

private lemma branch_overlap (v : Fin D → H) (hv : Orthonormal ℂ v)
    (K : H →ₗ[ℂ] H) (hr : finrank ℂ (LinearMap.range K) ≤ m) :
    ‖∑ j, ⟪v j, K (v j)⟫_ℂ‖ ^ 2 ≤ (m : ℝ) * ∑ j, ‖K (v j)‖ ^ 2 := by
  let S := LinearMap.range K
  let b := stdOrthonormalBasis ℂ S
  have hb : ∑ j, ‖S.orthogonalProjectionOnto (v j)‖ ^ 2 ≤ (m : ℝ) := by
    calc
      _ = ∑ j, ∑ i, ‖⟪v j, (b i : H)⟫_ℂ‖ ^ 2 := by
        refine sum_congr rfl fun j _ => ?_
        rw [← b.sum_sq_norm_inner_left]
        simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
      _ ≤ ∑ _i : Fin (finrank ℂ S), (1 : ℝ) := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        refine (hv.sum_inner_products_le (b i : H)).trans ?_
        change ‖b i‖ ^ 2 ≤ 1
        rw [b.orthonormal.1 i, one_pow]
      _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr hr
  have hi : ‖∑ j, ⟪v j, K (v j)⟫_ℂ‖ ≤
      ∑ j, ‖S.orthogonalProjectionOnto (v j)‖ * ‖K (v j)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    let w : S := ⟨K (v j), v j, rfl⟩
    change ‖⟪v j, (w : H)⟫_ℂ‖ ≤ _
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact norm_inner_le_norm _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))

theorem register_overlap (v : Fin D → H) (hv : Orthonormal ℂ v)
    (K : ι → H →ₗ[ℂ] H) (hK : Register K m) :
    ∑ i, ‖∑ j, ⟪v j, K i (v j)⟫_ℂ‖ ^ 2 ≤ (m : ℝ) * D := by
  refine (sum_le_sum (s := univ) (fun i _ => branch_overlap v hv (K i) (hK.2 i))).trans ?_
  rw [← mul_sum, sum_comm]
  simp [hK.1, hv.1]

end Branch

private def flagged (u : H) (v : Fin D → H) (r y : ℝ) : Joint H (Option (Fin D)) :=
  WithLp.toLp 2 (fun j => match j with
    | none => (r : ℂ) • u
    | some i => (y : ℂ) • v i)

private lemma flagged_norm (u : H) (v : Fin D → H) (hu : ‖u‖ = 1)
    (hv : Orthonormal ℂ v) (r y : ℝ) :
    ‖flagged u v r y‖ ^ 2 = r ^ 2 + D * y ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  simp [flagged, norm_smul, hu, hv.1, sq_abs]

private lemma expect_scale (A : H →ₗ[ℂ] H) (x : H) (r : ℝ) :
    expect A ((r : ℂ) • x) = r ^ 2 * expect A x := by
  simp only [expect, map_smul, inner_smul_left, inner_smul_right]
  simp [Complex.mul_re]
  ring

private lemma flagged_energy (A : H →ₗ[ℂ] H) (u : H) (v : Fin D → H) (hu : A u = 0)
    (r y : ℝ) :
    meanEnergy A (flagged u v r y) = y ^ 2 * ∑ j, expect A (v j) := by
  rw [meanEnergy, Fintype.sum_option]
  change expect A ((r : ℂ) • u) + (∑ j, expect A ((y : ℂ) • v j)) = _
  have hx : expect A u = 0 := by simp [expect, hu]
  simp only [expect_scale, hx, mul_zero, zero_add, mul_sum]

private lemma flagged_overlap (u : H) (v : Fin D → H) (r y a b : ℝ)
    (K : H →ₗ[ℂ] H) :
    ⟪flagged u v a b, act K (flagged u v r y)⟫_ℂ =
      ((a*r : ℝ) : ℂ) * ⟪u, K u⟫_ℂ + ((b*y : ℝ) : ℂ) * ∑ j, ⟪v j, K (v j)⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  change ⟪(a : ℂ) • u, K ((r : ℂ) • u)⟫_ℂ +
    ∑ j, ⟪(b : ℂ) • v j, K ((y : ℂ) • v j)⟫_ℂ = _
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.ofReal_mul, mul_assoc, mul_sum, mul_left_comm]

private lemma two_norm_sum (x y : ι → ℂ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ∑ i, ‖x i‖ ^ 2 ≤ u ^ 2) (hy : ∑ i, ‖y i‖ ^ 2 ≤ v ^ 2) :
    ∑ i, ‖x i + y i‖ ^ 2 ≤ (u + v) ^ 2 := by
  have hc : ∑ i, ‖x i‖ * ‖y i‖ ≤ u * v := by
    apply le_of_sq_le_sq _ (mul_nonneg hu hv)
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul hx hy (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, (‖x i‖ ^ 2 + 2 * (‖x i‖ * ‖y i‖) + ‖y i‖ ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
      linarith

private lemma scaled_sum (f : ι → ℂ) {a b : ℝ}
    (h : ∑ i, ‖f i‖ ^ 2 ≤ b ^ 2) :
    ∑ i, ‖(a : ℂ) * f i‖ ^ 2 ≤ (a*b) ^ 2 := by
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private lemma optimum_test {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (h : r ^ 2 + s ^ 2 = 1) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a ^ 2 + b ^ 2 = 1 ∧
      (a*r + b*s) ^ 2 = (a*r) ^ 2 + loss (s ^ 2) := by
  let f := loss (s ^ 2)
  obtain ⟨hl, _, he⟩ := loss_bounds (sq_nonneg s) (by nlinarith [sq_nonneg r] : s^2 ≤ 1)
  have hf : 0 < f := (pow_pos hs 2).trans_le hl
  have hEq : f ^ 2 = s ^ 2 * f + (r*s) ^ 2 := by
    change f ^ 2 = s ^ 2 * (f + 1 - s ^ 2) at he
    linear_combination he - s ^ 2 * h
  let d := Real.sqrt ((r*s)^2 + f^2)
  have hd : 0 < d := by unfold d; positivity
  have hd2 : d ^ 2 = (r*s)^2 + f^2 := Real.sq_sqrt (by positivity)
  refine ⟨r*s/d, f/d, by positivity, by positivity, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hd2, div_self (by positivity)]
  · change _ = _ + f
    field_simp
    rw [hd2]
    linear_combination -f * hEq

private lemma dimension_bound {p ε : ℝ} (hp : 0 < p) (h1 : p < 1)
    (hε : 0 ≤ ε) (hlt : ε < loss p) (hD : 0 < (D : ℝ)) (m : ℕ)
    (h : loss p ≤ ε + p * (m / (D : ℝ)) + Real.sqrt (p*(1-p)) * Real.sqrt (m/(D : ℝ))) :
    (D : ℝ) * ((loss p - ε) / (p + Real.sqrt (p * (1 - p)))) ^ 2 ≤ m := by
  let c := Real.sqrt (p*(1-p))
  let t := Real.sqrt (m/(D : ℝ))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = m/(D : ℝ) := Real.sq_sqrt (by positivity)
  have hb : (loss p - ε)/(p+c) ≤ t := by
    apply (div_le_iff₀ (by positivity : 0 < p+c)).mpr
    rcases le_total t 1 with hle | hge
    · change loss p ≤ ε + p * (m / (D : ℝ)) + c * t at h
      rw [← ht2] at h
      nlinarith [mul_le_mul_of_nonneg_left (show t ^ 2 ≤ t by nlinarith) hp.le]
    · have h2 : c^2 = p*(1-p) := Real.sq_sqrt (by nlinarith)
      have hs : Real.sqrt (4*p-3*p^2) ≤ p + 2*c := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith [mul_nonneg hp.le hc]⟩
      unfold loss
      nlinarith [mul_le_mul_of_nonneg_right hge (show 0 ≤ p + c by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hb 2) hD.le).trans ?_
  rw [ht2, mul_div_cancel₀ _ hD.ne']

private lemma recover_bound [FiniteDimensional ℂ H] (v : Fin D → H) (hv : Orthonormal ℂ v)
    (u : H) (hu : ‖u‖ = 1) (K : ι → H →ₗ[ℂ] H) (hK : Register K m)
    {r y a b : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, ‖⟪flagged u v a b, act (K i) (flagged u v r y)⟫_ℂ‖ ^ 2 ≤
      (a*r + b*y * Real.sqrt (m*D : ℝ)) ^ 2 := by
  simp only [flagged_overlap]
  apply two_norm_sum _ _ (by positivity) (by positivity)
  · have h : ∑ i, ‖⟪u, K i u⟫_ℂ‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ i, ‖K i u‖ ^ 2 := by
          refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa only [hu, one_mul] using norm_inner_le_norm (𝕜 := ℂ) u (K i u)
        _ = _ := by rw [hK.1, hu]
    simpa only [mul_one] using scaled_sum (a := a*r) _ h
  · apply scaled_sum
    rw [Real.sq_sqrt (by positivity)]
    exact register_overlap v hv K hK

theorem flagged_test [FiniteDimensional ℂ H]
    (A : H →ₗ[ℂ] H) (u : H) (v : Fin D → H) (K : ι → H →ₗ[ℂ] H)
    (E ε p : ℝ) (hu : ‖u‖ = 1) (hAu : A u = 0) (hv : Orthonormal ℂ v)
    (hD : 0 < D) (hp : 0 < p) (hp1 : p < 1)
    (hE : p * (∑ j, expect A (v j)) ≤ D * E) (hK : Register K m)
    (hAcc : Accurate A K E ε) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a^2+b^2=1) :
    (a*Real.sqrt (1-p)+b*Real.sqrt p)^2 ≤
      ε + (a*Real.sqrt (1-p)+b*Real.sqrt p*Real.sqrt (m/(D : ℝ)))^2 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let d := Real.sqrt D
  let r := Real.sqrt (1-p)
  let s := Real.sqrt p
  have hd0 : 0 < d := Real.sqrt_pos.mpr hd
  have hd2 : d^2 = D := Real.sq_sqrt hd.le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hr2 : r^2 = 1-p := Real.sq_sqrt (by linarith)
  have hs2 : s^2 = p := Real.sq_sqrt hp.le
  let ψ := flagged u v r (s/d)
  let w := flagged u v a (b/d)
  have hψ : ‖ψ‖ ^ 2 = 1 := by
    unfold ψ
    rw [flagged_norm u v hu hv, div_pow, hd2, mul_div_cancel₀ _ hd.ne']
    linarith
  have hw : ‖w‖ ^ 2 = 1 := by
    unfold w
    rw [flagged_norm u v hu hv, div_pow, hd2, mul_div_cancel₀ _ hd.ne', hab]
  have henergy : meanEnergy A ψ ≤ E := by
    unfold ψ
    rw [flagged_energy A u v hAu, div_pow, hd2, hs2, div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).mpr (by rwa [mul_comm E])
  have ht := (abs_le.mp (hAcc _ ψ hψ henergy _ (pure_effect w hw))).2
  simp only [pure_test] at ht
  have hid : ⟪w,ψ⟫_ℂ = ((a*r+b*s : ℝ) : ℂ) := by
    have hh := flagged_overlap u v r (s/d) a (b/d) LinearMap.id
    have he (x : H) (h : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h]; simp
    simp only [LinearMap.id_apply, he u hu, fun j => he (v j) (hv.1 j), mul_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    change ⟪w,ψ⟫_ℂ = _ at hh
    rw [hh]
    have hbr : b/d * (s/d) * D = b*s := by rw [div_mul_div_comm, ← sq, hd2, div_mul_cancel₀ _ hd.ne']
    rw [Complex.ofReal_add, ← hbr, Complex.ofReal_mul (b/d * (s/d)), Complex.ofReal_natCast]
  rw [hid, Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht
  let t := Real.sqrt (m/(D : ℝ))
  have hrec := recover_bound v hv u hu K hK hr (div_nonneg hs.le hd0.le) ha (div_nonneg hb hd0.le)
  have hscale : b/d * (s/d) * Real.sqrt (m*D : ℝ) = b*s*t := by
    rw [div_mul_div_comm, ← sq, hd2, div_mul_eq_mul_div, mul_div_assoc]
    have he : Real.sqrt (m*D : ℝ) / D = t := by
      unfold t
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      change _ * d / D = _ / d
      rw [← hd2, sq, ← div_div_eq_mul_div, mul_div_cancel_right₀ _ hd0.ne']
    rw [he]
  rw [hscale] at hrec
  change (a*r+b*s)^2 ≤ ε + (a*r+b*s*t)^2
  change _ - (∑ i, ‖⟪flagged u v a (b/d), act (K i) (flagged u v r (s/d))⟫_ℂ‖ ^ 2) ≤ ε at ht
  linarith

theorem finite_register_lower : RegisterLower := by
  intro H _ _ _ ι _ m D A u v K E ε p hu hAu hv _ hD hp hp1 hε hlt hE hK hAcc
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let r := Real.sqrt (1-p)
  let s := Real.sqrt p
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hr2 : r^2 = 1-p := Real.sq_sqrt (by linarith)
  have hs2 : s^2 = p := Real.sq_sqrt hp.le
  obtain ⟨a,b,ha,hb,hab,heig⟩ := optimum_test hr hs (by linarith)
  rw [hs2] at heig
  let t := Real.sqrt (m/(D : ℝ))
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = m/(D : ℝ) := Real.sq_sqrt (by positivity)
  have hsum := flagged_test A u v K E ε p hu hAu hv hD hp hp1 hE hK hAcc a b ha hb hab
  change (a*r+b*s)^2 ≤ ε + (a*r+b*s*t)^2 at hsum
  rw [heig] at hsum
  have hx : Real.sqrt (p*(1-p)) = r*s := by
    rw [Real.sqrt_mul hp.le, mul_comm]
  apply dimension_bound hp hp1 hε hlt hd m
  rw [hx, ← ht2, Real.sqrt_sq ht0]
  have hcross := mul_le_mul_of_nonneg_right (show 2*a*b ≤ 1 by nlinarith [sq_nonneg (a-b)])
    (show 0 ≤ r*s*t by positivity)
  have hdiag := mul_le_mul_of_nonneg_right (show b^2 ≤ 1 by nlinarith [sq_nonneg a])
    (show 0 ≤ s^2*t^2 by positivity)
  rw [← hs2]
  rw [← hs2] at hsum
  linarith

end Digitization.Capacity
