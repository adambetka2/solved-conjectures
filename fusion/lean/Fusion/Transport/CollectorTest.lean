module

public import Fusion.Transport.BranchGates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest LabelTest

variable {S : Cell} {F : Flux S} {K : Coefficients S} {ρ θ x y σ : ℝ}

def carriedShare (S : Cell) (θ ρ σ : ℝ) : Test :=
  carried (weight S θ ρ) (select S ρ σ) (base S θ ρ) +
  carried (weight S θ ρ) (quadratic S ρ σ) (bend S θ)

def generate (K : Coefficients S) (θ ρ σ : ℝ) : Rect S → ℝ :=
  let w := weight S θ ρ
  mix K w (deriv w) (deriv (deriv w)) (select S ρ σ) (base S θ ρ) +
  mix K w (deriv w) (deriv (deriv w)) (quadratic S ρ σ) (bend S θ)

theorem carried_test (hs : F.steady K) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (σ : ℝ) :
    F.Tests (carriedShare S θ ρ σ) (generate K θ ρ σ) := by
  have hw := weight_smooth S hθ hρ
  exact (weighted_product hs (select_smooth S ρ σ) (base_smooth S θ ρ) hw).add
    (weighted_product hs (quadratic_smooth S ρ σ) (bend_smooth S θ) hw)

theorem active_pair (S : Cell) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (ht : ρ ≤ 4 * |x*y|) :
    ρ ≤ 4 * |x| * S.Q ∧ ρ ≤ 4 * S.R * |y| := by
  rw [abs_mul] at ht
  constructor <;> linarith only [ht, mul_le_mul_of_nonneg_right hx (abs_nonneg y),
    mul_le_mul_of_nonneg_left hy (abs_nonneg x)]

theorem carried_value (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hs : branch σ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    carriedShare S θ ρ σ (x,y) = cutoff (S.R*S.Q) ρ (x*y) * share θ S.R S.Q σ x y := by
  simp only [carriedShare, Pi.add_apply, carried]
  rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with h | h
  · rw [(weight_quiet S θ hρ h).eq_of_nhds, (cutoff_quiet hρ h).eq_of_nhds]
    ring
  obtain ⟨hl,hu,ht,_⟩ := active S hθ hρ (label_span hx hy) h
  obtain ⟨h₁,h₂⟩ := active_pair S hx hy ht
  rw [(select_near S hρ hs h₁).eq_of_nhds, quadratic, (select_near S hρ hs h₁).eq_of_nhds,
    base, (safe_near S hρ h₂).eq_of_nhds]
  unfold share weight crossing bend flag
  by_cases hh : σ = 0 ∨ 0 < σ*x
  · rw [ite_eq_left hh, ite_eq_left ⟨hl,hu,hh⟩]
    ring
  · rw [ite_eq_right hh, ite_eq_right (fun e => hh e.2.2)]
    ring

theorem quiet_generate (K : Coefficients S) (θ σ : ℝ) (hρ : 0 < ρ) (z : Rect S)
    (h : |pinch (S.R*S.Q) (z.1.val*z.2.val)| < ρ/4) : generate K θ ρ σ z = 0 := by
  have he := weight_quiet S θ hρ h
  simp only [generate, mix, Pi.add_apply, he.eq_of_nhds, he.deriv_eq, he.deriv.deriv_eq]
  simp

set_option maxHeartbeats 1000000 in
theorem active_generate (hk : K.guided θ) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hs : branch σ)
    (z : Rect S) (hc : ρ/4 ≤ |pinch (S.R*S.Q) (z.1.val*z.2.val)|) :
    generate K θ ρ σ z = flag σ z.1 * (S.a^2 * lap S θ ρ z.1 z.2 +
      K.driftX z * gradX S θ ρ z.1 z.2 + K.driftY z * gradY S θ ρ z.1 z.2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hp,_,ht,_⟩ := active S hθ hρ (label_span hx hy) hc
  obtain ⟨h₁,h₂⟩ := active_pair S hx hy ht
  have hz := (mul_ne_zero_iff.mp (abs_pos.mp hp)).2
  obtain ⟨hf,hf',hf'',hq,hq',hq''⟩ := select_jet S hρ hs h₁
  obtain ⟨hb,hb',hb''⟩ := base_jet S θ hρ h₂ hz
  have e := parallel_cancel hθ S.depth hz (hk z).1 (hk z).2
  simp only [generate, Pi.add_apply, mix, Coefficients.operate, projected, slopeCost,
    curvature, hf, hf', hf'', hq, hq', hq'', hb, hb', hb'', bend_second, bend_first]
  unfold lap diffusive gradX gradY crossing bend
  unfold bx byField bxx byy bxy at *
  simp only [div_eq_mul_inv] at e ⊢
  linear_combination flag σ z.1 * weight S θ ρ (z.1.val*z.2.val) * e

end Gate

end Fusion.Transport
