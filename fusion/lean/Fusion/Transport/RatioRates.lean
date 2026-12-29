module

public import Fusion.Transport.Crossing

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

variable {S : Cell} {ρ θ x y B C L D z w u v : ℝ}

def gradX (S : Cell) (θ ρ x y : ℝ) : ℝ :=
  weight S θ ρ (x*y) * bx θ S.Q x y +
    deriv (weight S θ ρ) (x*y) * y * crossing θ S.Q x y

def gradY (S : Cell) (θ ρ x y : ℝ) : ℝ :=
  weight S θ ρ (x*y) * byField θ S.Q x y +
    deriv (weight S θ ρ) (x*y) * x * crossing θ S.Q x y

def lap (S : Cell) (θ ρ x y : ℝ) : ℝ :=
  weight S θ ρ (x*y) * diffusive θ S.Q x y +
    2 * deriv (weight S θ ρ) (x*y) * (y * bx θ S.Q x y + x * byField θ S.Q x y) +
    deriv (deriv (weight S θ ρ)) (x*y) * (x^2 + y^2) * crossing θ S.Q x y

private theorem gradient_rate (hρ : 0 < ρ) (hd : 0 ≤ D)
    (hw : |w| * L ≤ 1) (hu : ρ * |u| * L ≤ firstWeight D)
    (hb : |B| ≤ L) (hc : ρ * |C| ≤ 8 * D * L * |z|) :
    ρ * |w * C + u * z * B| ≤ firstRatio D * |z| := by
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ.le).trans ?_
  simp only [abs_mul, firstRatio]
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ ρ * |u| * |z| by positivity)
  have hc' := mul_le_mul_of_nonneg_left hc (abs_nonneg w)
  have hw' := mul_le_mul_of_nonneg_right hw (show 0 ≤ D * |z| by positivity)
  have hu' := mul_le_mul_of_nonneg_right hu (abs_nonneg z)
  linarith only [hb',hc',hw',hu']

private theorem lap_rate {T X Y : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ D)
    (hw : |w| * L ≤ 1) (hu : ρ * |u| * L ≤ firstWeight D)
    (hv : ρ^2 * |v| * L ≤ secondWeight D) (hb : |B| ≤ L)
    (hx : ρ * |X| ≤ 8 * D * L * |y|) (hy : ρ * |Y| ≤ 8 * D * L * |x|)
    (ht : ρ^2 * |T| ≤ 32 * D * L * (x^2 + y^2)) :
    ρ^2 * |w*T + 2*u*(y*X + x*Y) + v*(x^2 + y^2)*B| ≤ secondRatio D * (x^2 + y^2) := by
  have he : ρ * |y*X + x*Y| ≤ 8 * D * L * (x^2 + y^2) := by
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hρ.le).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left hx (abs_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
    linarith only [h₁,h₂, congrArg (8 * D * L * ·) (sq_abs x),
      congrArg (8 * D * L * ·) (sq_abs y)]
  have hs : 0 ≤ x^2 + y^2 := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) (sq_nonneg _))
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h₁ := mul_le_mul_of_nonneg_left ht (abs_nonneg w)
  have h₂ := mul_le_mul_of_nonneg_right hw (mul_nonneg hd hs)
  have h₃ := mul_le_mul_of_nonneg_left he (show 0 ≤ ρ * |u| by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg hd hs)
  have h₅ := mul_le_mul_of_nonneg_left hb (show 0 ≤ ρ^2 * |v| * (x^2 + y^2) by positivity)
  have h₆ := mul_le_mul_of_nonneg_right hv hs
  unfold secondRatio
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem ratio_rates (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hρ' : ρ ≤ S.R*S.Q)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (hc : ρ/4 ≤ |pinch (S.R*S.Q) (x*y)|) :
    ρ * |gradX S θ ρ x y| ≤ firstRatio (S.factor θ) * |y| ∧
    ρ * |gradY S θ ρ x y| ≤ firstRatio (S.factor θ) * |x| ∧
    ρ^2 * |lap S θ ρ x y| ≤ secondRatio (S.factor θ) * (x^2 + y^2) := by
  have ht := label_span hx hy
  obtain ⟨hp, _, hq, hr⟩ := active S hθ hρ ht hc
  obtain ⟨hx',hy',ht'⟩ := crossing_rates S hθ hx hy (mul_ne_zero_iff.mp (abs_pos.mp hp)).2
  obtain ⟨hw,hu,hv⟩ := weight_rates S hθ hρ hρ' ht hc
  obtain ⟨hb,hb'⟩ := crossing_range hθ S.span S.depth hx hy hp
  have hB := (abs_of_nonneg hb).le.trans hb'
  have he := stretch_first hp hρ hr hx'
  have hf := stretch_first hp hρ hr hy'
  have hg := stretch_second hp hρ hq hr ht'
  have hd := zero_le_one.trans (S.factor_one hθ)
  exact ⟨gradient_rate hρ hd hw hu hB he, gradient_rate hρ hd hw hu hB hf,
    lap_rate hρ hd hw hu hv hB he hf hg⟩

end Gate

end Fusion.Transport
