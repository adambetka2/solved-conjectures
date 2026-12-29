module

public import Fusion.Transport.RoughStream
public import Fusion.Transport.MarkDrift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ : ℝ} {d : Flight.DriveRange} {v : Flow S}

open Gate

def tailMark (l t : ℝ) := step ((l^2-t)/(l^2/2))

def tailSpeed (l : ℝ) := |(-1:ℝ)/(l^2/2)|

theorem tail_smooth (l : ℝ) : ContDiff ℝ 2 (tailMark l) :=
  step_smooth.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem tail_rates (l t : ℝ) :
    |deriv (tailMark l) t| ≤ 2*tailSpeed l ∧
    |deriv (deriv (tailMark l)) t| ≤ 15*tailSpeed l^2 := by
  let f (z : ℝ) := (l^2-z)/(l^2/2)
  have hd (z : ℝ) : HasDerivAt f ((-1:ℝ)/(l^2/2)) z :=
    ((hasDerivAt_id' z).const_sub _).div_const _
  have hh := composition_rates step_smooth (d := fun _ => (-1:ℝ)/(l^2/2)) hd
    (hasDerivAt_const t _)
  change |deriv (fun z => step (f z)) t| ≤ _ ∧ |deriv (deriv (fun z => step (f z))) t| ≤ _
  rw [hh.1,hh.2,mul_zero,add_zero,abs_mul,abs_mul,abs_pow]
  exact ⟨mul_le_mul_of_nonneg_right (step_rates _).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_right (step_rates _).2 (sq_nonneg _)⟩

def tailCost (B : FlightBox) : ℝ :=
  B.K^2*(4*(2*tailSpeed B.l)+2*(B.R^2+B.Q^2)*(15*tailSpeed B.l^2))+
    2*(B.R^2+B.Q^2)*(B.Ω+1)*(2*tailSpeed B.l)

theorem tail_cost_nonneg (B : FlightBox) : 0 ≤ tailCost B := by
  have := B.drive
  unfold tailCost tailSpeed
  positivity

theorem tail_error {A s m u h j d₁ d₂ ζ : ℝ} (ha : A ≤ B.K^2) (ha' : 0 ≤ A)
    (hs : 0 ≤ s) (hm : |m| ≤ s) (hu : |u| ≤ 2*(B.R^2+B.Q^2)) (hh : |h| ≤ 4*s)
    (hj : |j| ≤ (B.Ω+ζ)*s) (hz : 0 ≤ ζ) (h₁ : |d₁| ≤ 2*tailSpeed B.l)
    (h₂ : |d₂| ≤ 15*tailSpeed B.l^2) :
    A*(h*d₁+m*u*d₂)+u*j*d₁ ≤ tailCost B*(1+ζ)*s := by
  have ht := B.drive
  have hd : 0 ≤ tailSpeed B.l := abs_nonneg _
  have ho : B.Ω+ζ ≤ (B.Ω+1)*(1+ζ) := by linarith only [mul_nonneg ht hz]
  have h₃ := mul_le_mul ha (add_le_add (mul_le_mul hh h₁ (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul hm hu (abs_nonneg _) hs) h₂ (abs_nonneg _) (by positivity)))
    (by positivity) (sq_nonneg _)
  have h₄ := mul_le_mul (mul_le_mul hu (hj.trans (mul_le_mul_of_nonneg_right ho hs))
    (abs_nonneg _) (by positivity)) h₁ (abs_nonneg _) (by positivity)
  have h₅ : A*(h*d₁+m*u*d₂) ≤ A*(|h| *|d₁|+|m| *|u| *|d₂|) := by
    simp only [← abs_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) (le_abs_self _)) ha'
  simp only [← abs_mul] at h₄
  refine (add_le_add (h₅.trans h₃) ((le_abs_self _).trans h₄)).trans ?_
  · unfold tailCost
    have := mul_nonneg (show 0 ≤ B.K^2*(4*(2*tailSpeed B.l)+2*(B.R^2+B.Q^2)*
      (15*tailSpeed B.l^2)) by positivity) (mul_nonneg hz hs)
    linarith only [this]

end Wave

end Fusion.Transport
