module

public import Fusion.Transport.AngularDifference
public import Fusion.Transport.DispersionBound

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

open Dispersion

variable {ω₁ ω₂ : ℝ}

theorem negative_wave (F : Flux S) (p t : ℝ) : F.wave (-p) t = -F.wave p t := by
  have he : carried (fun x => sin (-p*(x-t))) = (-1:ℝ) • carried (fun x => sin (p*(x-t))) := by
    funext z
    simp [carried]
  rw [Flux.wave,he,F.output_scale,neg_one_mul]
  rfl

theorem absolute_wave (F G : Flux S) (p t : ℝ) :
    |F.wave p t-G.wave p t| = |F.wave |p| t-G.wave |p| t| := by
  rcases le_total 0 p with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,negative_wave,negative_wave,neg_sub_neg,abs_sub_comm]

theorem zero_wave (F : Flux S) (t : ℝ) : F.wave 0 t = 0 := by
  have h := negative_wave F 0 t
  rw [neg_zero] at h
  linarith

theorem contrast_nonnegative (hβ : 0 < β) (p ω₁ ω₂ : ℝ) : 0 ≤ contrast β p ω₁ ω₂ := by
  unfold contrast
  positivity

theorem ProfileRate.abs (h : ProfileRate S k s₀ p D) : ProfileRate S k s₀ |p| D := by
  simpa only [ProfileRate,fold,straight,abs_abs] using h

def Residual (B : FlightBox) (M A : ℝ) :=
  ∀ (S : Cell) (F : Flux S) (k θ e β ω p t : ℝ), B.contains S k θ →
    F.turns k θ e β ω B.Ω → 1 ≤ β → S.a^2*p^2 ≤ M*β → (p*ω)^2 ≤ M*β^3 →
    β*|F.wave p t-prediction S k θ e β ω p t| ≤ A

variable {β₀ : ℝ}

theorem Engine.signal (a : Engine B e M m₀ s₀ C β₀) (h : Tuned B M F k θ e β ω₁ p)
    (j : Tuned B M G k θ e β ω₂ p) (hm : m₀ ≤ S.m) (hs : S.m ≤ 1) (hw : 0 < S.w)
    (hu : β₀ ≤ β) (hp : 0 < p) (hd : ProfileRate S k s₀ p D)
    (ha : Residual B M A) (hA : 0 < A) (ht : (p*ω₁)^2 ≤ M*β^3) (ht' : (p*ω₂)^2 ≤ M*β^3)
    (t : ℝ) :
    |F.wave p t-G.wave p t| ≤ (2*A+differenceCost B m₀ s₀ C)*(1/β+contrast β p ω₁ ω₂*D) := by
  have hc := a.contrast_bound h j hm hs hw hu hp hd t
  have hi := ha S F k θ e β ω₁ p t h.box h.field h.freq.fast h.freq.width ht
  have hj := ha S G k θ e β ω₂ p t j.box j.field j.freq.fast j.freq.width ht'
  have hβ := h.beta
  rw [mul_comm,← le_div_iff₀ hβ] at hi hj
  refine (abs_sub_le _ (prediction S k θ e β ω₁ p t) _).trans
    ((add_le_add hi ((abs_sub_le _ (prediction S k θ e β ω₂ p t) _).trans
      (add_le_add hc ((abs_sub_comm ..).trans_le hj)))).trans ?_)
  have hg := div_pos a.cost_pos hβ
  have h₀ := mul_nonneg (mul_nonneg hA.le (contrast_nonnegative hβ p ω₁ ω₂)) hd.positive.le
  simp only [div_eq_mul_inv] at hg ⊢
  linarith only [h₀,hg]

end Angular

end Fusion.Transport
