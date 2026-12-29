module

public import Fusion.Transport.AngularSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Dispersion

namespace Angular

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

variable {ω₁ ω₂ β₀ : ℝ}

theorem Engine.applies (a : Engine B e M m₀ s₀ C β₀)
    (hb : B.contains S k θ) (hm : m₀ ≤ S.m) (hs : S.m ≤ 1) (hw : 0 < S.w)
    (hu : β₀ ≤ β) (hM : 0 ≤ M) (ha : Residual B M A) (hA : 0 < A) (hl : S.a^2*p^2 ≤ M*β)
    (ht : (p*ω₁)^2 ≤ M*β^3) (ht' : (p*ω₂)^2 ≤ M*β^3)
    (hf : F.turns k θ e β ω₁ B.Ω) (hg : G.turns k θ e β ω₂ B.Ω) (hd : ProfileRate S k s₀ p D)
    (t : ℝ) :
    |F.wave p t-G.wave p t| ≤ (2*A+differenceCost B m₀ s₀ C)*(1/β+contrast β p ω₁ ω₂*D) := by
  have hh := a.onset.trans hu
  have hβ := zero_lt_one.trans_le hh
  by_cases hp : p = 0
  · have hi := a.cost_pos
    have hj := hd.positive
    have hk := contrast_nonnegative hβ p ω₁ ω₂
    subst p
    rw [zero_wave,zero_wave,sub_zero,abs_zero]
    positivity
  have hx : S.a^2*|p|^2 ≤ M*β := by rwa [sq_abs]
  have hi : (|p| *ω₁)^2 ≤ M*β^3 := by rwa [mul_pow,sq_abs,← mul_pow]
  have hj : (|p| *ω₂)^2 ≤ M*β^3 := by rwa [mul_pow,sq_abs,← mul_pow]
  have h : Tuned B M F k θ e β ω₁ |p| := ⟨hb,hf,axes_band hb hf hM hh hx hi⟩
  have j : Tuned B M G k θ e β ω₂ |p| := ⟨hb,hg,axes_band hb hg hM hh hx hj⟩
  rw [absolute_wave]
  simpa only [contrast,abs_abs] using a.signal h j hm hs hw hu (abs_pos.mpr hp) hd.abs ha hA hi hj t

end Angular

open Angular

theorem angular_bound : AngularTarget := by
  intro B M m₀ s₀ hM hm hs
  obtain ⟨A,hA,ha⟩ := dispersion_bound B M hM
  obtain ⟨C₁,b₁,h₁⟩ := engine B 1 M hm hs
  obtain ⟨C₂,b₂,h₂⟩ := engine B (-1) M hm hs
  let C := 2*A+max (differenceCost B m₀ s₀ C₁) (differenceCost B m₀ s₀ C₂)
  have hc : 0 < C := add_pos (by positivity) (lt_max_of_lt_left h₁.cost_pos)
  refine ⟨C,max b₁ b₂,hc,le_max_of_le_left h₁.onset,?_⟩
  intro S F G k θ e β ω₁ ω₂ p t hb hl hv hw hu hx hi hj hf hg Y Δ
  have hβ := zero_lt_one.trans_le (h₁.onset.trans ((le_max_left _ _).trans hu))
  have hz : ∀ D, ProfileRate S k s₀ p D → Y ≤ C*(1/β+Δ*D) := by
    intro D hd
    have hj' : 0 ≤ 1/β+Δ*D := add_nonneg (by positivity)
      (mul_nonneg (contrast_nonnegative hβ p ω₁ ω₂) hd.positive.le)
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hf.1 with h|h
    · subst e
      exact (h₁.applies hb hl hv hw ((le_max_left _ _).trans hu) hM ha hA hx hi hj hf hg hd t).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_left _ _) _) hj')
    subst e
    exact (h₂.applies hb hl hv hw ((le_max_right _ _).trans hu) hM ha hA hx hi hj hf hg hd t).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (le_max_right _ _) _) hj')
  exact ⟨hz _ (Or.inl rfl),fun h => hz _ (Or.inr ⟨h,rfl⟩)⟩

end Fusion.Transport
