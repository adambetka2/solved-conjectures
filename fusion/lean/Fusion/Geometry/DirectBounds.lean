module

public import Fusion.Geometry.ReceiverBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest

namespace Flight

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem DriveRange.valid.cost_pos (hd : d.valid) (c : Cell) (k θ : ℝ) : 0 < d.cost c k θ := by
  have hn := hd.nonneg
  have hr := c.span
  have hq := c.depth
  unfold cost spreadCost
  exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left _ _))
    (by positivity)

theorem drive_error {D O G Δ T Γ h : ℝ} (hd : d.valid) (ho : 0 ≤ O) (ht : 0 ≤ T) (hh : 0 ≤ h)
    (h₁ : |d.β*G-(D-O)| ≤ d.ν*G+Γ*T)
    (h₂ : -(d.ζ*G) ≤ d.e*d.ω*G-Δ)
    (h₃ : d.e*d.ω*G-Δ ≤ d.ζ*G+4*h*T) :
    |d.β*Δ-d.e*d.ω*D| ≤ |d.ω| *(O+d.ν*G+Γ*T)+d.β*(d.ζ*G+4*h*T) := by
  have h₄ : |d.β*G-D| ≤ O+d.ν*G+Γ*T := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₁,ho]
  have h₅ : |d.e*d.ω*G-Δ| ≤ d.ζ*G+4*h*T :=
    abs_le.mpr ⟨le_trans (neg_le_neg (le_add_of_nonneg_right (by positivity))) h₂,h₃⟩
  rw [show d.β*Δ-d.e*d.ω*D = d.e*d.ω*(d.β*G-D)-d.β*(d.e*d.ω*G-Δ) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,hd.1,one_mul,abs_mul,abs_of_nonneg hd.2.1]
  exact add_le_add (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left h₅ hd.2.1)

theorem drive_period {D L O G T Γ g : ℝ} (hd : d.valid) (hc : 0 < Γ) (hg : 0 < g)
    (ho : 0 ≤ O) (hl : O ≤ L) (hp : g*T ≤ G) (ht : G ≤ T)
    (h₁ : |d.β*G-(D-O)| ≤ d.ν*G+Γ*T) (hb : Γ < (d.β-d.ν)*g) :
    (D-L)/(d.β+d.ν+Γ) ≤ T ∧ T ≤ D/((d.β-d.ν)*g-Γ) := by
  have hβ := hd.2.1
  have hν := hd.2.2.1
  have ht' : 0 < d.β-d.ν := pos_of_mul_pos_left (hc.trans hb) hg.le
  rw [div_le_iff₀ (by positivity),le_div_iff₀ (sub_pos.mpr hb)]
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
  exact ⟨by linarith only [hl,h₂,mul_le_mul_of_nonneg_left ht (add_nonneg hβ hν)],
    by linarith only [ho,h₃,mul_le_mul_of_nonneg_left hp ht'.le]⟩

end Flight

open Flight

theorem direct_response : DirectResponseTarget := by
  intro c k θ ha
  refine ⟨receiver_input c k,?_⟩
  intro d hd
  refine ⟨hd.nominal c k θ,?_⟩
  intro v hv
  refine ⟨fun h => moving_exists ha (hv.speed ha hd) h,?_⟩
  intro F hf
  obtain ⟨ho,hl⟩ := receiver_output F d.e
  obtain ⟨hp,ht⟩ := gain_bounds ha F
  have hh := signed_charge ha hd hv hf
  obtain ⟨h₂,h₃⟩ := signed_moment ha hd hv hf
  have hn : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  exact ⟨ho,hl,hp,ht,hh,h₂,h₃,drive_error hd ho hn (by positivity) hh h₂ h₃,
    drive_period hd (hd.cost_pos _ _ _) (Cell.gain_positive ha) ho hl hp ht hh⟩

end Fusion.Geometry
