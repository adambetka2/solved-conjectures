module

public import Fusion.Transport.CollectorBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Filter Topology

variable {S : Cell} {F : Flux S} {K : Coefficients S} {θ ρ D : ℝ}

def allowance (R Q D x v : ℝ) : ℝ :=
  (secondRatio D + 2016) * (D^2 * (R^2+Q^2+2*(R+Q)*(R*Q*v)) / 4) * x^2 +
    (firstRatio D + 32) * (R+Q) * v

theorem Flux.cost_bound (F : Flux S) (K : Coefficients S)
    (hθ : 0 ≤ θ) (hd : S.factor θ ≤ D) (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) :
    F.cost θ K.V ρ ≤ allowance S.R S.Q D (S.a/ρ) (K.V * load F.heat / ρ) := by
  have hp := S.span
  have hq := S.depth
  have hj := K.speed
  have ht := load_nonneg F.heat
  have h₀ := zero_lt_one.trans_le (S.factor_one hθ)
  have h₁ := h₀.trans_le hd
  have he : K.V * load F.heat ≤ S.R*S.Q*(K.V * load F.heat / ρ) := by
    rw [← mul_div_assoc, le_div_iff₀ hρ]
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hj ht)]
  have hs : F.radial θ K.V ≤ D^2 * (S.R^2+S.Q^2+2*(S.R+S.Q)*
      (S.R*S.Q*(K.V*load F.heat / ρ)))/4 := by
    unfold radial Cell.diameterSq
    rw [mul_assoc (2 * (S.R+S.Q)) K.V]
    gcongr
  have hr' : 0 ≤ F.radial θ K.V := by unfold radial Cell.diameterSq; positivity
  unfold cost allowance secondRatio secondWeight firstRatio firstWeight
  rw [mul_assoc _ K.V (load F.heat), mul_div_assoc]
  gcongr

theorem allowance_limit {R Q D : ℝ} {a b : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun i => allowance R Q D (a i) (b i)) atTop (𝓝 0) := by
  have hc : Continuous (fun z : ℝ × ℝ => allowance R Q D z.1 z.2) := by
    unfold allowance
    fun_prop
  have he := (hc.tendsto (0,0)).comp (ha.prodMk_nhds hb)
  simpa only [Function.comp_def, allowance, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using he

theorem singular_limit : SingularityTarget := by
  intro S K F θ ρ R Q D h ha hv hm σ hb
  have he := hm.add (allowance_limit (R := R) (Q := Q) (D := D) ha hv)
  rw [add_zero] at he
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ he
  intro i
  obtain ⟨hr,hq,hd,hθ,hk,hs,hρ,hu⟩ := h i
  rw [← hr, ← hq] at hu
  have hc := (F i).cost_bound (K i) hθ hd hρ hu
  rw [← hr,← hq]
  exact (Flux.collector_estimate hθ hk hs hρ hu hb).trans (add_le_add_right hc _)

end Fusion.Transport
