module

public import CoverEntropy.MixingTime

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

def baseScale (G : ℕ → Cover d) (s : ℕ → ℝ) : Prop :=
  AtScale (fun n => (G n).base) s ∨
    (s = 0 ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      Tendsto (fun n => (G n).base.kernel.mixingTime ε / Real.log (G n).up.size) atTop (𝓝 0))

def rate (d : ℕ) := Real.log ((d : ℝ) - 1) * speed d

theorem rate_pos (hd : 3 ≤ d) : 0 < rate d := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact mul_pos (Real.log_pos (by linarith)) (div_pos (by linarith) (by linarith))

variable (hd : 3 ≤ d) (G : ℕ → Cover d) (s : ℕ → ℝ)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    (hb : baseScale G s)

include hg in
theorem log_grows : Tendsto (fun n => Real.log (G n).up.size) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)

include hd hg in
theorem location_grows : Tendsto (fun n => location (G n) (s n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (Eventually.of_forall fun n => ?_)
    ((log_grows G hg).atTop_mul_const (inv_pos.mpr (rate_pos hd)))
  rw [← div_eq_mul_inv]
  exact le_max_left _ _

include hd hg hb in
theorem base_late {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z, (G n).base.distance ((1+η) * location (G n) (s n)) z ≤ δ := by
  have h1 : 0 < 1 + η := by linarith
  rcases hb with ⟨hs,h⟩|⟨_,h⟩
  · filter_upwards [hs,(h δ hδ hδ1).eventually_lt_const (show 1 < 1+η by linarith)] with n hn hm
    exact (G n).base.after_mix hd hδ (((div_lt_iff₀ hn).mp hm).trans_le
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h1.le))
  · have hr := rate_pos hd
    filter_upwards [(log_grows G hg).eventually (eventually_gt_atTop 0),
      (h δ hδ hδ1).eventually_lt_const (div_pos h1 hr)] with n hn hm
    apply (G n).base.after_mix hd hδ
    apply ((div_lt_iff₀ hn).mp hm).trans_le
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1.le

private theorem exponent_bound {η γ θ R δ L T B : ℝ}
    (hθ : 0 < θ) (hr : 0 < R)
    (hδ : 0 < δ) (hL : 0 < L) (hl : L / R ≤ T)
    (hsmall : δ ≤ γ * η / (12 * R * (1/2 + 1/θ))) (hb : B ≤ 6 * δ * L) :
    -γ * (η * T) + (B + (2*B + 2)/θ)/2 ≤ -(γ*η/2) * T + 1/θ := by
  have hc : 0 < (1/2 + 1/θ) := by positivity
  have h1 := (le_div_iff₀ (by positivity : 0 < 12*R*(1/2 + 1/θ))).mp hsmall
  have h2 := (div_le_iff₀ hr).mp hl
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 12 * δ * (1/2 + 1/θ) by positivity)
  have h4 := mul_le_mul_of_nonneg_right h1 ((div_pos hL hr).le.trans hl)
  have h5 := mul_le_mul_of_nonneg_right hb hc.le
  rw [show (B + (2*B + 2)/θ)/2 = B*(1/2 + 1/θ) + 1/θ by ring]
  linarith

include hd hg hb in
theorem mixing_upper
    (hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ g : Fin (G n).up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet (G n).up.kernel.P (fun _ => 1) g g)
    (h : Tendsto (fun n => deficit (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n))) /
      Real.log (G n).up.size) atTop (𝓝 0)) {ε α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) :
    ∀ᶠ n in atTop, (G n).up.kernel.mixingTime ε ≤ (1+α) * location (G n) (s n) := by
  obtain ⟨γ,hγ,hgap⟩ := hgap
  let η := α / 2
  let θ := ε / 2
  let T (n) := location (G n) (s n)
  have hη : 0 < η := half_pos hα
  have hθ : 0 < θ := half_pos hε
  have hθ1 : θ < 1 := by unfold θ; linarith
  have hr := rate_pos hd
  let δ := min (1/2) (γ * η / (12 * rate d * (1/2 + 1/θ)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hT : Tendsto T atTop atTop := location_grows hd G s hg
  have hdecay : Tendsto (fun n => Real.exp (-(γ*η/2) * T n + 1/θ)) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg
      (show -(γ*η/2) < 0 by exact neg_lt_zero.mpr (by positivity)))
    simpa only [Real.exp_add,Function.comp_def,zero_mul] using hh.mul_const (Real.exp (1/θ))
  have hrel := entropy_limit hd G s hg h hη
  filter_upwards [hT.eventually (eventually_gt_atTop 0),
    (log_grows G hg).eventually (eventually_gt_atTop (1/δ)),
    hrel.eventually_lt_const hδ,base_late hd G s hg hb hδ hδ1 hη,
    hdecay.eventually_lt_const hε] with n ht hL hD hbase he
  have ht' : 0 < T n := ht
  have hL0 := (one_div_pos.mpr hδ).trans hL
  let t := (1+η) * T n
  let B := deficit (G n).proj ((G n).up.kernel.heatKernel t) + 1 +
    4 * δ * Real.log (G n).up.size
  have hB : B ≤ 6 * δ * Real.log (G n).up.size := by
    have h1 := (div_lt_iff₀ hδ).mp hL
    have h2 := (div_lt_iff₀ hL0).mp hD
    change deficit (G n).proj ((G n).up.kernel.heatKernel t) < δ * Real.log (G n).up.size at h2
    unfold B
    linarith
  have hc := exponent_bound (γ := γ) (η := η) hθ hr hδ hL0
    (show Real.log (G n).up.size / rate d ≤ T n from le_max_left _ _) (min_le_right _ _) hB
  have htime : 0 < t := by unfold t; positivity
  have hdelay : 0 ≤ η * T n := by positivity
  rw [show (1+α) * location (G n) (s n) = t + η * T n by unfold t T η; ring]
  apply (G n).up.mixing_le (add_nonneg htime.le hdelay)
  intro x
  apply (worst_start d hd (G n) t (η*T n) γ θ δ htime hdelay hγ hθ hθ1 hδ.le
    (hgap n) hbase x).trans
  change θ + 1 / 2 * Real.exp (-γ * (η * T n) + (B + (2*B + 2)/θ)/2) ≤ ε
  have hh := (Real.exp_le_exp.mpr hc).trans he.le
  linarith [show θ = ε/2 from rfl]

end CoverEntropy
end
