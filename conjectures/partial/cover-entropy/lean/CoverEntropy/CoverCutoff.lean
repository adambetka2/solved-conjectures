module

public import CoverEntropy.Criterion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem AtScale.ratios {G : ℕ → Walk d} {T : ℕ → ℝ} (h : AtScale G T)
    (ε ε' : ℝ) (he : 0 < ε) (he1 : ε < 1) (he' : 0 < ε') (he1' : ε' < 1) :
    Tendsto (fun n => (G n).kernel.mixingTime ε' / (G n).kernel.mixingTime ε)
      atTop (𝓝 1) := by
  have hh := (h.2 ε' he' he1').div (h.2 ε he he1) one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [h.1] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

variable (hd : 3 ≤ d) (G : ℕ → Cover d) (s : ℕ → ℝ)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    (hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ g : Fin (G n).up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet (G n).up.kernel.P (fun _ => 1) g g)

include hd hg hgap in
theorem collision_cutoff (hb : baseScale G s)
    (h : Tendsto (fun n => log (1 + residual (G n).proj
      ((G n).up.endpoint (lengthAt (G n) (s n)))) / log (G n).up.size) atTop (𝓝 0)) :
    AtScale (fun n => (G n).up) (fun n => location (G n) (s n)) := by
  apply cutoff_of_deficit hd G s hg hgap hb
  have hh := h.const_mul 2
  rw [mul_zero] at hh
  have hl := (log_grows G hg).eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hl] with n hn
    exact div_nonneg (div_nonneg (sum_nonneg
      (fun x _ => kl_nonneg _ ((G n).up.endpoint_nonneg hd _ x))) (by positivity)) hn.le
  filter_upwards [hl] with n hn
  have : Nonempty (Fin (G n).up.size) := (G n).up.connected.nonempty
  have hu := collision_bound (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n)))
    ((G n).up.endpoint_nonneg hd _) ((G n).up.endpoint_sum hd _)
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hu hn.le

end CoverEntropy
end
