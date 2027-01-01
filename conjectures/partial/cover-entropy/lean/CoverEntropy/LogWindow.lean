module

public import CoverEntropy.UniformEntropy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem Walk.distance_one (G : Walk d) {t : ℝ} (ht : 0 ≤ t) (x : Fin G.size) :
    G.distance t x ≤ 1 := by
  rw [distance,tvDist_eq_sum_pos_part (G.kernel.heatKernel_row_sum _ _) G.uniform_sum]
  exact (sum_le_sum fun y _ => max_le (sub_le_self _ (by positivity))
    (G.kernel.heatKernel_nonneg ht x y)).trans_eq (G.kernel.heatKernel_row_sum _ _)

theorem log_upper (hd : 3 ≤ d) (G : Cover d) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ g : Fin G.up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet G.up.kernel.P (fun _ => 1) g g)
    (hL : 1 ≤ log G.up.size) :
    G.up.kernel.mixingTime (3/4) ≤ (1+20/γ) * log G.up.size := by
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  let L := log G.up.size
  let s := 20/γ*L
  have hl : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 ≤ s := by unfold s; positivity
  have he : γ*s = 20*L := by unfold s; field_simp
  have hh : deficit G.proj (G.up.kernel.heatKernel 1) ≤ L := by
    apply mean_bound
    intro x
    simpa only [Fintype.card_fin] using relative_bound G.proj
      (G.up.kernel.heatKernel_nonneg zero_le_one x) (G.up.kernel.heatKernel_row_sum 1 x)
  apply le_trans _ (show 1+s ≤ (1+20/γ)*L by rw [add_mul,one_mul]; exact add_le_add_left hL _)
  apply G.up.mixing_le (by positivity)
  intro x
  apply (worst_start d hd G 1 s γ (1/2) 1 zero_lt_one hs hγ (by norm_num) (by norm_num)
    zero_le_one hgap (G.base.distance_one zero_le_one) x).trans
  let B := deficit G.proj (G.up.kernel.heatKernel 1) + 1 + 4 * 1 * L
  have hB : B ≤ 6*L := by unfold B; change 1 ≤ L at hL; linarith
  have hb : -γ*s+(B+(2*B+2)/(1/2))/2 ≤ -1 := by change 1 ≤ L at hL; linarith
  have hx : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  change 1/2 + 1/2 * exp (-γ*s+(B+(2*B+2)/(1/2))/2) ≤ 3/4
  linarith [(Real.exp_le_exp.mpr hb).trans hx]

variable (hd : 3 ≤ d) (G : ℕ → Cover d) (s : ℕ → ℝ)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    (hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ g : Fin (G n).up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet (G n).up.kernel.P (fun _ => 1) g g)

include hd hg hgap in
theorem log_window (h : AtScale (fun n => (G n).up) (fun n => location (G n) (s n))) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, location (G n) (s n) ≤ M * log (G n).up.size := by
  obtain ⟨γ,hγ,hh⟩ := hgap
  refine ⟨2*(1+20/γ),by positivity,?_⟩
  filter_upwards [h.1,(h.2 (3/4) (by norm_num) (by norm_num)).eventually_const_lt
    (show (1:ℝ)/2 < 1 by norm_num),(log_grows G hg).eventually (eventually_ge_atTop 1)]
    with n ht hm hl
  have he := (lt_div_iff₀ ht).mp hm
  linarith [log_upper hd (G n) hγ (hh n) hl]

end CoverEntropy
end
