module

public import CoverEntropy.BandLimit

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

variable (hd : 3 ≤ d) (G : ℕ → Cover d) (s : ℕ → ℝ)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    (hgap : ∃ γ : ℝ, 0 < γ ∧ ∀ n, ∀ g : Fin (G n).up.size → ℝ, ∑ x, g x = 0 →
      γ * ∑ x, g x ^ 2 ≤ dirichlet (G n).up.kernel.P (fun _ => 1) g g)

include hd hg hgap in
theorem deficit_of_cutoff
    (h : AtScale (fun n => (G n).up) (fun n => location (G n) (s n))) :
    Tendsto (fun n => deficit (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n))) /
      Real.log (G n).up.size) atTop (𝓝 0) := by
  let T n := location (G n) (s n)
  let L n := log (G n).up.size
  have ht : Tendsto T atTop atTop := location_grows hd G s hg
  have hl : Tendsto L atTop atTop := log_grows G hg
  obtain ⟨M,hM,hu⟩ := log_window hd G s hg hgap h
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
    exact ha.trans_le (div_nonneg (div_nonneg (sum_nonneg
      (fun x _ => kl_nonneg _ ((G n).up.endpoint_nonneg hd _ x))) (by positivity)) hn.le)
  intro a ha
  let δ := min (1/2) (a/6)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let q := (d : ℝ)-1
  have hq : 0 < log q := log_pos (by unfold q; linarith [branching hd])
  let η := δ / (M*(log q+1))
  have hη : 0 < η := by unfold η; positivity
  have he : η * (M*(log q+1)) = δ := div_mul_cancel₀ _ (by positivity)
  have hm := (h.2 δ hδ hδ1).eventually_lt_const (show 1 < 1+η by linarith)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop ((log d+log q+2)/δ)),hu,hm,band_limit hd hη hδ ht]
    with n hn hL hc hU hmix hband
  obtain ⟨A,hA,h0,h1⟩ := hband
  have htv := (G n).up.after_mix hd hδ ((div_lt_iff₀ hn).mp hmix)
  have hh := (G n).band_transfer hd (show 0 ≤ (1+η)*T n by positivity)
    ⌈speed d*T n⌉₊ ⌈η*T n⌉₊ A h0 h1 htv
  apply (div_lt_iff₀ hL).mpr
  apply hh.trans_lt
  have hb := cost_bound hd hη hn hU
  change _ ≤ log d + log q + 2 + η * (M*(log q+1))*L n at hb
  rw [he] at hb
  have hs : δ ≤ a/6 := min_le_right _ _
  change _ + (2*δ+A.price)*L n < a*L n
  linarith [(div_lt_iff₀ hδ).mp hc,mul_le_mul_of_nonneg_right hs hL.le,
    mul_lt_mul_of_pos_right hA hL,mul_pos hδ hL]

theorem cover_criterion : CoverCriterion := by
  intro d hd G s hg hgap hb
  exact ⟨deficit_of_cutoff hd G s hg hgap,cutoff_of_deficit hd G s hg hgap hb⟩

end CoverEntropy
end
