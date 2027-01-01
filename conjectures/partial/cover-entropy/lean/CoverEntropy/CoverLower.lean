module

public import CoverEntropy.BaseLower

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
    (hb : baseScale G s)

include hd hg hb in
theorem mixing_lower {ε α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n in atTop, (1-α) * location (G n) (s n) ≤ (G n).up.kernel.mixingTime ε := by
  have ht := tree_lower hd G hg hε hε1 hα hα1
  have h1 := sub_pos.mpr hα1
  rcases hb with ⟨hs,h⟩|⟨hs,_⟩
  · filter_upwards [ht,hs,(h ε hε hε1).eventually_const_lt (show 1-α < 1 by linarith)]
      with n htree hn hbase
    rw [location,mul_max_of_nonneg _ _ h1.le]
    exact max_le htree (((lt_div_iff₀ hn).mp hbase).le.trans ((G n).base_mixing hd hε))
  · filter_upwards [ht,(log_grows G hg).eventually (eventually_gt_atTop 0)] with n htree hn
    rw [location,hs,Pi.zero_apply,← rate,max_eq_left (div_pos hn (rate_pos hd)).le]
    exact htree

include hd hg hb hgap in
theorem cutoff_of_deficit
    (h : Tendsto (fun n => deficit (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n))) /
      Real.log (G n).up.size) atTop (𝓝 0)) :
    AtScale (fun n => (G n).up) (fun n => location (G n) (s n)) := by
  have hp := (location_grows hd G s hg).eventually (eventually_gt_atTop 0)
  refine ⟨hp,fun ε he he1 => tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨α,hα,hα'⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr ha))
    filter_upwards [hp,mixing_lower hd G s hg hb he he1 hα (lt_min_iff.mp hα').1] with n hn hm
    exact (lt_div_iff₀ hn).mpr ((mul_lt_mul_of_pos_right
      (show a < 1-α by linarith [(lt_min_iff.mp hα').2]) hn).trans_le hm)
  · intro a ha
    obtain ⟨α,hα,hα'⟩ := exists_between (sub_pos.mpr ha)
    filter_upwards [hp,mixing_upper hd G s hg hb hgap h he he1 hα] with n hn hm
    exact (div_lt_iff₀ hn).mpr (hm.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn))

end CoverEntropy
end
