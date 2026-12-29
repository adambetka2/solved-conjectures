module

public import CoverEntropy.TreeBall

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem exp_decay {T : ℕ → ℝ} (h : Tendsto T atTop atTop) (C : ℝ) {c : ℝ}
    (hc : c < 0) : Tendsto (fun n => C * exp (T n*c)) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_def] using
    (Real.tendsto_exp_atBot.comp (h.atTop_mul_const_of_neg hc)).const_mul C

theorem volume_bound {N v a q : ℝ} (hN : 0 < N) (hq : 1 < q)
    (ht : 0 ≤ v * (a * log N)) :
    d * q ^ ⌈v * (a * log N)⌉₊ / N ≤
      (d : ℝ)*q * exp (log N * (v*(a*log q)-1)) := by
  have hq0 := zero_lt_one.trans hq
  have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ht).le (log_pos hq).le
  rw [← Real.exp_log (pow_pos hq0 ⌈v * (a * log N)⌉₊),Real.log_pow,mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr hh) hN.le) (Nat.cast_nonneg d))
  rw [mul_assoc]
  apply le_of_eq
  congr 1
  rw [show (v * (a * log N) + 1) * log q = log q + (log N * (v * (a * log q)-1) + log N)
      by ring,Real.exp_add,Real.exp_log hq0,Real.exp_add,Real.exp_log hN]
  field_simp

theorem tree_lower (hd : 3 ≤ d) (G : ℕ → Cover d)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    {ε α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n in atTop, (1-α)*(log (G n).up.size / rate d) ≤ (G n).up.kernel.mixingTime ε := by
  let L n := log (G n).up.size
  let a := (1-α)/rate d
  let q := (d : ℝ)-1
  have hr := rate_pos hd
  have hq : 1 < q := by unfold q; linarith [branching hd]
  have ha : 0 < a := div_pos (sub_pos.mpr hα1) hr
  have hu := mul_pos ha (log_pos hq)
  have he : speed d * (a * log q) = 1-α := by
    rw [show speed d * (a * log q) = a * rate d by unfold rate q; ring]
    exact div_mul_cancel₀ _ hr.ne'
  obtain ⟨v,hv,hv'⟩ := exists_between ((lt_div_iff₀ hu).mpr (he.trans_lt (show 1-α < 1 by linarith)))
  have hv0 := (speed_pos hd).trans hv
  obtain ⟨C,c,_,hc,hA⟩ := upper_envelope hd hv
  have hl : Tendsto L atTop atTop := log_grows G hg
  have hh := (exp_decay (hl.const_mul_atTop ha) C hc).add
    (exp_decay hl ((d : ℝ)*q) (sub_neg.mpr ((lt_div_iff₀ hu).mp hv')))
  filter_upwards [hl.eventually (eventually_gt_atTop 0),
    hh.eventually_lt_const (show (0:ℝ)+0 < 1-ε by linarith)] with n hL hsmall
  let t := a * L n
  have ht : 0 < t := mul_pos ha hL
  obtain ⟨A,h1,h2,h3⟩ := hA t
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  change t ≤ _
  by_contra! h
  obtain ⟨x⟩ := (G n).up.connected.nonempty
  have hb := ((G n).up.tree_ball hd ht.le A h1 h2 x).trans ((G n).up.after_mix hd hε h x)
  rw [h3] at hb
  have hp : (0 : ℝ) < (G n).up.size := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hm := volume_bound (d := d) (v := v) (a := a) hp hq (mul_pos hv0 ht).le
  dsimp only [t,L,q] at *
  linarith

end CoverEntropy
end
