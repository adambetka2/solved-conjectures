module

public import CoverEntropy.BaseHeat

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff Real

theorem surprisal_bound {V : Type} [Fintype V] [Nonempty V] {p : V → ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {B : ℝ} (hb : 0 ≤ B) (hd : kl p (fun _ => 1 / (Fintype.card V : ℝ)) ≤ B) :
    ∑ i, p i * |-Real.log (p i) - ent p| ≤ 2 * B + 2 := by
  let N := (Fintype.card V : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have he : log N - ent p ≤ B := (kl_uniform_eq hp hs).symm.trans_le hd
  have hh (i : V) : p i * |-Real.log (p i) - ent p| ≤
      p i * log (p i) + p i * ent p + 2 * (p i * B + 1 / N) := by
    have hpi := hp i
    have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn (hp i)))
    rw [log_inv,log_mul hn.ne' (hp i).ne'] at hu
    have hv := mul_le_mul_of_nonneg_left hu (hp i).le
    rw [mul_sub,show p i * (N * p i)⁻¹ = 1/N by field_simp, mul_one] at hv
    rw [← abs_of_pos (hp i),← abs_mul,abs_of_pos (hp i)]
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg (hp i).le hb, one_div_pos.mpr hn]
    · linarith [mul_le_mul_of_nonneg_left he (hp i).le, hp i]
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
    ← sum_mul, ← sum_mul, sum_const, card_univ,nsmul_eq_mul,hs,one_mul,one_mul] at h
  have hN : (Fintype.card V : ℝ) * (1/N) = 1 := mul_one_div_cancel hn.ne'
  rw [hN] at h
  unfold ent at h ⊢
  linarith

theorem worst_start : WorstStartBound := by
  intro d hd G t s γ ε δ ht hs _ hε hε1 hδ hgap hbase B x
  have : Nonempty (Fin G.up.size) := ⟨x⟩
  let K := G.up.kernel
  let p := K.heatKernel t x
  let u := fun _ : Fin G.up.size => 1 / (G.up.size : ℝ)
  have hp : ∀ i, 0 < p i := G.up.heat_pos hd ht x
  have hp1 : ∑ i, p i = 1 := K.heatKernel_row_sum t x
  have hD : kl p u ≤ B := G.uniform_deficit hd ht hbase x
  have hb : 0 ≤ B := by
    have hL : 0 ≤ Real.log G.up.size := Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ G.up.size from Nat.succ_le_of_lt (Nat.zero_lt_of_lt x.isLt)))
    have hh : 0 ≤ deficit G.proj (K.heatKernel t) :=
      div_nonneg (sum_nonneg (fun z _ => kl_nonneg _ (K.heatKernel_nonneg ht.le z))) (by positivity)
    exact add_nonneg (add_nonneg hh zero_le_one) (mul_nonneg (by positivity) hL)
  have hW := surprisal_bound hp hp1 hb (by rw [Fintype.card_fin]; exact hD)
  have hw := (l1_surprisal_to_tv_window K hgap hp hp1 hε hε1).2 s hs
  have he : K.applySemi s p = K.heatKernel (t+s) x := by
    funext y
    rw [K.heatKernel_add,Matrix.mul_apply]
    change ∑ z, K.heatKernel s y z * K.heatKernel t x z = _
    exact sum_congr rfl fun z _ => by rw [K.heatKernel_symm_apply s y z, mul_comm]
  rw [he,Fintype.card_fin] at hw
  refine hw.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  exact div_le_div_of_nonneg_right (add_le_add hD (div_le_div_of_nonneg_right hW hε.le))
    (by norm_num)

end CoverEntropy
end
