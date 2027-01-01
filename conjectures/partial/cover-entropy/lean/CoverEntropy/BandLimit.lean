module

public import CoverEntropy.BandTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem band_limit (hd : 3 ≤ d) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop, ∃ A : Envelope d ((1+η)*T n), A.price < δ ∧
      (∀ k, 0 ≤ A.level 0 k) ∧ (∀ k, k < ⌈speed d*T n⌉₊ ∨
        ⌈speed d*T n⌉₊ + ⌈η*T n⌉₊ < k → 1 ≤ A.level 0 k) := by
  let v := (speed d + η)/(1+η)
  have hv : speed d < v := by
    have hh := branching hd
    have h1 : speed d < 1 := (div_lt_iff₀ (by linarith : 0 < (d : ℝ))).mpr (by linarith)
    exact (lt_div_iff₀ (by positivity : 0 < 1+η)).mpr (by nlinarith)
  obtain ⟨C,c,_,hc,h1⟩ := upper_envelope hd hv
  obtain ⟨B,b,_,hb,h2⟩ := lower_envelope hd hη
  have he := (exp_decay (ht.const_mul_atTop (by positivity : 0 < 1+η)) C hc).add
    (exp_decay ht B hb)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    he.eventually_lt_const (show (0:ℝ)+0 < δ by simpa)] with n hn hm
  obtain ⟨A,ha,ha',hp⟩ := h1 ((1+η)*T n)
  obtain ⟨E,he,he',hq⟩ := h2 (T n)
  refine ⟨A.add E,?_,fun k => add_nonneg (ha k) (he k),?_⟩
  · change A.price + E.price < δ
    rw [hp,hq]
    exact hm
  · rintro k (hk|hk)
    · apply (he' k _).trans (le_add_of_nonneg_left (ha k))
      exact (Nat.cast_lt.mpr hk).le.trans (Nat.ceil_lt_add_one
        (mul_pos (speed_pos hd) hn).le).le
    · apply (ha' k _).trans (le_add_of_nonneg_right (he k))
      have hh := (Nat.cast_le (α := ℝ)).mpr hk.le
      rw [Nat.cast_add] at hh
      rw [← mul_assoc,show v*(1+η) = speed d+η from div_mul_cancel₀ _ (by positivity),add_mul]
      exact (add_le_add (Nat.le_ceil _) (Nat.le_ceil _)).trans hh

theorem cost_bound (hd : 3 ≤ d) {η T M L : ℝ} (hη : 0 < η) (ht : 0 < T)
    (hu : T ≤ M*L) :
    cost d ⌈η*T⌉₊ + (↑⌈η*T⌉₊+1 : ℝ) ≤
      log (d : ℝ) + log ((d : ℝ)-1) + 2 + η * (M * (log ((d : ℝ)-1)+1))*L := by
  have hh : 0 < log ((d : ℝ)-1) := log_pos (by linarith [branching hd])
  have he := (Nat.ceil_lt_add_one (mul_pos hη ht).le).le.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hu hη.le) 1)
  unfold cost
  linarith [mul_le_mul_of_nonneg_right he hh.le]

end CoverEntropy
end
