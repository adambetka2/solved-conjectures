module

public import WeakMitter.PeakEquation

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set

variable {A : Phase n}

theorem symbol_bound (ha : Regular A) {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x p : Point n, lengthSq x ≤ K → lengthSq p ≤ 1 → |A x p| ≤ B := by
  let T := {u : Point n × Point n | lengthSq u.1 + lengthSq u.2 ≤ K + 1}
  have hc : IsCompact T := compact_phase (isClosed_le
    ((sq_smooth.continuous.comp continuous_fst).add (sq_smooth.continuous.comp continuous_snd))
    continuous_const) (K + 1) fun _ h => h
  have hn : (0, 0) ∈ T := by
    change lengthSq (0 : Point n) + lengthSq (0 : Point n) ≤ K + 1
    simp [lengthSq]
    linarith
  obtain ⟨u, _, hu⟩ := hc.exists_isMaxOn ⟨_, hn⟩ ha.cont.abs.continuousOn
  refine ⟨|A u.1 u.2|, abs_nonneg _, ?_⟩
  intro x p hx hp
  exact hu (show (x,p) ∈ T from add_le_add hx hp)

namespace Window

variable (W : Window n) {x p : Point n} {B R : ℝ}

theorem center_bound (ha : FiberLinear A) (hi : W.Interior x)
    (hB : 0 ≤ B) (hb : ∀ y q, lengthSq y ≤ W.K → lengthSq q ≤ 1 → |A y q| ≤ B)
    (hr : 0 < R) (hl : W.l = 1 / R^2) :
    |A (part W.s x) (part W.sᶜ x)| * W.Y x * (W.Z x)^3 ≤ R * B * W.K := by
  have h₀ : W.l * blockSq W.sᶜ x < 1 := sub_pos.mp hi.2
  have h₁ : lengthSq (R⁻¹ • part W.sᶜ x) ≤ 1 := by
    rw [lengthSq_smul, inv_pow, ← one_div, ← hl]
    exact h₀.le
  have h₂ : lengthSq (part W.s x) ≤ W.K := (sub_pos.mp hi.1).le
  have H := hb _ _ h₂ h₁
  rw [ha.homogeneous, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr] at H
  have hy : W.Y x ≤ W.K := sub_le_self _ (block_nonneg _ _)
  have hz : W.Z x ≤ 1 := sub_le_self _ (mul_nonneg W.pos.le (block_nonneg _ _))
  have hz' := pow_le_one₀ hi.2.le hz (n := 3)
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hi.1.le) hz').trans
    (mul_le_mul H hy hi.1.le (mul_nonneg hr.le hB))

theorem peak_upper (ha : FiberLinear A) (hs : shear W.s A = 0)
    (hg : poisson (transport W.sᶜ A) A = 0) (hi : W.Interior x) (hu : lengthSq p = 1)
    (hp : 0 < W.mass A x p)
    (hm : ∀ y q, W.Interior y → lengthSq q = 1 → W.mass A y q ≤ W.mass A x p)
    (hB : 0 ≤ B) (hb : ∀ y q, lengthSq y ≤ W.K → lengthSq q ≤ 1 → |A y q| ≤ B)
    (hr : 0 < R) (hl : W.l = 1 / R^2) :
    W.mass A x p * R ≤ 32 * B * W.K := by
  let M := W.mass A x p
  let a := W.l * blockSq W.sᶜ x
  have h₁ := W.peak_eq ha hs hg hi hu hp hm
  have h₂ := W.along_ray ha hg hi hp hm
  have h₃ := W.center_bound ha hi hB hb hr hl
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_sub_abs_le_abs_sub (A x (part W.sᶜ x)) (A (part W.s x) (part W.sᶜ x))) hi.1.le)
    (pow_nonneg hi.2.le 3)
  have H : M ≤ 4 * W.l * (R * B * W.K + M * blockSq W.sᶜ x * rayFactor a) := by
    unfold M a
    refine le_trans h₁.le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) W.pos.le))
    linarith
  have h₅ := mul_le_mul_of_nonneg_left (rayFactor_bound (show a ≤ 1 from
    (sub_pos.mp hi.2).le)) hp.le
  have h₆ : M ≤ 32 * W.l * R * B * W.K := by
    change M * (4 * a * rayFactor a) ≤ M * (7 / 8) at h₅
    have H' : M ≤ 4 * W.l * R * B * W.K + M * (4 * a * rayFactor a) := by
      convert H using 1
      unfold a
      ring
    linarith
  change M * R ≤ _
  rw [hl] at h₆
  refine (mul_le_mul_of_nonneg_right h₆ hr.le).trans (le_of_eq ?_)
  field_simp

end Window

theorem transverse_rigidity (s : Block n) (ha : FiberLinear A) (hs : shear s A = 0)
    (hg : poisson (transport sᶜ A) A = 0) : transport sᶜ A = 0 := by
  by_contra hn
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hx
  change transport sᶜ A x q ≠ 0 at hq
  have hq' : q ≠ 0 := by
    intro h
    simp [h, transport] at hq
  obtain ⟨t, p, _, hu, rfl⟩ := normalization hq'
  rw [ha.transport_smul] at hq
  have hp := right_ne_zero_of_mul hq
  let K := blockSq s x + 1
  have hk : 0 < K := add_pos_of_nonneg_of_pos (block_nonneg _ _) zero_lt_one
  obtain ⟨B, hB, hb⟩ := symbol_bound ha.regular hk.le
  let d := |transport sᶜ A x p|
  have hd : 0 < d := abs_pos.mpr hp
  obtain ⟨R, hr, hz, hm⟩ : ∃ R : ℝ, 0 < R ∧ 2 * blockSq sᶜ x < R^2 ∧
      512 * B * K < d * R := by
    let R := 1 + 2 * blockSq sᶜ x + 512 * B * K / d
    have h₀ := block_nonneg sᶜ x
    have h₁ : 0 ≤ 512 * B * K / d := by positivity
    have h₂ : 512 * B * K / d < R := by unfold R; linarith
    have h₃ : 1 + 2 * blockSq sᶜ x ≤ R := le_add_of_nonneg_right h₁
    exact ⟨R, by linarith, by nlinarith, by rw [mul_comm d]; exact (div_lt_iff₀ hd).mp h₂⟩
  let W : Window n := ⟨s, K, 1 / R^2, by positivity⟩
  have hy : W.Y x = 1 := by change blockSq s x + 1 - blockSq s x = 1; ring
  have hz' : 1 / 2 ≤ W.Z x := by
    change 1 / 2 ≤ 1 - 1 / R^2 * blockSq sᶜ x
    field_simp
    linarith
  have hi : W.Interior x := ⟨by rw [hy]; norm_num, by linarith⟩
  obtain ⟨y, v, hi', hu', hpos, hle, hpeak⟩ := W.exists_peak ha hi hu hp
  have hupper := W.peak_upper ha hs hg hi' hu' hpos hpeak hB hb hr rfl
  have hlower : d * (1 / 2)^4 ≤ W.mass A x p := by
    unfold Window.mass
    rw [hy, mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz' _) hd.le
  linarith [mul_le_mul_of_nonneg_right (hlower.trans hle) hr.le]

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem preserved (hS : S.finite) (T : R.Splitting) : R.Preserved T := by
  intro P hp
  have h := hp.2
  have hC := T.order_C
  have h₁ : S.degree ⁅T.C, P⁆ ≤ 2 := S.degree_bracket hC h
  have h₂ : S.sym 2 ⁅T.C, P⁆ = transport sᶜ (S.sym 1 P) := by
    have h' := S.sym_bracket hC h (by decide)
    rw [T.sym_C, poisson_kinetic] at h'
    exact h'
  have h₃ : shear s (S.sym 1 P) = 0 := by
    have h' := S.sym_bracket R.order_e h (by decide)
    rw [R.sym_e, hp.1.1, map_zero, poisson_potential, eq_neg_iff_add_eq_zero, zero_add] at h'
    exact h'
  have h₄ : Highest R.H R.e 2 ⁅⁅T.C, P⁆, P⁆ := by
    have hb := (T.hC.bracket hp.1).bracket hp.1
    rw [show (0 : ℝ) + 1 + 1 = 2 by norm_num] at hb
    exact hb
  have h₅ := S.sym_zero ((R.highest_two hS h₄).trans_lt (by decide : 0 < 2))
  have h₆ : S.sym 2 ⁅⁅T.C, P⁆, P⁆ = poisson (S.sym 2 ⁅T.C, P⁆) (S.sym 1 P) :=
    S.sym_bracket h₁ h (by decide)
  rw [h₂, h₅] at h₆
  apply S.degree_drop h₁
  rw [h₂]
  exact transverse_rigidity s (S.first_symbol P) h₃ h₆.symm

end Dilation

end WeakMitter
