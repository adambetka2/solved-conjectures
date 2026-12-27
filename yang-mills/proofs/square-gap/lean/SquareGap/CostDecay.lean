module

public import PlaquetteGap

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSquareBound

section Cells

variable {E C V : Type*} [Fintype E] [DecidableEq E] [Fintype C] [AddCommGroup V] [Module ℝ V] (B : HeatBath E V)

structure Costs (cell : C → Finset E) (cost : C → E → V → ℝ) (κ : ℝ) : Prop where
  once : ∀ e f, e ≠ f → (∃ c, (e ∈ cell c ∧ f ∈ cell c) ∧ ∀ d, e ∈ cell d → f ∈ cell d → d = c) ∨
    ((∀ c, e ∈ cell c → f ∉ cell c) ∧ ∀ x, 0 ≤ B.form (B.rest e x) (B.rest f x))
  size : ∀ c, (cell c).card ≤ 4
  degree : ∀ e, (univ.filter fun c => e ∈ cell c).card ≤ 6
  nonneg : ∀ c e x, 0 ≤ cost c e x
  close : ∀ c x, 0 ≤ ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, B.form (B.rest e x) (B.rest f x) + ∑ e ∈ cell c, cost c e x
  total : ∀ e x, ∑ c ∈ univ.filter (fun c => e ∈ cell c), cost c e x ≤ κ * B.energy e x

variable {B}

omit [Fintype E] in
lemma swap_cells [Fintype E] (cell : C → Finset E) (f : C → E → ℝ) :
    ∑ c, ∑ e ∈ cell c, f c e = ∑ e, ∑ c ∈ univ.filter (fun c => e ∈ cell c), f c e :=
  sum_comm' fun c e => by simp

theorem Costs.weighted {cell : C → Finset E} {cost : C → E → V → ℝ} {κ : ℝ} (h : Costs B cell cost κ) {w : E → ℝ}
    {v : C → ℝ} {s : ℝ} (hs : 0 ≤ s) (hw : ∀ e, 0 ≤ w e) (hv : ∀ c, 0 ≤ v c) (lo : ∀ c, ∀ e ∈ cell c, v c ≤ w e)
    (hi : ∀ c, ∀ e ∈ cell c, w e ≤ (1 + s) * v c) (x : V) :
    (1 - κ - 18 * s) * ∑ e, w e * B.energy e x ≤ ∑ e, w e * B.form (B.rest e x) (B.gen x) := by
  classical
  set a : E → E → ℝ := fun e f => B.form (B.rest e x) (B.rest f x)
  set q : E → ℝ := fun e => B.energy e x
  have hq : ∀ e, 0 ≤ q e := fun e => B.energy_nonneg e x
  have expand : ∑ e, w e * B.form (B.rest e x) (B.gen x) = ∑ e, w e * q e + ∑ e, ∑ f ∈ univ.erase e, w e * a e f := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [HeatBath.gen_apply, map_sum, ← add_sum_erase _ _ (mem_univ e), mul_add, mul_sum]
    rfl
  have cover : ∑ c, ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, w e * a e f ≤ ∑ e, ∑ f ∈ univ.erase e, w e * a e f := by
    rw [swap_cells cell fun c e => ∑ f ∈ (cell c).erase e, w e * a e f]
    refine sum_le_sum fun e _ => ?_
    have e1 : ∑ c ∈ univ.filter (fun c => e ∈ cell c), ∑ f ∈ (cell c).erase e, w e * a e f =
        ∑ f ∈ univ.erase e, ∑ c ∈ univ.filter (fun c => e ∈ cell c ∧ f ∈ cell c), w e * a e f :=
      sum_comm' fun c f => by simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]; tauto
    rw [e1]
    refine sum_le_sum fun f hf => ?_
    rcases h.once e f (ne_of_mem_erase hf).symm with ⟨c, hc, uniq⟩ | ⟨none, pos⟩
    · have : (univ.filter fun c => e ∈ cell c ∧ f ∈ cell c) = {c} := by
        ext d; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hd => uniq d hd.1 hd.2, fun hd => hd ▸ hc⟩
      rw [this, sum_singleton]
    · have : (univ.filter fun c => e ∈ cell c ∧ f ∈ cell c) = ∅ := by
        ext d; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]; exact none d
      rw [this, sum_empty]; exact mul_nonneg (hw e) (pos x)
  have inside : ∀ c, -(∑ e ∈ cell c, w e * cost c e x + 3 * s * ∑ e ∈ cell c, w e * q e) ≤
      ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, w e * a e f := fun c => by
    have split : ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, w e * a e f =
        v c * ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, a e f + ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (w e - v c) * a e f := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun f _ => by ring
    have h1 := mul_le_mul_of_nonneg_left (h.close c x) (hv c)
    have h2 : v c * ∑ e ∈ cell c, cost c e x ≤ ∑ e ∈ cell c, w e * cost c e x := by
      rw [mul_sum]
      exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (lo c e he) (h.nonneg c e x)
    have h3 : v c * ∑ e ∈ cell c, q e ≤ ∑ e ∈ cell c, w e * q e := by
      rw [mul_sum]
      exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (lo c e he) (hq e)
    have h4 : ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (q e + q f) / 2 ≤ 3 * ∑ e ∈ cell c, q e := by
      have sym : ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, q f = ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, q e :=
        sum_comm' fun e f => by simp only [mem_erase, ne_eq]; tauto
      have e1 : ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (q e + q f) / 2 = ∑ e ∈ cell c, ∑ _f ∈ (cell c).erase e, q e := by
        have : ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (q e + q f) / 2 =
            (∑ e ∈ cell c, ∑ _f ∈ (cell c).erase e, q e + ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, q f) / 2 := by
          simp only [← sum_div, sum_add_distrib]
        rw [this, sym]; ring
      rw [e1, mul_sum]
      refine sum_le_sum fun e he => ?_
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem he]
      refine mul_le_mul_of_nonneg_right ?_ (hq e)
      have := h.size c
      exact_mod_cast (by omega : (cell c).card - 1 ≤ 3)
    have h5 : -(s * v c * ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (q e + q f) / 2) ≤
        ∑ e ∈ cell c, ∑ f ∈ (cell c).erase e, (w e - v c) * a e f := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun e he => ?_
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun f _ => ?_
      have d0 : 0 ≤ w e - v c := sub_nonneg.mpr (lo c e he)
      have d1 : w e - v c ≤ s * v c := by linarith [hi c e he]
      have ab : |a e f| ≤ (q e + q f) / 2 := by
        have := B.two_mul_le (B.rest e x) (B.rest f x)
        simp only [a, q, HeatBath.energy]; linarith
      have h6 := mul_le_mul d1 ab (abs_nonneg _) (mul_nonneg hs (hv c))
      have h7 := mul_le_mul_of_nonneg_left (neg_abs_le (a e f)) d0
      linarith
    have h8 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hs (hv c))
    have h9 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hs)
    rw [split]
    linarith
  have losses : ∑ c, ∑ e ∈ cell c, w e * cost c e x ≤ κ * ∑ e, w e * q e := by
    rw [swap_cells cell fun c e => w e * cost c e x, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← mul_sum]
    calc _ ≤ w e * (κ * q e) := mul_le_mul_of_nonneg_left (h.total e x) (hw e)
      _ = _ := by ring
  have counts : ∑ c, ∑ e ∈ cell c, w e * q e ≤ 6 * ∑ e, w e * q e := by
    rw [swap_cells cell fun c e => w e * q e, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.degree e) (mul_nonneg (hw e) (hq e))
  have below := (sum_le_sum fun c (_ : c ∈ univ) => inside c).trans cover
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum] at below
  have := mul_le_mul_of_nonneg_left counts (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hs)
  rw [expand]
  linarith

end Cells

section Decay

variable {L T : ℕ} [NeZero L] [NeZero T]

def rate (κ : ℝ) : ℝ := 1 + (1 - κ) / 540

theorem decay_of_costs {E C : Type*} [Fintype E] [DecidableEq E] [Fintype C] (S : Fun E) (pos : E → Site4 L T)
    (mid : C → Site4 L T) {cell : C → Finset E} {cost : C → E → Fun E → ℝ} {κ : ℝ}
    (costs : Costs (heatBath S) cell cost κ) (near : ∀ c, ∀ e ∈ cell c, siteDist4 (mid c) (pos e) ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1) (o : Site4 L T) (F G : Fun E) (X Y : Finset E) (K : ℕ) (M N : ℝ)
    (hF : ∀ U, |F U| ≤ M) (hG : ∀ U, |G U| ≤ N) (hX : ∀ e ∉ X, ∀ U u, F (Function.update U e u) = F U)
    (hY : ∀ e ∉ Y, ∀ U u, G (Function.update U e u) = G U) (dX : ∀ e ∈ X, siteDist4 o (pos e) ≤ 1)
    (dY : ∀ e ∈ Y, K ≤ siteDist4 o (pos e)) :
    |(heatBath S).form F G - (heatBath S).form F (heatBath S).one * (heatBath S).form (heatBath S).one G| ≤
      4 / (1 - κ) * rate κ * √X.card * √Y.card * M * N * (rate κ)⁻¹ ^ K := by
  set s := (1 - κ) / 36
  have hs : 0 < s := by simp only [s]; linarith
  have hs1 : s ≤ 1 := by simp only [s]; linarith
  have ea : rate κ = 1 + s / 15 := by simp only [rate, s]; ring
  set a := rate κ
  have ha : 1 < a := by rw [ea]; linarith
  have ha0 : 0 < a := by linarith
  have a4 : a ^ 4 ≤ 1 + s := by
    rw [ea]
    have h0 : 0 ≤ s / 15 := by positivity
    have h1 : s / 15 ≤ 1 := by linarith
    nlinarith [pow_le_one₀ h0 h1 (n := 2), pow_le_one₀ h0 h1 (n := 3), mul_nonneg h0 h0,
      mul_nonneg h0 (mul_nonneg h0 h0), pow_nonneg h0 4, mul_le_mul_of_nonneg_left h1 h0,
      mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := 2)) h0,
      mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := 3)) h0]
  set δ := (1 - κ) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set B := heatBath S
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF fun _ => 1)
  have hN : 0 ≤ N := (abs_nonneg _).trans (hG fun _ => 1)
  set W : E → ℝ := fun e => a ^ (2 * siteDist4 o (pos e))
  have hW : ∀ e, 0 < W e := fun e => pow_pos ha0 _
  have gap : ∀ x, δ * ∑ e, W e * B.energy e x ≤ ∑ e, W e * B.form (B.rest e x) (B.gen x) := fun x => by
    have h := costs.weighted (w := W) (v := fun c => a ^ (2 * (siteDist4 o (mid c) - 1))) hs.le
      (fun e => (hW e).le) (fun c => (pow_pos ha0 _).le)
      (fun c e he => pow_le_pow_right₀ ha.le (by
        have h1 := near c e he
        have h2 := siteDist4_triangle o (pos e) (mid c)
        rw [siteDist4_comm (pos e) (mid c)] at h2
        omega))
      (fun c e he => by
        have h1 := near c e he
        have h2 := siteDist4_triangle o (mid c) (pos e)
        calc W e ≤ a ^ (4 + 2 * (siteDist4 o (mid c) - 1)) := pow_le_pow_right₀ ha.le (by omega)
          _ = a ^ 4 * a ^ (2 * (siteDist4 o (mid c) - 1)) := pow_add _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right a4 (pow_pos ha0 _).le) x
    have e1 : (1 : ℝ) - κ - 18 * s = δ := by simp only [δ, s]; ring
    rwa [e1] at h
  have main := HeatBath.covariance_le hW hδ gap (ergodic S) F G
  have up1 : √(∑ e, W e * B.energy e F) ≤ √X.card * (a * M) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * M), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_subset (subset_univ X) fun e _ he => by rw [energy_of_indep _ _ (hX e he), mul_zero]]
    calc ∑ e ∈ X, W e * B.energy e F ≤ ∑ _e ∈ X, (a * M) ^ 2 := by
          refine sum_le_sum fun e he => ?_
          have h1 : W e ≤ a ^ 2 := pow_le_pow_right₀ ha.le (by have := dX e he; omega)
          calc W e * B.energy e F ≤ a ^ 2 * M ^ 2 :=
                mul_le_mul h1 ((B.energy_le e F).trans (form_self_le _ F hF)) (B.energy_nonneg e F) (by positivity)
            _ = (a * M) ^ 2 := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have up2 : √(∑ e, B.energy e G / W e) ≤ √Y.card * (N * a⁻¹ ^ K) := by
    have hai : 0 ≤ a⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr ha0.le) K
    rw [← Real.sqrt_sq (mul_nonneg hN hai), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_subset (subset_univ Y) fun e _ he => by rw [energy_of_indep _ _ (hY e he), zero_div]]
    calc ∑ e ∈ Y, B.energy e G / W e ≤ ∑ _e ∈ Y, (N * a⁻¹ ^ K) ^ 2 := by
          refine sum_le_sum fun e he => ?_
          have h1 : a ^ (2 * K) ≤ W e := pow_le_pow_right₀ ha.le (by have := dY e he; omega)
          have h2 : B.energy e G ≤ N ^ 2 := (B.energy_le e G).trans (form_self_le _ G hG)
          calc B.energy e G / W e ≤ N ^ 2 / a ^ (2 * K) := div_le_div₀ (sq_nonneg N) h2 (pow_pos ha0 _) h1
            _ = (N * a⁻¹ ^ K) ^ 2 := by rw [mul_pow, ← pow_mul, inv_pow, mul_comm K 2]; rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have e2 : 2 / δ = 4 / (1 - κ) := by simp only [δ]; field_simp; norm_num
  rw [e2] at main
  have k0 : 0 < 1 - κ := by linarith
  calc _ ≤ 4 / (1 - κ) * √(∑ e, W e * B.energy e F) * √(∑ e, B.energy e G / W e) := main
    _ ≤ 4 / (1 - κ) * (√X.card * (a * M)) * (√Y.card * (N * a⁻¹ ^ K)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left up1 (by positivity)) up2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

end Decay

end Results.YMSquareBound
