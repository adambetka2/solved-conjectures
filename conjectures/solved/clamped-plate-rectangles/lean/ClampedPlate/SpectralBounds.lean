module

public import ClampedPlate.FourierEngine
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Complex
open scoped BigOperators Topology Real

namespace ClampedPlate

lemma abs_ge_two_iff (m : ℤ) : 2 ≤ |m| ↔ 2 ≤ m ∨ m ≤ -2 := by
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

lemma abs_le_one_iff (m : ℤ) : |m| ≤ 1 ↔ -1 ≤ m ∧ m ≤ 1 := by
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

lemma abs_eq_one_iff (m : ℤ) : |m| = 1 ↔ m = 1 ∨ m = -1 := by
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

lemma hasSum_inv_mul_succ (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun k : ℕ => (((k + N : ℝ) * (k + N + 1 : ℝ)))⁻¹) (N : ℝ)⁻¹ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have htelesc : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, (((k + N : ℝ) * (k + N + 1 : ℝ)))⁻¹ =
        (N : ℝ)⁻¹ - ((M + N : ℝ))⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (0 : ℝ) < (m + N : ℝ) := by positivity
        have h2 : (0 : ℝ) < (m + N + 1 : ℝ) := by positivity
        have hcast : ((m + 1 : ℕ) + (N : ℝ)) = (m : ℝ) + (N : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [ne_of_gt h1, ne_of_gt h2]
        ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp_rw [htelesc]
  have h0 : Tendsto (fun M : ℕ => ((M + N : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => (M : ℝ) + (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  simpa using (tendsto_const_nhds (x := (N : ℝ)⁻¹)).sub h0

lemma hasSum_inv_four_sq_sub_one :
    HasSum (fun k : ℕ => ((4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹) (1 / 2 : ℝ) := by
  have htelesc : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 - 1)⁻¹ =
        (1 / 2 : ℝ) * (1 - ((2 * M + 1 : ℝ))⁻¹) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
        have hden : (4 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 = (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) := by
          push_cast; ring
        have hnext : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
        rw [hden, hnext]
        field_simp [ne_of_gt h1, ne_of_gt h2]
        ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    exact le_of_lt (inv_pos.mpr this))]
  simp_rw [htelesc]
  have h0 : Tendsto (fun M : ℕ => ((2 * (M : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => 2 * (M : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp h1
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (1 / 2 : ℝ)

def neZeroEquivBoolNat : Bool × ℕ ≃ {m : ℤ // m ≠ 0} where
  toFun p :=
    if p.1 then ⟨(p.2 + 1 : ℤ), by omega⟩ else ⟨-((p.2 + 1 : ℤ)), by omega⟩
  invFun m :=
    if 0 < m.1 then (true, Int.toNat (m.1 - 1)) else (false, Int.toNat (-m.1 - 1))
  left_inv p := by
    rcases p with ⟨b, k⟩
    cases b <;> simp
  right_inv m := by
    rcases m with ⟨m, hm⟩
    by_cases h : 0 < m
    · simp only [h, ↓reduceIte, Subtype.mk.injEq]
      omega
    · simp only [h, ↓reduceIte, Bool.false_eq_true, Subtype.mk.injEq]
      omega

def absGeTwoEquivBoolNat : Bool × ℕ ≃ {m : ℤ // 2 ≤ |m|} where
  toFun p :=
    if p.1 then ⟨(p.2 + 2 : ℤ), (abs_ge_two_iff _).mpr (Or.inl (by omega))⟩
    else ⟨-((p.2 + 2 : ℤ)), (abs_ge_two_iff _).mpr (Or.inr (by omega))⟩
  invFun m :=
    if 0 < m.1 then (true, Int.toNat (m.1 - 2)) else (false, Int.toNat (-m.1 - 2))
  left_inv p := by
    rcases p with ⟨b, k⟩
    have h1 : (0 : ℤ) < (k : ℤ) + 2 := by omega
    cases b <;> simp [h1]
  right_inv m := by
    rcases m with ⟨m, hm⟩
    have hm' := (abs_ge_two_iff m).mp hm
    by_cases h : 0 < m
    · simp only [h, ↓reduceIte, Subtype.mk.injEq]
      omega
    · simp only [h, ↓reduceIte, Bool.false_eq_true, Subtype.mk.injEq]
      omega

lemma summable_ne_zero_of_even {f : ℤ → ℝ} (heven : ∀ m : ℤ, f (-m) = f m)
    (hS : Summable (fun k : ℕ => f (k + 1 : ℤ))) :
    Summable (fun m : {m : ℤ // m ≠ 0} => f m.1) ∧
    (∑' m : {m : ℤ // m ≠ 0}, f m.1) = 2 * ∑' k : ℕ, f (k + 1 : ℤ) := by
  have hsum : HasSum (fun p : Bool × ℕ => f (neZeroEquivBoolNat p).1)
      ((∑' k : ℕ, f (k + 1 : ℤ)) + (∑' k : ℕ, f (k + 1 : ℤ))) := by
    have h1 : HasSum (fun p : Bool × ℕ => if p.1 then f (neZeroEquivBoolNat p).1 else 0)
        (∑' k : ℕ, f (k + 1 : ℤ)) := by
      have hinj : Function.Injective (fun k : ℕ => (true, k)) := fun _ _ h => (Prod.mk.inj h).2
      have hout : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ => (true, k)) →
          (if p.1 then f (neZeroEquivBoolNat p).1 else 0) = 0 := by
        rintro ⟨b, k⟩ hb
        cases b
        · simp
        · exact absurd ⟨k, rfl⟩ hb
      rw [← hinj.hasSum_iff hout]
      simpa [Function.comp_def, neZeroEquivBoolNat] using hS.hasSum
    have h2 : HasSum (fun p : Bool × ℕ => if !p.1 then f (neZeroEquivBoolNat p).1 else 0)
        (∑' k : ℕ, f (k + 1 : ℤ)) := by
      have hinj : Function.Injective (fun k : ℕ => (false, k)) := fun _ _ h => (Prod.mk.inj h).2
      have hout : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ => (false, k)) →
          (if !p.1 then f (neZeroEquivBoolNat p).1 else 0) = 0 := by
        rintro ⟨b, k⟩ hb
        cases b
        · exact absurd ⟨k, rfl⟩ hb
        · simp
      rw [← hinj.hasSum_iff hout]
      have hcongr : (fun k : ℕ => f (neZeroEquivBoolNat (false, k)).1) = fun k : ℕ => f (k + 1 : ℤ) := by
        ext k; simp only [neZeroEquivBoolNat]; exact heven _
      simpa [Function.comp_def, hcongr] using hS.hasSum
    refine (h1.add h2).congr_fun fun p => ?_
    rcases p with ⟨b, k⟩
    cases b <;> simp
  have hsub : HasSum (fun m : {m : ℤ // m ≠ 0} => f m.1) (2 * ∑' k : ℕ, f (k + 1 : ℤ)) := by
    rw [← neZeroEquivBoolNat.hasSum_iff, two_mul]
    exact hsum
  exact ⟨hsub.summable, hsub.tsum_eq⟩

lemma summable_abs_ge_two_of_even {f : ℤ → ℝ} (heven : ∀ m : ℤ, f (-m) = f m)
    (hS : Summable (fun k : ℕ => f (k + 2 : ℤ))) :
    Summable (fun m : {m : ℤ // 2 ≤ |m|} => f m.1) ∧
    (∑' m : {m : ℤ // 2 ≤ |m|}, f m.1) = 2 * ∑' k : ℕ, f (k + 2 : ℤ) := by
  have hsum : HasSum (fun p : Bool × ℕ => f (absGeTwoEquivBoolNat p).1)
      ((∑' k : ℕ, f (k + 2 : ℤ)) + (∑' k : ℕ, f (k + 2 : ℤ))) := by
    have h1 : HasSum (fun p : Bool × ℕ => if p.1 then f (absGeTwoEquivBoolNat p).1 else 0)
        (∑' k : ℕ, f (k + 2 : ℤ)) := by
      have hinj : Function.Injective (fun k : ℕ => (true, k)) := fun _ _ h => (Prod.mk.inj h).2
      have hout : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ => (true, k)) →
          (if p.1 then f (absGeTwoEquivBoolNat p).1 else 0) = 0 := by
        rintro ⟨b, k⟩ hb
        cases b
        · simp
        · exact absurd ⟨k, rfl⟩ hb
      rw [← hinj.hasSum_iff hout]
      simpa [Function.comp_def, absGeTwoEquivBoolNat] using hS.hasSum
    have h2 : HasSum (fun p : Bool × ℕ => if !p.1 then f (absGeTwoEquivBoolNat p).1 else 0)
        (∑' k : ℕ, f (k + 2 : ℤ)) := by
      have hinj : Function.Injective (fun k : ℕ => (false, k)) := fun _ _ h => (Prod.mk.inj h).2
      have hout : ∀ p : Bool × ℕ, p ∉ Set.range (fun k : ℕ => (false, k)) →
          (if !p.1 then f (absGeTwoEquivBoolNat p).1 else 0) = 0 := by
        rintro ⟨b, k⟩ hb
        cases b
        · exact absurd ⟨k, rfl⟩ hb
        · simp
      rw [← hinj.hasSum_iff hout]
      have hcongr : (fun k : ℕ => f (absGeTwoEquivBoolNat (false, k)).1) = fun k : ℕ => f (k + 2 : ℤ) := by
        ext k; simp only [absGeTwoEquivBoolNat]; exact heven _
      simpa [Function.comp_def, hcongr] using hS.hasSum
    refine (h1.add h2).congr_fun fun p => ?_
    rcases p with ⟨b, k⟩
    cases b <;> simp
  have hsub : HasSum (fun m : {m : ℤ // 2 ≤ |m|} => f m.1) (2 * ∑' k : ℕ, f (k + 2 : ℤ)) := by
    rw [← absGeTwoEquivBoolNat.hasSum_iff, two_mul]
    exact hsum
  exact ⟨hsub.summable, hsub.tsum_eq⟩

lemma weighted_boundary_zero_bound {P : ℤ → Prop} [DecidablePred P]
    {c : ℤ → ℂ} {a : ℤ → ℝ} {C : ℝ}
    (hC : 0 < C) (hP0 : ¬ P 0)
    (hsum : HasSum (fun m : ℤ => (-1 : ℂ) ^ m * c m) 0)
    (hzero : ∀ m : ℤ, m ≠ 0 → ¬ P m → c m = 0)
    (ha_pos : ∀ m : {m : ℤ // P m}, 0 < a m.1)
    (hinv_sum : Summable (fun m : {m : ℤ // P m} => (a m.1)⁻¹))
    (hinv_le : C * (∑' m : {m : ℤ // P m}, (a m.1)⁻¹) ≤ 1)
    (hE : Summable (fun m : {m : ℤ // P m} => a m.1 * ‖c m.1‖ ^ 2)) :
    C * ‖c 0‖ ^ 2 ≤ ∑' m : {m : ℤ // P m}, a m.1 * ‖c m.1‖ ^ 2 := by
  have hcnorm_sum : Summable (fun m : {m : ℤ // P m} => ‖c m.1‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
      ((hinv_sum.add hE).mul_left (1 / 2 : ℝ))
    have ha := ha_pos m
    have hsq : 0 ≤ (1 - a m.1 * ‖c m.1‖) ^ 2 / a m.1 := div_nonneg (sq_nonneg _) (le_of_lt ha)
    have hid : (1 - a m.1 * ‖c m.1‖) ^ 2 / a m.1 =
        (a m.1)⁻¹ - 2 * ‖c m.1‖ + a m.1 * ‖c m.1‖ ^ 2 := by
      field_simp [ne_of_gt ha]; ring
    linarith [hsq, hid]
  have hsign_norm : ∀ m : ℤ, ‖(-1 : ℂ) ^ m * c m‖ = ‖c m‖ := by
    intro m
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  have hP_sum_c : Summable (fun m : {m : ℤ // P m} => (-1 : ℂ) ^ m.1 * c m.1) :=
    Summable.of_norm (by simpa [hsign_norm] using hcnorm_sum)
  set S_P : ℂ := ∑' m : {m : ℤ // P m}, (-1 : ℂ) ^ m.1 * c m.1
  have hP_has : HasSum (fun m : ℤ => if P m then (-1 : ℂ) ^ m * c m else 0) S_P := by
    have hinj : Function.Injective (Subtype.val : {m : ℤ // P m} → ℤ) := Subtype.val_injective
    have hout : ∀ m : ℤ, m ∉ Set.range (Subtype.val : {m : ℤ // P m} → ℤ) →
        (if P m then (-1 : ℂ) ^ m * c m else 0) = 0 := by
      intro m hm
      by_cases hPm : P m
      · exact absurd ⟨⟨m, hPm⟩, rfl⟩ hm
      · simp [hPm]
    rw [← hinj.hasSum_iff hout]
    exact hP_sum_c.hasSum.congr_fun fun m => by simp [m.2]
  have h0_has : HasSum (fun m : ℤ => if m = 0 then c 0 else 0) (c 0) :=
    hasSum_ite_eq 0 (c 0)
  have hall_has : HasSum (fun m : ℤ => (-1 : ℂ) ^ m * c m) (S_P + c 0) := by
    refine (hP_has.add h0_has).congr_fun fun m => ?_
    by_cases hm0 : m = 0
    · subst hm0; simp [hP0]
    · by_cases hPm : P m
      · simp [hm0, hPm]
      · simp [hm0, hPm, hzero m hm0 hPm]
  have hSc0 : S_P + c 0 = 0 := hall_has.unique hsum
  have hc0_eq : c 0 = -S_P := eq_neg_of_add_eq_zero_right hSc0
  have hc0_le : ‖c 0‖ ≤ ∑' m : {m : ℤ // P m}, ‖c m.1‖ := by
    rw [hc0_eq, norm_neg]
    have h1 : ‖S_P‖ ≤ ∑' m : {m : ℤ // P m}, ‖(-1 : ℂ) ^ m.1 * c m.1‖ :=
      norm_tsum_le_tsum_norm (by simpa [hsign_norm] using hcnorm_sum)
    have h2 : (∑' m : {m : ℤ // P m}, ‖(-1 : ℂ) ^ m.1 * c m.1‖) =
        ∑' m : {m : ℤ // P m}, ‖c m.1‖ := tsum_congr fun m => hsign_norm m.1
    linarith
  set t : ℝ := C * ‖c 0‖
  have ht_nn : 0 ≤ t := mul_nonneg (le_of_lt hC) (norm_nonneg _)
  have hpt : ∀ m : {m : ℤ // P m},
      2 * t * ‖c m.1‖ ≤ t ^ 2 * (a m.1)⁻¹ + a m.1 * ‖c m.1‖ ^ 2 := by
    intro m
    have ha := ha_pos m
    have hsq : 0 ≤ (t - a m.1 * ‖c m.1‖) ^ 2 / a m.1 := div_nonneg (sq_nonneg _) (le_of_lt ha)
    have hid : (t - a m.1 * ‖c m.1‖) ^ 2 / a m.1 =
        t ^ 2 * (a m.1)⁻¹ - 2 * t * ‖c m.1‖ + a m.1 * ‖c m.1‖ ^ 2 := by
      field_simp [ne_of_gt ha]; ring
    linarith [hsq, hid]
  have hsum_le : ∑' m : {m : ℤ // P m}, (2 * t * ‖c m.1‖) ≤
      ∑' m : {m : ℤ // P m}, (t ^ 2 * (a m.1)⁻¹ + a m.1 * ‖c m.1‖ ^ 2) :=
    (hcnorm_sum.mul_left (2 * t)).tsum_le_tsum hpt ((hinv_sum.mul_left (t ^ 2)).add hE)
  rw [tsum_mul_left, (hinv_sum.mul_left (t ^ 2)).tsum_add hE, tsum_mul_left] at hsum_le
  have h1 : 2 * t * ‖c 0‖ ≤ 2 * t * ∑' m : {m : ℤ // P m}, ‖c m.1‖ :=
    mul_le_mul_of_nonneg_left hc0_le (by linarith)
  have h2 : t ^ 2 * ∑' m : {m : ℤ // P m}, (a m.1)⁻¹ ≤ C * ‖c 0‖ ^ 2 := by
    have hfac : t ^ 2 * ∑' m : {m : ℤ // P m}, (a m.1)⁻¹ =
        (C * ‖c 0‖ ^ 2) * (C * ∑' m : {m : ℤ // P m}, (a m.1)⁻¹) := by
      simp only [t]; ring
    rw [hfac]
    have hnn : 0 ≤ C * ‖c 0‖ ^ 2 := by positivity
    nlinarith [hinv_le, hnn]
  have h3 : 2 * t * ‖c 0‖ = 2 * C * ‖c 0‖ ^ 2 := by simp only [t]; ring
  linarith

def piFinSuccAboveIntEquiv {n : ℕ} (j : Fin (n + 1)) :
    (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) where
  toFun p := j.insertNth (α := fun _ => ℤ) p.2 p.1
  invFun k := (fun r => k (j.succAbove r), k j)
  left_inv p := by
    ext r
    · simp
    · simp
  right_inv k := by
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
      simp

lemma tsum_piFinSuccAbove_int {n : ℕ} {f : (Fin (n + 1) → ℤ) → ℝ} (j : Fin (n + 1))
    (hf : Summable f) :
    (∀ k' : Fin n → ℤ, Summable (fun m : ℤ => f (j.insertNth (α := fun _ => ℤ) m k'))) ∧
    (∑' k : Fin (n + 1) → ℤ, f k) =
      ∑' k' : Fin n → ℤ, ∑' m : ℤ, f (j.insertNth (α := fun _ => ℤ) m k') := by
  let e := piFinSuccAboveIntEquiv j
  have hfe : Summable (f ∘ e) := (e.summable_iff).mpr hf
  have hslice : ∀ k' : Fin n → ℤ, Summable (fun m : ℤ => f (j.insertNth (α := fun _ => ℤ) m k')) := by
    intro k'
    have hinj : Function.Injective (fun m : ℤ => (k', m)) := fun _ _ h => (Prod.mk.inj h).2
    exact hfe.comp_injective hinj
  refine ⟨hslice, ?_⟩
  rw [← e.tsum_eq f]
  exact hfe.tsum_prod' hslice

lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    (∑' m : ℤ, f m) = f 0 + ∑' m : {m : ℤ // m ≠ 0}, f m.1 := by
  have h0 : HasSum (fun m : ℤ => if m = 0 then f 0 else 0) (f 0) := hasSum_ite_eq 0 (f 0)
  have hrest_sum : Summable (fun m : {m : ℤ // m ≠ 0} => f m.1) :=
    hf.comp_injective Subtype.val_injective
  have hrest : HasSum (fun m : ℤ => if m ≠ 0 then f m else 0)
      (∑' m : {m : ℤ // m ≠ 0}, f m.1) := by
    have hinj : Function.Injective (Subtype.val : {m : ℤ // m ≠ 0} → ℤ) := Subtype.val_injective
    have hout : ∀ m : ℤ, m ∉ Set.range (Subtype.val : {m : ℤ // m ≠ 0} → ℤ) →
        (if m ≠ 0 then f m else 0) = 0 := by
      intro m hm
      by_cases h : m ≠ 0
      · exact absurd ⟨⟨m, h⟩, rfl⟩ hm
      · simp [h]
    rw [← hinj.hasSum_iff hout]
    exact hrest_sum.hasSum.congr_fun fun m => by simp [m.2]
  have hall : HasSum f (f 0 + ∑' m : {m : ℤ // m ≠ 0}, f m.1) := by
    refine (h0.add hrest).congr_fun fun m => ?_
    by_cases hm : m = 0 <;> simp [hm]
  exact hall.tsum_eq

lemma poincare_dirichlet {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d) :
    Real.pi ^ 2 * ∫ x, (u x) ^ 2 ≤ ∫ x, (partialDeriv j u x) ^ 2 := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
      have hu_sum := hasSum_sq_cubeFourierCoeff hu
      have hd_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hu j
      have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
      have hdiff_sum : Summable (fun k : Fin (n + 1) → ℤ =>
          ((4 : ℝ) * (k j : ℝ) ^ 2 - 1) * ‖cubeFourierCoeff u k‖ ^ 2) := by
        have h1 : Summable (fun k : Fin (n + 1) → ℤ => (4 : ℝ) * (k j : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2) := by
          have := hd_sum.summable.mul_left (Real.pi ^ 2)⁻¹
          refine this.congr fun k => ?_
          field_simp [ne_of_gt hpi2]
        have h2 := hu_sum.summable
        refine (h1.sub h2).congr fun k => by ring
      have hinv_all := summable_ne_zero_of_even
        (f := fun m : ℤ => ((4 : ℝ) * (m : ℝ) ^ 2 - 1)⁻¹)
        (fun m => by push_cast; ring)
        (by
          simpa [Nat.cast_add, Nat.cast_one] using hasSum_inv_four_sq_sub_one.summable)
      have hinv_val : ∑' m : {m : ℤ // m ≠ 0}, ((4 : ℝ) * (m.1 : ℝ) ^ 2 - 1)⁻¹ = 1 := by
        rw [hinv_all.2]
        have h5 : (∑' k : ℕ, ((4 : ℝ) * ((k + 1 : ℤ) : ℝ) ^ 2 - 1)⁻¹) = 1 / 2 := by
          simpa using hasSum_inv_four_sq_sub_one.tsum_eq
        rw [h5]; ring
      have hslice_nn : ∀ k' : Fin n → ℤ,
          0 ≤ ∑' m : ℤ, ((4 : ℝ) * (m : ℝ) ^ 2 - 1) *
            ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ ^ 2 := by
        intro k'
        have hsub := (tsum_piFinSuccAbove_int j hdiff_sum).1 k'
        have hsub' : Summable (fun m : ℤ => ((4 : ℝ) * (m : ℝ) ^ 2 - 1) *
            ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ ^ 2) := by
          simpa [Fin.insertNth_apply_same] using hsub
        rw [tsum_int_split_zero hsub']
        have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => m ≠ 0)
          (c := fun m => cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k'))
          (a := fun m => (4 : ℝ) * (m : ℝ) ^ 2 - 1)
          (C := 1) zero_lt_one (by simp)
          (hasSum_boundary_cubeFourierCoeff hu j k')
          (fun m hm hnot => absurd hm hnot)
          (fun m => by
            have hm1 : (1 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast Int.one_le_abs m.2
            have hsq : (1 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
            linarith)
          hinv_all.1
          (by rw [hinv_val]; norm_num)
          (hsub'.comp_injective Subtype.val_injective)
        norm_num at hbd ⊢
        linarith
      have htotal_nn : 0 ≤ ∑' k : Fin (n + 1) → ℤ,
          ((4 : ℝ) * (k j : ℝ) ^ 2 - 1) * ‖cubeFourierCoeff u k‖ ^ 2 := by
        rw [(tsum_piFinSuccAbove_int j hdiff_sum).2]
        refine tsum_nonneg fun k' => ?_
        simpa [Fin.insertNth_apply_same] using hslice_nn k'
      have hmul : 0 ≤ Real.pi ^ 2 * ∑' k : Fin (n + 1) → ℤ,
          ((4 : ℝ) * (k j : ℝ) ^ 2 - 1) * ‖cubeFourierCoeff u k‖ ^ 2 :=
        mul_nonneg (le_of_lt hpi2) htotal_nn
      have hdiff_eq :
          Real.pi ^ 2 * ∑' k : Fin (n + 1) → ℤ,
            ((4 : ℝ) * (k j : ℝ) ^ 2 - 1) * ‖cubeFourierCoeff u k‖ ^ 2 =
          (∫ x, (partialDeriv j u x) ^ 2) - Real.pi ^ 2 * ∫ x, (u x) ^ 2 := by
        rw [← tsum_mul_left]
        have h1 : (fun k : Fin (n + 1) → ℤ =>
            Real.pi ^ 2 * (((4 : ℝ) * (k j : ℝ) ^ 2 - 1) * ‖cubeFourierCoeff u k‖ ^ 2)) =
            fun k => (4 * Real.pi ^ 2 * (k j : ℝ) ^ 2) * ‖cubeFourierCoeff u k‖ ^ 2 -
              Real.pi ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 := funext fun k => by ring
        rw [h1, hd_sum.summable.tsum_sub (hu_sum.summable.mul_left _), tsum_mul_left,
          hd_sum.tsum_eq, hu_sum.tsum_eq]
      linarith

lemma poincare_mixed_sq {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j ℓ : Fin d) :
    Real.pi ^ 2 * ∫ x, (partialDeriv ℓ u x) ^ 2 ≤ ∫ x, (secondPartial j ℓ u x) ^ 2 :=
  poincare_dirichlet (hu.partialDeriv ℓ) j

lemma poincare_mixed_u {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j ℓ : Fin d) :
    Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial j ℓ u x) ^ 2 := by
  have h1 := poincare_dirichlet hu ℓ
  have h2 := poincare_mixed_sq hu j ℓ
  have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  have h3 := mul_le_mul_of_nonneg_left h1 hpi2
  have h4 : Real.pi ^ 2 * (Real.pi ^ 2 * ∫ x, (u x) ^ 2) = Real.pi ^ 4 * ∫ x, (u x) ^ 2 := by ring
  linarith

lemma buckling_1d {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d) :
    4 * Real.pi ^ 2 * ∫ x, (partialDeriv j u x) ^ 2 ≤ ∫ x, (secondPartial j j u x) ^ 2 := by
  have hd := hasSum_sq_cubeFourierCoeff_partialDeriv hu j
  have hdd := hasSum_sq_cubeFourierCoeff_secondPartial hu j j
  rw [← hd.tsum_eq, ← hdd.tsum_eq, ← tsum_mul_left]
  refine (hd.summable.mul_left _).tsum_le_tsum (fun k => ?_) hdd.summable
  have hnorm : 0 ≤ ‖cubeFourierCoeff u k‖ ^ 2 := sq_nonneg _
  have hk_le : (k j : ℝ) ^ 2 ≤ (k j : ℝ) ^ 4 := by
    by_cases hk : k j = 0
    · simp [hk]
    · have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have hsq : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by nlinarith [sq_abs (k j : ℝ)]
      nlinarith
  have hL : 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (k j : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2) =
      16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 := by ring
  have hR : 16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * (k j : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 =
      16 * Real.pi ^ 4 * (k j : ℝ) ^ 4 * ‖cubeFourierCoeff u k‖ ^ 2 := by ring
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by positivity)) hnorm

lemma odd_poincare {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d)
    (hodd : ∀ x, reflectFun j u x = -(u x)) :
    4 * Real.pi ^ 2 * ∫ x, (u x) ^ 2 ≤ ∫ x, (partialDeriv j u x) ^ 2 := by
  have hu_sum := hasSum_sq_cubeFourierCoeff hu
  have hd_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hu j
  rw [← hu_sum.tsum_eq, ← hd_sum.tsum_eq, ← tsum_mul_left]
  refine (hu_sum.summable.mul_left _).tsum_le_tsum (fun k => ?_) hd_sum.summable
  by_cases hk : k j = 0
  · simp [cubeFourierCoeff_odd_zero j hodd k hk]
  · have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hsq : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by nlinarith [sq_abs (k j : ℝ)]
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 := by positivity
    nlinarith

lemma odd_beam_1d {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d)
    (hodd : ∀ x, reflectFun j u x = -(u x)) :
    16 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial j j u x) ^ 2 := by
  have h1 := odd_poincare hu j hodd
  have h2 := buckling_1d hu j
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * Real.pi ^ 2)
  have h4 : 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * ∫ x, (u x) ^ 2) =
      16 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 := by ring
  linarith

lemma odd_mixed_grad {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j ℓ : Fin d)
    (hodd : ∀ x, reflectFun j u x = -(u x)) :
    4 * Real.pi ^ 2 * ∫ x, (partialDeriv ℓ u x) ^ 2 ≤ ∫ x, (secondPartial j ℓ u x) ^ 2 := by
  have hd_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hu ℓ
  have hdd_sum := hasSum_sq_cubeFourierCoeff_secondPartial hu j ℓ
  rw [← hd_sum.tsum_eq, ← hdd_sum.tsum_eq, ← tsum_mul_left]
  refine (hd_sum.summable.mul_left _).tsum_le_tsum (fun k => ?_) hdd_sum.summable
  by_cases hk : k j = 0
  · simp [cubeFourierCoeff_odd_zero j hodd k hk]
  · have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hsq : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by nlinarith [sq_abs (k j : ℝ)]
    have hnn : 0 ≤ 16 * Real.pi ^ 4 * (k ℓ : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 := by positivity
    have hL : 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2 * (k ℓ : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2) =
        16 * Real.pi ^ 4 * (k ℓ : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 := by ring
    have hR : 16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * (k ℓ : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2 =
        (k j : ℝ) ^ 2 * (16 * Real.pi ^ 4 * (k ℓ : ℝ) ^ 2 * ‖cubeFourierCoeff u k‖ ^ 2) := by ring
    rw [hL, hR]
    nlinarith

lemma tsum_nat_shift3 {f : ℕ → ℝ} (hsum3 : Summable (fun k : ℕ => f (k + 3))) :
    Summable f ∧ (∑' k : ℕ, f k) = f 0 + f 1 + f 2 + (∑' k : ℕ, f (k + 3)) := by
  have hf_sum : Summable f := (summable_nat_add_iff 3).mp hsum3
  refine ⟨hf_sum, ?_⟩
  have h1 := hf_sum.sum_add_tsum_nat_add 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
  linarith

lemma tsum_nat_shift2 {f : ℕ → ℝ} (hsum2 : Summable (fun k : ℕ => f (k + 2))) :
    Summable f ∧ (∑' k : ℕ, f k) = f 0 + f 1 + (∑' k : ℕ, f (k + 2)) := by
  have hf_sum : Summable f := (summable_nat_add_iff 2).mp hsum2
  refine ⟨hf_sum, ?_⟩
  have h1 := hf_sum.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
  linarith

lemma pow4_ge_of_ge {x c : ℝ} (hc : 0 ≤ c) (hx : c ≤ x) : c ^ 4 ≤ x ^ 4 := by
  have h2 : c ^ 2 ≤ x ^ 2 := by nlinarith
  nlinarith [sq_nonneg c, sq_nonneg x]

lemma beam_1d {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d) :
    5 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 ≤ ∫ x, (secondPartial j j u x) ^ 2 := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
      have hu_sum := hasSum_sq_cubeFourierCoeff hu
      have hdd_sum := hasSum_sq_cubeFourierCoeff_secondPartial hu j j
      have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
      have hdiff_sum : Summable (fun k : Fin (n + 1) → ℤ =>
          ((16 : ℝ) * (k j : ℝ) ^ 4 - 5) * ‖cubeFourierCoeff u k‖ ^ 2) := by
        have h1 : Summable (fun k : Fin (n + 1) → ℤ =>
            (16 : ℝ) * (k j : ℝ) ^ 4 * ‖cubeFourierCoeff u k‖ ^ 2) := by
          have := hdd_sum.summable.mul_left (Real.pi ^ 4)⁻¹
          refine this.congr fun k => ?_
          field_simp [ne_of_gt hpi4]
        have h2 := hu_sum.summable.mul_left (5 : ℝ)
        refine (h1.sub h2).congr fun k => by ring
      have htail_dom : ∀ k : ℕ,
          ((16 : ℝ) * (((k + 3 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹ ≤
            (1 / 240 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹ := by
        intro k
        set r : ℝ := (k : ℝ) + 4
        have hr4 : 4 ≤ r := by simp only [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have hcast1 : (((k + 3 : ℕ) + 1 : ℤ) : ℝ) = r := by simp only [r]; push_cast; ring
        have hcast2 : (k + 3 : ℝ) * (k + 3 + 1 : ℝ) = (r - 1) * r := by simp only [r]; ring
        rw [hcast1, hcast2]
        have hden1 : 0 < 240 * ((r - 1) * r) := by nlinarith
        have hden2 : 240 * ((r - 1) * r) ≤ 16 * r ^ 4 - 5 := by
          have hs : 0 ≤ r - 4 := by linarith
          have hid : 16 * r ^ 4 - 5 - 240 * ((r - 1) * r) =
              16 * (r - 4) ^ 4 + 256 * (r - 4) ^ 3 + 1296 * (r - 4) ^ 2 + 2416 * (r - 4) + 1211 := by ring
          nlinarith [sq_nonneg (r - 4), pow_nonneg hs 3, pow_nonneg hs 4]
        have hinv := inv_anti₀ hden1 hden2
        have hmul : (240 * ((r - 1) * r))⁻¹ = (1 / 240 : ℝ) * ((r - 1) * r)⁻¹ := by
          field_simp [ne_of_gt hden1]
        linarith
      have htail_base : HasSum (fun k : ℕ => (1 / 240 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹)
          ((1 / 240 : ℝ) * (3 : ℝ)⁻¹) := by
        simpa using (hasSum_inv_mul_succ 3 (by norm_num)).mul_left (1 / 240 : ℝ)
      have htail_sum : Summable (fun k : ℕ => ((16 : ℝ) * (((k + 3 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹) :=
        Summable.of_nonneg_of_le (fun k => by
          have hk : (1 : ℝ) ≤ (((k + 3 : ℕ) + 1 : ℤ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + 3)
          have hk4 : (1 : ℝ) ≤ (((k + 3 : ℕ) + 1 : ℤ) : ℝ) ^ 4 := by simpa using pow4_ge_of_ge zero_le_one hk
          exact le_of_lt (inv_pos.mpr (by linarith))) htail_dom htail_base.summable
      have htail_le : ∑' k : ℕ, ((16 : ℝ) * (((k + 3 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹ ≤
          (1 / 240 : ℝ) * (3 : ℝ)⁻¹ := by
        rw [← htail_base.tsum_eq]
        exact htail_sum.tsum_le_tsum htail_dom htail_base.summable
      have hnat_info := tsum_nat_shift3
        (f := fun k : ℕ => ((16 : ℝ) * ((k + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹) htail_sum
      have hinv_all := summable_ne_zero_of_even
        (f := fun m : ℤ => ((16 : ℝ) * (m : ℝ) ^ 4 - 5)⁻¹)
        (fun m => by push_cast; ring) hnat_info.1
      have hinv_bound : (5 : ℝ) * (∑' m : {m : ℤ // m ≠ 0}, ((16 : ℝ) * (m.1 : ℝ) ^ 4 - 5)⁻¹) ≤ 1 := by
        rw [hinv_all.2, hnat_info.2]
        have h0 : ((16 : ℝ) * (((0 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹ = (11 : ℝ)⁻¹ := by norm_num
        have h1 : ((16 : ℝ) * (((1 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹ = (251 : ℝ)⁻¹ := by norm_num
        have h2 : ((16 : ℝ) * (((2 : ℕ) + 1 : ℤ) : ℝ) ^ 4 - 5)⁻¹ = (1291 : ℝ)⁻¹ := by norm_num
        rw [h0, h1, h2]
        linarith [htail_le]
      have hslice_nn : ∀ k' : Fin n → ℤ,
          0 ≤ ∑' m : ℤ, ((16 : ℝ) * (m : ℝ) ^ 4 - 5) *
            ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ ^ 2 := by
        intro k'
        have hsub' : Summable (fun m : ℤ => ((16 : ℝ) * (m : ℝ) ^ 4 - 5) *
            ‖cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k')‖ ^ 2) := by
          simpa [Fin.insertNth_apply_same] using (tsum_piFinSuccAbove_int j hdiff_sum).1 k'
        rw [tsum_int_split_zero hsub']
        have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => m ≠ 0)
          (c := fun m => cubeFourierCoeff u (j.insertNth (α := fun _ => ℤ) m k'))
          (a := fun m => (16 : ℝ) * (m : ℝ) ^ 4 - 5)
          (C := 5) (by norm_num) (by simp)
          (hasSum_boundary_cubeFourierCoeff hu j k')
          (fun m hm hnot => absurd hm hnot)
          (fun m => by
            have hm1 : (1 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast Int.one_le_abs m.2
            have hsq : (1 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
            nlinarith)
          hinv_all.1 hinv_bound
          (hsub'.comp_injective Subtype.val_injective)
        norm_num at hbd ⊢
        linarith
      have htotal_nn : 0 ≤ ∑' k : Fin (n + 1) → ℤ,
          ((16 : ℝ) * (k j : ℝ) ^ 4 - 5) * ‖cubeFourierCoeff u k‖ ^ 2 := by
        rw [(tsum_piFinSuccAbove_int j hdiff_sum).2]
        refine tsum_nonneg fun k' => ?_
        simpa [Fin.insertNth_apply_same] using hslice_nn k'
      have hmul : 0 ≤ Real.pi ^ 4 * ∑' k : Fin (n + 1) → ℤ,
          ((16 : ℝ) * (k j : ℝ) ^ 4 - 5) * ‖cubeFourierCoeff u k‖ ^ 2 :=
        mul_nonneg (le_of_lt hpi4) htotal_nn
      have hdiff_eq :
          Real.pi ^ 4 * ∑' k : Fin (n + 1) → ℤ,
            ((16 : ℝ) * (k j : ℝ) ^ 4 - 5) * ‖cubeFourierCoeff u k‖ ^ 2 =
          (∫ x, (secondPartial j j u x) ^ 2) - 5 * Real.pi ^ 4 * ∫ x, (u x) ^ 2 := by
        rw [← tsum_mul_left]
        have h1 : (fun k : Fin (n + 1) → ℤ =>
            Real.pi ^ 4 * (((16 : ℝ) * (k j : ℝ) ^ 4 - 5) * ‖cubeFourierCoeff u k‖ ^ 2)) =
            fun k => (16 * Real.pi ^ 4 * (k j : ℝ) ^ 2 * (k j : ℝ) ^ 2) * ‖cubeFourierCoeff u k‖ ^ 2 -
              (5 * Real.pi ^ 4) * ‖cubeFourierCoeff u k‖ ^ 2 := funext fun k => by ring
        rw [h1, hdd_sum.summable.tsum_sub (hu_sum.summable.mul_left _), tsum_mul_left,
          hdd_sum.tsum_eq, hu_sum.tsum_eq]
      linarith

lemma odd_buckling_1d {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (j : Fin d)
    (hodd : ∀ x, reflectFun j u x = -(u x)) :
    8 * Real.pi ^ 2 * ∫ x, (partialDeriv j u x) ^ 2 ≤ ∫ x, (secondPartial j j u x) ^ 2 := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
      let v := partialDeriv j u
      have hv : IsTestFun (unitCube (n + 1)) v := hu.partialDeriv j
      have hv_sum := hasSum_sq_cubeFourierCoeff hv
      have hdv_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hv j
      have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
      have hdiff_sum : Summable (fun k : Fin (n + 1) → ℤ =>
          ((k j : ℝ) ^ 2 - 2) * ‖cubeFourierCoeff v k‖ ^ 2) := by
        have h1 : Summable (fun k : Fin (n + 1) → ℤ => (k j : ℝ) ^ 2 * ‖cubeFourierCoeff v k‖ ^ 2) := by
          have := hdv_sum.summable.mul_left (4 * Real.pi ^ 2)⁻¹
          refine this.congr fun k => ?_
          field_simp [ne_of_gt hpi2]
        refine (h1.sub (hv_sum.summable.mul_left 2)).congr fun k => by ring
      have htail_dom : ∀ k : ℕ,
          (((k + 2 : ℤ) : ℝ) ^ 2 - 2)⁻¹ ≤ (((k + 1 : ℝ) * (k + 1 + 1 : ℝ)))⁻¹ := by
        intro k
        have hden1 : (0 : ℝ) < (k + 1 : ℝ) * (k + 1 + 1 : ℝ) := by positivity
        have hden2 : (k + 1 : ℝ) * (k + 1 + 1 : ℝ) ≤ ((k + 2 : ℤ) : ℝ) ^ 2 - 2 := by
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact inv_anti₀ hden1 hden2
      have htail_base : HasSum (fun k : ℕ => (((k + 1 : ℝ) * (k + 1 + 1 : ℝ)))⁻¹) (1 : ℝ)⁻¹ := by
        simpa using hasSum_inv_mul_succ 1 (by norm_num)
      have htail_sum : Summable (fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 2 - 2)⁻¹) :=
        Summable.of_nonneg_of_le (fun k => by
          have hk : (2 : ℝ) ≤ ((k + 2 : ℤ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact le_of_lt (inv_pos.mpr (by nlinarith))) htail_dom htail_base.summable
      have htail_le : ∑' k : ℕ, (((k + 2 : ℤ) : ℝ) ^ 2 - 2)⁻¹ ≤ 1 := by
        have h1 := htail_sum.tsum_le_tsum htail_dom htail_base.summable
        rw [htail_base.tsum_eq] at h1
        have h2 : (1 : ℝ)⁻¹ = 1 := by norm_num
        linarith
      have hinv_all := summable_abs_ge_two_of_even
        (f := fun m : ℤ => ((m : ℝ) ^ 2 - 2)⁻¹) (fun m => by push_cast; ring) htail_sum
      have hinv_le : ∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2)⁻¹ ≤ 2 := by
        rw [hinv_all.2]; linarith
      have hslice_nn : ∀ k' : Fin n → ℤ,
          0 ≤ ∑' m : ℤ, ((m : ℝ) ^ 2 - 2) *
            ‖cubeFourierCoeff v (j.insertNth (α := fun _ => ℤ) m k')‖ ^ 2 := by
        intro k'
        let d : ℤ → ℂ := fun m => cubeFourierCoeff v (j.insertNth (α := fun _ => ℤ) m k')
        have hsub' : Summable (fun m : ℤ => ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2) := by
          simpa [d, Fin.insertNth_apply_same] using (tsum_piFinSuccAbove_int j hdiff_sum).1 k'
        have hd0 : d 0 = 0 := by
          simp only [d, v]
          rw [cubeFourierCoeff_partialDeriv hu j]
          simp
        have hdm1 : d (-1) = d 1 := by
          simp only [d, v]
          rw [cubeFourierCoeff_partialDeriv hu j, cubeFourierCoeff_partialDeriv hu j]
          have hupd : j.insertNth (α := fun _ => ℤ) (-1) k' =
              Function.update (j.insertNth (α := fun _ => ℤ) 1 k') j
                (-(j.insertNth (α := fun _ => ℤ) 1 k' j)) := by
            ext i
            by_cases hi : i = j
            · subst hi; simp
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi; simp
          rw [hupd, cubeFourierCoeff_odd j hodd]
          simp
        have hE_sum : Summable (fun m : {m : ℤ // 2 ≤ |m|} => ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2) :=
          hsub'.comp_injective Subtype.val_injective
        have ha_pos : ∀ m : {m : ℤ // 2 ≤ |m|}, 0 < (m.1 : ℝ) ^ 2 - 2 := by
          intro m
          have hm2 : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast m.2
          have hsq : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
          linarith
        have hdnorm_sum : Summable (fun m : {m : ℤ // 2 ≤ |m|} => ‖d m.1‖) := by
          refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
            ((hinv_all.1.add hE_sum).mul_left (1 / 2 : ℝ))
          have ha := ha_pos m
          have hsq : 0 ≤ (1 - ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖) ^ 2 / ((m.1 : ℝ) ^ 2 - 2) :=
            div_nonneg (sq_nonneg _) (le_of_lt ha)
          have hid : (1 - ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖) ^ 2 / ((m.1 : ℝ) ^ 2 - 2) =
              ((m.1 : ℝ) ^ 2 - 2)⁻¹ - 2 * ‖d m.1‖ + ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2 := by
            field_simp [ne_of_gt ha]; ring
          linarith [hsq, hid]
        have hsign_norm : ∀ m : ℤ, ‖(-1 : ℂ) ^ m * d m‖ = ‖d m‖ := fun m => by
          rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        have hge2_c : Summable (fun m : {m : ℤ // 2 ≤ |m|} => (-1 : ℂ) ^ m.1 * d m.1) :=
          Summable.of_norm (by simpa [hsign_norm] using hdnorm_sum)
        set S : ℂ := ∑' m : {m : ℤ // 2 ≤ |m|}, (-1 : ℂ) ^ m.1 * d m.1
        have hge2_has : HasSum (fun m : ℤ => if 2 ≤ |m| then (-1 : ℂ) ^ m * d m else 0) S := by
          have hout : ∀ m : ℤ, m ∉ Set.range (Subtype.val : {m : ℤ // 2 ≤ |m|} → ℤ) →
              (if 2 ≤ |m| then (-1 : ℂ) ^ m * d m else 0) = 0 := by
            intro m hm
            by_cases h : 2 ≤ |m|
            · exact absurd ⟨⟨m, h⟩, rfl⟩ hm
            · simp [h]
          rw [← Subtype.val_injective.hasSum_iff hout]
          exact hge2_c.hasSum.congr_fun fun m => by simp [m.2]
        have h1_has : HasSum (fun m : ℤ => if m = 1 then -d 1 else 0) (-d 1) :=
          hasSum_ite_eq 1 (-d 1)
        have hm1_has : HasSum (fun m : ℤ => if m = -1 then -d 1 else 0) (-d 1) :=
          hasSum_ite_eq (-1) (-d 1)
        have hall_has : HasSum (fun m : ℤ => (-1 : ℂ) ^ m * d m) (S + (-d 1) + (-d 1)) := by
          refine ((hge2_has.add h1_has).add hm1_has).congr_fun fun m => ?_
          by_cases hm0 : m = 0
          · subst hm0; simp [hd0]
          · by_cases hm1 : m = 1
            · subst hm1; simp
            · by_cases hmm1 : m = -1
              · subst hmm1; simp [hdm1]
              · have hge2 : 2 ≤ |m| := (abs_ge_two_iff m).mpr (by omega)
                simp [hm1, hmm1, hge2]
        have hS_eq : S + (-d 1) + (-d 1) = 0 :=
          hall_has.unique (hasSum_boundary_cubeFourierCoeff hv j k')
        have h2d1_eq : (2 : ℂ) * d 1 = S := by linear_combination -hS_eq
        have h2norm_le : 2 * ‖d 1‖ ≤ ∑' m : {m : ℤ // 2 ≤ |m|}, ‖d m.1‖ := by
          have h1 : 2 * ‖d 1‖ = ‖S‖ := by
            rw [← h2d1_eq, norm_mul, Complex.norm_ofNat]
          have h2 : ‖S‖ ≤ ∑' m : {m : ℤ // 2 ≤ |m|}, ‖(-1 : ℂ) ^ m.1 * d m.1‖ :=
            norm_tsum_le_tsum_norm (by simpa [hsign_norm] using hdnorm_sum)
          have h3 : (∑' m : {m : ℤ // 2 ≤ |m|}, ‖(-1 : ℂ) ^ m.1 * d m.1‖) =
              ∑' m : {m : ℤ // 2 ≤ |m|}, ‖d m.1‖ := tsum_congr fun m => hsign_norm m.1
          linarith
        set t : ℝ := ‖d 1‖
        have hpt : ∀ m : {m : ℤ // 2 ≤ |m|},
            2 * t * ‖d m.1‖ ≤ t ^ 2 * ((m.1 : ℝ) ^ 2 - 2)⁻¹ + ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2 := by
          intro m
          have ha := ha_pos m
          have hsq : 0 ≤ (t - ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖) ^ 2 / ((m.1 : ℝ) ^ 2 - 2) :=
            div_nonneg (sq_nonneg _) (le_of_lt ha)
          have hid : (t - ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖) ^ 2 / ((m.1 : ℝ) ^ 2 - 2) =
              t ^ 2 * ((m.1 : ℝ) ^ 2 - 2)⁻¹ - 2 * t * ‖d m.1‖ + ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2 := by
            field_simp [ne_of_gt ha]; ring
          linarith [hsq, hid]
        have hsum_le := (hdnorm_sum.mul_left (2 * t)).tsum_le_tsum hpt
          ((hinv_all.1.mul_left (t ^ 2)).add hE_sum)
        rw [tsum_mul_left, (hinv_all.1.mul_left (t ^ 2)).tsum_add hE_sum, tsum_mul_left] at hsum_le
        have hE_ge : 2 * ‖d 1‖ ^ 2 ≤ ∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2 := by
          have h1 : 4 * t ^ 2 ≤ 2 * t * ∑' m : {m : ℤ // 2 ≤ |m|}, ‖d m.1‖ := by
            have := mul_le_mul_of_nonneg_left h2norm_le (by positivity : 0 ≤ 2 * t)
            linarith [show 2 * t * (2 * ‖d 1‖) = 4 * t ^ 2 by simp only [t]; ring]
          have h2 : t ^ 2 * ∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2)⁻¹ ≤ 2 * t ^ 2 := by
            nlinarith [hinv_le, sq_nonneg t]
          simp only [t] at h1 h2 hsum_le
          linarith
        have hsplit : (∑' m : ℤ, ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2) =
            -(2 * ‖d 1‖ ^ 2) + ∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2 := by
          have hr1 : HasSum (fun m : ℤ => if m = 1 then -‖d 1‖ ^ 2 else 0) (-‖d 1‖ ^ 2) :=
            hasSum_ite_eq 1 (-‖d 1‖ ^ 2)
          have hrm1 : HasSum (fun m : ℤ => if m = -1 then -‖d 1‖ ^ 2 else 0) (-‖d 1‖ ^ 2) :=
            hasSum_ite_eq (-1) (-‖d 1‖ ^ 2)
          have hrge2 : HasSum (fun m : ℤ => if 2 ≤ |m| then ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2 else 0)
              (∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2) := by
            have hout : ∀ m : ℤ, m ∉ Set.range (Subtype.val : {m : ℤ // 2 ≤ |m|} → ℤ) →
                (if 2 ≤ |m| then ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2 else 0) = 0 := by
              intro m hm
              by_cases h : 2 ≤ |m|
              · exact absurd ⟨⟨m, h⟩, rfl⟩ hm
              · simp [h]
            rw [← Subtype.val_injective.hasSum_iff hout]
            exact hE_sum.hasSum.congr_fun fun m => by simp [m.2]
          have htot : HasSum (fun m : ℤ => ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2)
              ((-‖d 1‖ ^ 2) + (-‖d 1‖ ^ 2) +
                ∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 2 - 2) * ‖d m.1‖ ^ 2) := by
            refine ((hr1.add hrm1).add hrge2).congr_fun fun m => ?_
            by_cases hm0 : m = 0
            · subst hm0; simp [hd0]
            · by_cases hm1 : m = 1
              · subst hm1; norm_num
              · by_cases hmm1 : m = -1
                · subst hmm1; rw [hdm1]; norm_num
                · have hge2 : 2 ≤ |m| := (abs_ge_two_iff m).mpr (by omega)
                  simp [hm1, hmm1, hge2]
          rw [htot.tsum_eq]; ring
        have hgoal : 0 ≤ ∑' m : ℤ, ((m : ℝ) ^ 2 - 2) * ‖d m‖ ^ 2 := by linarith [hsplit, hE_ge]
        simpa [d] using hgoal
      have htotal_nn : 0 ≤ ∑' k : Fin (n + 1) → ℤ,
          ((k j : ℝ) ^ 2 - 2) * ‖cubeFourierCoeff v k‖ ^ 2 := by
        rw [(tsum_piFinSuccAbove_int j hdiff_sum).2]
        refine tsum_nonneg fun k' => ?_
        simpa [Fin.insertNth_apply_same] using hslice_nn k'
      have hmul : 0 ≤ 4 * Real.pi ^ 2 * ∑' k : Fin (n + 1) → ℤ,
          ((k j : ℝ) ^ 2 - 2) * ‖cubeFourierCoeff v k‖ ^ 2 :=
        mul_nonneg (by positivity) htotal_nn
      have hdiff_eq :
          4 * Real.pi ^ 2 * ∑' k : Fin (n + 1) → ℤ,
            ((k j : ℝ) ^ 2 - 2) * ‖cubeFourierCoeff v k‖ ^ 2 =
          (∫ x, (secondPartial j j u x) ^ 2) - 8 * Real.pi ^ 2 * ∫ x, (partialDeriv j u x) ^ 2 := by
        rw [← tsum_mul_left]
        have h1 : (fun k : Fin (n + 1) → ℤ =>
            4 * Real.pi ^ 2 * (((k j : ℝ) ^ 2 - 2) * ‖cubeFourierCoeff v k‖ ^ 2)) =
            fun k => (4 * Real.pi ^ 2 * (k j : ℝ) ^ 2) * ‖cubeFourierCoeff v k‖ ^ 2 -
              (8 * Real.pi ^ 2) * ‖cubeFourierCoeff v k‖ ^ 2 := funext fun k => by ring
        rw [h1, hdv_sum.summable.tsum_sub (hv_sum.summable.mul_left _), tsum_mul_left,
          hdv_sum.tsum_eq, hv_sum.tsum_eq]
        rfl
      linarith

lemma cubeFourierCoeff_eq_zero_of_abs_eq_2d {w : (Fin 2 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 2) w)
    (heven : ∀ j : Fin 2, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0)
    (k : Fin 2 → ℤ) (habs : |k 0| = |k 1|) :
    cubeFourierCoeff w k = 0 := by
  have hflip : ∀ j : Fin 2, ∀ m : Fin 2 → ℤ,
      cubeFourierCoeff w (Function.update m j (-m j)) = cubeFourierCoeff w m :=
    fun j m => cubeFourierCoeff_even j (heven j) m
  have hto_abs : cubeFourierCoeff w k = cubeFourierCoeff w (fun i => |k i|) := by
    have h0 : cubeFourierCoeff w k = cubeFourierCoeff w (Function.update k 0 |k 0|) := by
      by_cases hk0 : 0 ≤ k 0
      · rw [abs_of_nonneg hk0, Function.update_eq_self]
      · rw [abs_of_neg (lt_of_not_ge hk0), hflip 0 k]
    have h1 : cubeFourierCoeff w (Function.update k 0 |k 0|) =
        cubeFourierCoeff w (Function.update (Function.update k 0 |k 0|) 1 |k 1|) := by
      by_cases hk1 : 0 ≤ k 1
      · rw [abs_of_nonneg hk1]
        have heq : Function.update (Function.update k 0 |k 0|) 1 (k 1) = Function.update k 0 |k 0| := by
          ext i; fin_cases i <;> simp
        rw [heq]
      · have hneg : |k 1| = -(Function.update k 0 |k 0| 1) := by
          simp [abs_of_neg (lt_of_not_ge hk1)]
        rw [hneg, hflip 1 _]
    have heq : Function.update (Function.update k 0 |k 0|) 1 |k 1| = fun i => |k i| := by
      ext i; fin_cases i <;> simp
    rw [h0, h1, heq]
  rw [hto_abs]
  have hs := sum_cubeFourierCoeff_anti hw hanti (fun i => |k i|)
  have hconst : ∀ σ : Equiv.Perm (Fin 2), (fun i => |k i|) ∘ σ = fun i => |k i| := by
    intro σ; ext i
    simp only [Function.comp_apply]
    generalize hσ : σ i = a
    fin_cases i <;> fin_cases a <;> simp [habs]
  have hsum_eq : ∑ σ : Equiv.Perm (Fin 2), cubeFourierCoeff w ((fun i => |k i|) ∘ σ) =
      (Fintype.card (Equiv.Perm (Fin 2)) : ℂ) * cubeFourierCoeff w (fun i => |k i|) := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_eq] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin 2)) : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hs).resolve_left hcard

lemma cubeFourierCoeff_eq_zero_of_abs_eq_3d {w : (Fin 3 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 3) w)
    (heven : ∀ j : Fin 3, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 3), permFun σ w x = 0)
    (k : Fin 3 → ℤ) (h01 : |k 0| = |k 1|) (h12 : |k 1| = |k 2|) :
    cubeFourierCoeff w k = 0 := by
  have hflip : ∀ j : Fin 3, ∀ m : Fin 3 → ℤ,
      cubeFourierCoeff w (Function.update m j (-m j)) = cubeFourierCoeff w m :=
    fun j m => cubeFourierCoeff_even j (heven j) m
  have hstep : ∀ (j : Fin 3) (m : Fin 3 → ℤ),
      cubeFourierCoeff w m = cubeFourierCoeff w (Function.update m j |m j|) := by
    intro j m
    by_cases hmj : 0 ≤ m j
    · rw [abs_of_nonneg hmj, Function.update_eq_self]
    · rw [abs_of_neg (lt_of_not_ge hmj), hflip j m]
  let k₁ := Function.update k 0 |k 0|
  let k₂ := Function.update k₁ 1 |k₁ 1|
  let k₃ := Function.update k₂ 2 |k₂ 2|
  have hk3_eq : k₃ = fun i => |k i| := by
    ext i; fin_cases i <;> simp [k₃, k₂, k₁]
  have hto_abs : cubeFourierCoeff w k = cubeFourierCoeff w (fun i => |k i|) := by
    rw [← hk3_eq, hstep 0 k, hstep 1 k₁, hstep 2 k₂]
  rw [hto_abs]
  have hs := sum_cubeFourierCoeff_anti hw hanti (fun i => |k i|)
  have hconst : ∀ σ : Equiv.Perm (Fin 3), (fun i => |k i|) ∘ σ = fun i => |k i| := by
    intro σ; ext i
    simp only [Function.comp_apply]
    generalize hσ : σ i = a
    fin_cases i <;> fin_cases a <;> simp [h01, h12]
  have hsum_eq : ∑ σ : Equiv.Perm (Fin 3), cubeFourierCoeff w ((fun i => |k i|) ∘ σ) =
      (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) * cubeFourierCoeff w (fun i => |k i|) := by
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum_eq] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hs).resolve_left hcard

lemma tsum_indicator_range_eq {α β : Type*} [DecidableEq β]
    {f : β → ℝ} {g : α → β} (hg : Function.Injective g)
    (hf : Summable (fun a => f (g a)))
    {P : β → Prop} [DecidablePred P]
    (hP : ∀ b, P b ↔ b ∈ Set.range g) :
    Summable (fun b => if P b then f b else 0) ∧
    (∑' b, if P b then f b else 0) = ∑' a, f (g a) := by
  have hhas : HasSum (fun b => if P b then f b else 0) (∑' a, f (g a)) := by
    rw [← hg.hasSum_iff (by intro b hb; have : ¬ P b := fun h => hb ((hP b).mp h); simp [this])]
    have hcomp : ((fun b => if P b then f b else 0) ∘ g) = fun a => f (g a) := by
      ext a
      have : P (g a) := (hP (g a)).mpr ⟨a, rfl⟩
      simp [this]
    rw [hcomp]
    exact hf.hasSum
  exact ⟨hhas.summable, hhas.tsum_eq⟩

def boolSign (b : Bool) : ℤ := if b then 1 else -1

lemma boolSign_injective : Function.Injective boolSign := by
  intro a b h; cases a <;> cases b <;> simp [boolSign] at h ⊢

lemma boolSign_ne_zero (b : Bool) : boolSign b ≠ 0 := by
  cases b <;> decide

lemma boolSign_abs (b : Bool) : |boolSign b| = 1 := by
  cases b <;> decide

lemma boolSign_sq (b : Bool) : (boolSign b : ℝ) ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_pow_four (b : Bool) : (boolSign b : ℝ) ^ 4 = 1 := by
  cases b <;> norm_num [boolSign]

def slice2 (j : Fin 2) (s : Bool) (m : ℤ) : Fin 2 → ℤ :=
  j.insertNth (α := fun _ => ℤ) m (fun _ => boolSign s)

lemma slice2_apply_self (j : Fin 2) (s : Bool) (m : ℤ) : slice2 j s m j = m := by
  simp [slice2]

lemma slice2_apply_other (j : Fin 2) (s : Bool) (m : ℤ) :
    slice2 j s m (j.succAbove 0) = boolSign s := by
  simp [slice2]

lemma sum_pow_four_slice2 (j : Fin 2) (s : Bool) (m : ℤ) :
    (slice2 j s m 0 : ℝ) ^ 4 + (slice2 j s m 1 : ℝ) ^ 4 = (m : ℝ) ^ 4 + 1 := by
  have hsum : (slice2 j s m 0 : ℝ) ^ 4 + (slice2 j s m 1 : ℝ) ^ 4 =
      ∑ i : Fin 2, (slice2 j s m i : ℝ) ^ 4 := by rw [Fin.sum_univ_two]
  rw [hsum, Fin.sum_univ_succAbove _ j, Fin.sum_univ_one, slice2_apply_self, slice2_apply_other,
    boolSign_pow_four]

lemma sum_sq_slice2 (j : Fin 2) (s : Bool) (m : ℤ) :
    (slice2 j s m 0 : ℝ) ^ 2 + (slice2 j s m 1 : ℝ) ^ 2 = (m : ℝ) ^ 2 + 1 := by
  have hsum : (slice2 j s m 0 : ℝ) ^ 2 + (slice2 j s m 1 : ℝ) ^ 2 =
      ∑ i : Fin 2, (slice2 j s m i : ℝ) ^ 2 := by rw [Fin.sum_univ_two]
  rw [hsum, Fin.sum_univ_succAbove _ j, Fin.sum_univ_one, slice2_apply_self, slice2_apply_other,
    boolSign_sq]

lemma slice2_zero_injective : Function.Injective (fun p : Fin 2 × Bool => slice2 p.1 p.2 0) := by
  rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ h
  have hj : j₁ = j₂ := by
    by_contra hne
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
    have hq0 : q = 0 := Subsingleton.elim q 0
    subst hq0
    have hev := congrFun h j₁
    dsimp only at hev
    rw [slice2_apply_self, ← hq, slice2_apply_other] at hev
    exact boolSign_ne_zero s₂ hev.symm
  subst hj
  have hs : s₁ = s₂ := by
    have hev := congrFun h (j₁.succAbove 0)
    dsimp only at hev
    rw [slice2_apply_other, slice2_apply_other] at hev
    exact boolSign_injective hev
  subst hs; rfl

lemma anti2d_vibrating_gap {w : (Fin 2 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 2) w)
    (heven : ∀ j : Fin 2, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0) :
    80 * Real.pi ^ 4 * ∫ x, (w x) ^ 2 ≤
      (∫ x, (secondPartial 0 0 w x) ^ 2) + (∫ x, (secondPartial 1 1 w x) ^ 2) := by
  have hw_sum := hasSum_sq_cubeFourierCoeff hw
  have h00_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 0 0
  have h11_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 1 1
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  let c : (Fin 2 → ℤ) → ℂ := cubeFourierCoeff w
  let W : (Fin 2 → ℤ) → ℝ := fun k => (k 0 : ℝ) ^ 4 + (k 1 : ℝ) ^ 4 - 5
  have hW_sum : Summable (fun k : Fin 2 → ℤ => W k * ‖c k‖ ^ 2) := by
    have h0 : Summable (fun k : Fin 2 → ℤ => (k 0 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h00_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    have h1 : Summable (fun k : Fin 2 → ℤ => (k 1 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h11_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    refine ((h0.add h1).sub (hw_sum.summable.mul_left 5)).congr fun k => by simp only [W]; ring
  have htail_dom : ∀ k : ℕ,
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹ ≤
        (1 / 12 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹ := by
    intro k
    set r : ℝ := (k : ℝ) + 4
    have hr4 : 4 ≤ r := by simp only [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc1 : (((k + 2 : ℕ) + 2 : ℤ) : ℝ) = r := by simp only [r]; push_cast; ring
    have hc2 : (k + 3 : ℝ) * (k + 3 + 1 : ℝ) = (r - 1) * r := by simp only [r]; ring
    rw [hc1, hc2]
    have hden1 : 0 < 12 * ((r - 1) * r) := by nlinarith
    have hden2 : 12 * ((r - 1) * r) ≤ r ^ 4 - 4 := by
      have hs : 0 ≤ r - 4 := by linarith
      have hid : r ^ 4 - 4 - 12 * ((r - 1) * r) =
          (r - 4) ^ 4 + 16 * (r - 4) ^ 3 + 84 * (r - 4) ^ 2 + 172 * (r - 4) + 108 := by ring
      nlinarith [sq_nonneg (r - 4), pow_nonneg hs 3, pow_nonneg hs 4]
    have hinv := inv_anti₀ hden1 hden2
    have hmul : (12 * ((r - 1) * r))⁻¹ = (1 / 12 : ℝ) * ((r - 1) * r)⁻¹ := by
      field_simp [ne_of_gt hden1]
    linarith
  have htail_base : HasSum (fun k : ℕ => (1 / 12 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹)
      ((1 / 12 : ℝ) * (3 : ℝ)⁻¹) := by
    simpa using (hasSum_inv_mul_succ 3 (by norm_num)).mul_left (1 / 12 : ℝ)
  have htail_sum : Summable (fun k : ℕ => ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => by
      have hr : (4 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k + 2) + 2)
      have hr4 := pow4_ge_of_ge (by norm_num : (0 : ℝ) ≤ 4) hr
      exact le_of_lt (inv_pos.mpr (by linarith))) htail_dom htail_base.summable
  have htail_le : ∑' k : ℕ, ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹ ≤ (1 / 12 : ℝ) * (3 : ℝ)⁻¹ := by
    rw [← htail_base.tsum_eq]
    exact htail_sum.tsum_le_tsum htail_dom htail_base.summable
  have hnat_info := tsum_nat_shift2 (f := fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹) htail_sum
  have hinv_all := summable_abs_ge_two_of_even
    (f := fun m : ℤ => ((m : ℝ) ^ 4 - 4)⁻¹) (fun m => by push_cast; ring) hnat_info.1
  have hinv_bound : (4 : ℝ) * (∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 4 - 4)⁻¹) ≤ 1 := by
    rw [hinv_all.2, hnat_info.2]
    have h0 : ((((0 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹ = 1 / 12 := by norm_num
    have h1 : ((((1 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 4)⁻¹ = 1 / 77 := by norm_num
    rw [h0, h1]
    linarith [htail_le]
  have hslice_bound : ∀ (j : Fin 2) (s : Bool),
      4 * ‖c (slice2 j s 0)‖ ^ 2 ≤
        ∑' m : {m : ℤ // 2 ≤ |m|}, W (slice2 j s m.1) * ‖c (slice2 j s m.1)‖ ^ 2 := by
    intro j s
    have hslice_inj : Function.Injective (fun m : {m : ℤ // 2 ≤ |m|} => slice2 j s m.1) := by
      intro m₁ m₂ heq
      have h := congrFun heq j
      dsimp only at h
      rw [slice2_apply_self, slice2_apply_self] at h
      exact Subtype.ext h
    have hW_eq : ∀ m : ℤ, W (slice2 j s m) = (m : ℝ) ^ 4 - 4 := fun m => by
      simp only [W]
      linarith [sum_pow_four_slice2 j s m]
    have hE_sum : Summable (fun m : {m : ℤ // 2 ≤ |m|} =>
        ((m.1 : ℝ) ^ 4 - 4) * ‖c (slice2 j s m.1)‖ ^ 2) := by
      have := hW_sum.comp_injective hslice_inj
      simpa [Function.comp_def, hW_eq] using this
    have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => 2 ≤ |m|)
      (c := fun m => c (slice2 j s m))
      (a := fun m => (m : ℝ) ^ 4 - 4)
      (C := 4) (by norm_num) (by norm_num)
      (hasSum_boundary_cubeFourierCoeff hw j (fun _ => boolSign s))
      (fun m hm hnot => by
        have hm' : ¬ (2 ≤ m ∨ m ≤ -2) := fun h => hnot ((abs_ge_two_iff m).mpr h)
        have hm1 : |m| = 1 := (abs_eq_one_iff m).mpr (by omega)
        apply cubeFourierCoeff_eq_zero_of_abs_eq_2d hw heven hanti
        have h01 : ∀ i : Fin 2, |slice2 j s m i| = 1 := by
          intro i
          by_cases hi : i = j
          · subst hi; rw [slice2_apply_self, hm1]
          · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
            have hq0 : q = 0 := Subsingleton.elim q 0
            subst hq0
            rw [slice2_apply_other, boolSign_abs]
        rw [h01 0, h01 1])
      (fun m => by
        have hm2 : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast m.2
        have hsq : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
        nlinarith)
      hinv_all.1 hinv_bound hE_sum
    simpa [hW_eq] using hbd
  let Pslice : Fin 2 → Bool → (Fin 2 → ℤ) → Prop := fun j s k =>
    2 ≤ |k j| ∧ k (j.succAbove 0) = boolSign s
  have hslice_ind : ∀ (j : Fin 2) (s : Bool),
      Summable (fun k : Fin 2 → ℤ => if Pslice j s k then W k * ‖c k‖ ^ 2 else 0) ∧
      4 * ‖c (slice2 j s 0)‖ ^ 2 ≤
        ∑' k : Fin 2 → ℤ, if Pslice j s k then W k * ‖c k‖ ^ 2 else 0 := by
    intro j s
    let g : {m : ℤ // 2 ≤ |m|} → (Fin 2 → ℤ) := fun m => slice2 j s m.1
    have hg : Function.Injective g := by
      intro m₁ m₂ heq
      have h := congrFun heq j
      simp only [g, slice2_apply_self] at h
      exact Subtype.ext h
    have hrange : ∀ k : Fin 2 → ℤ, Pslice j s k ↔ k ∈ Set.range g := by
      intro k
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨k j, h1⟩, ?_⟩
        ext i
        by_cases hi : i = j
        · subst hi; simp [g, slice2_apply_self]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          have hq0 : q = 0 := Subsingleton.elim q 0
          subst hq0
          simp [g, slice2_apply_other, h2]
      · rintro ⟨m, rfl⟩
        exact ⟨by simp [g, slice2_apply_self, m.2], by simp [g, slice2_apply_other]⟩
    have hind := tsum_indicator_range_eq (f := fun k => W k * ‖c k‖ ^ 2) hg
      (hW_sum.comp_injective hg) hrange
    exact ⟨hind.1, by rw [hind.2]; exact hslice_bound j s⟩
  let Bbad : (Fin 2 → ℤ) → Prop := fun k =>
    (k 0 = 0 ∧ |k 1| = 1) ∨ (|k 0| = 1 ∧ k 1 = 0)
  have hBbad_sum :
      Summable (fun k : Fin 2 → ℤ => if Bbad k then W k * ‖c k‖ ^ 2 else 0) ∧
      (∑' k : Fin 2 → ℤ, if Bbad k then W k * ‖c k‖ ^ 2 else 0) =
        -(4 * ‖c (slice2 0 true 0)‖ ^ 2 + 4 * ‖c (slice2 0 false 0)‖ ^ 2 +
          4 * ‖c (slice2 1 true 0)‖ ^ 2 + 4 * ‖c (slice2 1 false 0)‖ ^ 2) := by
    let fB : Fin 2 × Bool → (Fin 2 → ℤ) := fun p => slice2 p.1 p.2 0
    let S : Finset (Fin 2 → ℤ) := Finset.univ.image fB
    have hmem : ∀ k : Fin 2 → ℤ, Bbad k ↔ k ∈ S := by
      intro k
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · rcases (abs_eq_one_iff (k 1)).mp h1 with h1' | h1'
          · refine ⟨(0, true), ?_⟩
            ext i; fin_cases i
            · exact h0.symm
            · exact h1'.symm
          · refine ⟨(0, false), ?_⟩
            ext i; fin_cases i
            · exact h0.symm
            · exact h1'.symm
        · rcases (abs_eq_one_iff (k 0)).mp h0 with h0' | h0'
          · refine ⟨(1, true), ?_⟩
            ext i; fin_cases i
            · exact h0'.symm
            · exact h1.symm
          · refine ⟨(1, false), ?_⟩
            ext i; fin_cases i
            · exact h0'.symm
            · exact h1.symm
      · rintro ⟨⟨j, s⟩, rfl⟩
        simp only [Bbad, fB]
        match j with
        | 0 =>
            left
            exact ⟨slice2_apply_self 0 s 0, by rw [show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl, slice2_apply_other, boolSign_abs]⟩
        | 1 =>
            right
            exact ⟨by rw [show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl, slice2_apply_other, boolSign_abs], slice2_apply_self 1 s 0⟩
    refine ⟨summable_of_ne_finset_zero (s := S) (fun k hk => by simp [(hmem k).not.mpr hk]), ?_⟩
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [(hmem k).not.mpr hk]),
      Finset.sum_image (fun a _ b _ h => slice2_zero_injective h)]
    have hterm : ∀ p : Fin 2 × Bool,
        (if Bbad (fB p) then W (fB p) * ‖c (fB p)‖ ^ 2 else 0) =
          -(4 : ℝ) * ‖c (slice2 p.1 p.2 0)‖ ^ 2 := by
      rintro ⟨j, s⟩
      have hB : Bbad (fB (j, s)) := (hmem _).mpr (Finset.mem_image_of_mem fB (Finset.mem_univ _))
      simp only [hB, ↓reduceIte]
      have hWval : W (fB (j, s)) = -4 := by
        have h0 := sum_pow_four_slice2 j s 0
        norm_num at h0
        simp only [W, fB]
        linarith
      rw [hWval]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
    ring
  let g_lhs : (Fin 2 → ℤ) → ℝ := fun k =>
    (if Pslice 0 true k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 0 false k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 1 true k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 1 false k then W k * ‖c k‖ ^ 2 else 0) +
    (if Bbad k then W k * ‖c k‖ ^ 2 else 0)
  have hg_sum : Summable g_lhs :=
    ((((hslice_ind 0 true).1.add (hslice_ind 0 false).1).add (hslice_ind 1 true).1).add
      (hslice_ind 1 false).1).add hBbad_sum.1
  have hg_le : ∀ k : Fin 2 → ℤ, g_lhs k ≤ W k * ‖c k‖ ^ 2 := by
    intro k
    by_cases hB : Bbad k
    · have hnot : ∀ j s, ¬ Pslice j s k := by
        intro j s ⟨h1, _⟩
        have h1' := (abs_ge_two_iff (k j)).mp h1
        rcases hB with ⟨h0, h1b⟩ | ⟨h0b, h1⟩
        · have h1b' := (abs_eq_one_iff (k 1)).mp h1b
          match j with | 0 => omega | 1 => omega
        · have h0b' := (abs_eq_one_iff (k 0)).mp h0b
          match j with | 0 => omega | 1 => omega
      simp [g_lhs, hB, hnot 0 true, hnot 0 false, hnot 1 true, hnot 1 false]
    · by_cases h02 : 2 ≤ |k 0|
      · have hW_nn : 0 ≤ W k * ‖c k‖ ^ 2 := by
          have hk0 : (2 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast h02
          have hsq : (4 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by nlinarith [sq_abs (k 0 : ℝ)]
          have hW0 : 0 ≤ W k := by simp only [W]; nlinarith [pow_nonneg (sq_nonneg (k 1 : ℝ)) 2]
          exact mul_nonneg hW0 (sq_nonneg _)
        have h02' := (abs_ge_two_iff (k 0)).mp h02
        have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
        have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
        by_cases hk1 : k 1 = 1
        · have h0t : Pslice 0 true k := ⟨h02, by simpa [boolSign] using hk1⟩
          have h0f : ¬ Pslice 0 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
          simp [g_lhs, hB, h0t, h0f, h1t, h1f]
        · by_cases hk1' : k 1 = -1
          · have h0t : ¬ Pslice 0 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
            have h0f : Pslice 0 false k := ⟨h02, by simpa [boolSign] using hk1'⟩
            simp [g_lhs, hB, h0t, h0f, h1t, h1f]
          · have h0t : ¬ Pslice 0 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk1 h2
            have h0f : ¬ Pslice 0 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk1' h2
            simp [g_lhs, hB, h0t, h0f, h1t, h1f, hW_nn]
      · by_cases h12 : 2 ≤ |k 1|
        · have hW_nn : 0 ≤ W k * ‖c k‖ ^ 2 := by
            have hk1 : (2 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast h12
            have hsq : (4 : ℝ) ≤ (k 1 : ℝ) ^ 2 := by nlinarith [sq_abs (k 1 : ℝ)]
            have hW0 : 0 ≤ W k := by simp only [W]; nlinarith [pow_nonneg (sq_nonneg (k 0 : ℝ)) 2]
            exact mul_nonneg hW0 (sq_nonneg _)
          have h0t : ¬ Pslice 0 true k := by rintro ⟨h1, _⟩; exact h02 h1
          have h0f : ¬ Pslice 0 false k := by rintro ⟨h1, _⟩; exact h02 h1
          by_cases hk0 : k 0 = 1
          · have h1t : Pslice 1 true k := ⟨h12, by simpa [boolSign] using hk0⟩
            have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
            simp [g_lhs, hB, h0t, h0f, h1t, h1f]
          · by_cases hk0' : k 0 = -1
            · have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
              have h1f : Pslice 1 false k := ⟨h12, by simpa [boolSign] using hk0'⟩
              simp [g_lhs, hB, h0t, h0f, h1t, h1f]
            · have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk0 h2
              have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk0' h2
              simp [g_lhs, hB, h0t, h0f, h1t, h1f, hW_nn]
        · have h0t : ¬ Pslice 0 true k := by rintro ⟨h1, _⟩; exact h02 h1
          have h0f : ¬ Pslice 0 false k := by rintro ⟨h1, _⟩; exact h02 h1
          have h1t : ¬ Pslice 1 true k := by rintro ⟨h1, _⟩; exact h12 h1
          have h1f : ¬ Pslice 1 false k := by rintro ⟨h1, _⟩; exact h12 h1
          have h0le := (abs_le_one_iff (k 0)).mp (by have := (abs_ge_two_iff (k 0)).not.mp h02; omega)
          have h1le := (abs_le_one_iff (k 1)).mp (by have := (abs_ge_two_iff (k 1)).not.mp h12; omega)
          have habs : |k 0| = |k 1| := by
            simp only [Bbad, abs_eq_one_iff, not_or, not_and] at hB
            rcases (by omega : k 0 = -1 ∨ k 0 = 0 ∨ k 0 = 1) with h0 | h0 | h0 <;>
              rcases (by omega : k 1 = -1 ∨ k 1 = 0 ∨ k 1 = 1) with h1 | h1 | h1 <;>
              simp [h0, h1] at hB ⊢
          have hc0 : c k = 0 := cubeFourierCoeff_eq_zero_of_abs_eq_2d hw heven hanti k habs
          simp [g_lhs, hB, h0t, h0f, h1t, h1f, hc0]
  have htsum_ge : 0 ≤ ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 := by
    have h1 := hg_sum.tsum_le_tsum hg_le hW_sum
    have hg_val : ∑' k : Fin 2 → ℤ, g_lhs k =
        (∑' k, if Pslice 0 true k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 0 false k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 1 true k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 1 false k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Bbad k then W k * ‖c k‖ ^ 2 else 0) := by
      have s0t := (hslice_ind 0 true).1
      have s0f := (hslice_ind 0 false).1
      have s1t := (hslice_ind 1 true).1
      have s1f := (hslice_ind 1 false).1
      have sb := hBbad_sum.1
      simp only [g_lhs]
      rw [(((s0t.add s0f).add s1t).add s1f).tsum_add sb,
        ((s0t.add s0f).add s1t).tsum_add s1f,
        (s0t.add s0f).tsum_add s1t, s0t.tsum_add s0f]
    have h0_le : 0 ≤ ∑' k : Fin 2 → ℤ, g_lhs k := by
      rw [hg_val, hBbad_sum.2]
      linarith [(hslice_ind 0 true).2, (hslice_ind 0 false).2,
        (hslice_ind 1 true).2, (hslice_ind 1 false).2]
    linarith
  have hmul : 0 ≤ 16 * Real.pi ^ 4 * ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 :=
    mul_nonneg (by positivity) htsum_ge
  have hdiff_eq : 16 * Real.pi ^ 4 * ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 =
      ((∫ x, (secondPartial 0 0 w x) ^ 2) + (∫ x, (secondPartial 1 1 w x) ^ 2)) -
        80 * Real.pi ^ 4 * ∫ x, (w x) ^ 2 := by
    rw [← tsum_mul_left]
    have h1 : (fun k : Fin 2 → ℤ => 16 * Real.pi ^ 4 * (W k * ‖c k‖ ^ 2)) =
        fun k =>
          ((16 * Real.pi ^ 4 * (k 0 : ℝ) ^ 2 * (k 0 : ℝ) ^ 2) * ‖c k‖ ^ 2 +
           (16 * Real.pi ^ 4 * (k 1 : ℝ) ^ 2 * (k 1 : ℝ) ^ 2) * ‖c k‖ ^ 2) -
          (80 * Real.pi ^ 4) * ‖c k‖ ^ 2 := funext fun k => by simp only [W]; ring
    rw [h1, (h00_sum.summable.add h11_sum.summable).tsum_sub (hw_sum.summable.mul_left _),
      h00_sum.summable.tsum_add h11_sum.summable, tsum_mul_left,
      h00_sum.tsum_eq, h11_sum.tsum_eq, hw_sum.tsum_eq]
  linarith

lemma anti2d_buckling_gap {w : (Fin 2 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 2) w)
    (heven : ∀ j : Fin 2, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 2), permFun σ w x = 0) :
    10 * Real.pi ^ 2 * ((∫ x, (partialDeriv 0 w x) ^ 2) + (∫ x, (partialDeriv 1 w x) ^ 2)) ≤
      (∫ x, (secondPartial 0 0 w x) ^ 2) + (∫ x, (secondPartial 1 1 w x) ^ 2) := by
  have h0_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hw 0
  have h1_sum := hasSum_sq_cubeFourierCoeff_partialDeriv hw 1
  have h00_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 0 0
  have h11_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 1 1
  have hpi2 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  let c : (Fin 2 → ℤ) → ℂ := cubeFourierCoeff w
  let W : (Fin 2 → ℤ) → ℝ := fun k =>
    (k 0 : ℝ) ^ 4 + (k 1 : ℝ) ^ 4 - (5 / 2 : ℝ) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)
  have hW_sum : Summable (fun k : Fin 2 → ℤ => W k * ‖c k‖ ^ 2) := by
    have s00 : Summable (fun k : Fin 2 → ℤ => (k 0 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h00_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    have s11 : Summable (fun k : Fin 2 → ℤ => (k 1 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h11_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    have s0 : Summable (fun k : Fin 2 → ℤ => (k 0 : ℝ) ^ 2 * ‖c k‖ ^ 2) := by
      have := h0_sum.summable.mul_left (4 * Real.pi ^ 2)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi2]
    have s1 : Summable (fun k : Fin 2 → ℤ => (k 1 : ℝ) ^ 2 * ‖c k‖ ^ 2) := by
      have := h1_sum.summable.mul_left (4 * Real.pi ^ 2)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi2]
    refine ((s00.add s11).sub ((s0.add s1).mul_left (5 / 2 : ℝ))).congr fun k => by
      simp only [W]; ring
  have htail_dom : ∀ k : ℕ,
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * (((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹ ≤
        (1 / 17 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹ := by
    intro k
    set r : ℝ := (k : ℝ) + 4
    have hr4 : 4 ≤ r := by simp only [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc1 : (((k + 2 : ℕ) + 2 : ℤ) : ℝ) = r := by simp only [r]; push_cast; ring
    have hc2 : (k + 3 : ℝ) * (k + 3 + 1 : ℝ) = (r - 1) * r := by simp only [r]; ring
    rw [hc1, hc2]
    have hden1 : 0 < 17 * ((r - 1) * r) := by nlinarith
    have hden2 : 17 * ((r - 1) * r) ≤ r ^ 4 - (5 / 2 : ℝ) * r ^ 2 - 3 / 2 := by
      have hs : 0 ≤ r - 4 := by linarith
      have hid : 2 * (r ^ 4 - (5 / 2 : ℝ) * r ^ 2 - 3 / 2 - 17 * ((r - 1) * r)) =
          2 * (r - 4) ^ 4 + 32 * (r - 4) ^ 3 + 153 * (r - 4) ^ 2 + 234 * (r - 4) + 21 := by ring
      nlinarith [sq_nonneg (r - 4), pow_nonneg hs 3, pow_nonneg hs 4]
    have hinv := inv_anti₀ hden1 hden2
    have hmul : (17 * ((r - 1) * r))⁻¹ = (1 / 17 : ℝ) * ((r - 1) * r)⁻¹ := by
      field_simp [ne_of_gt hden1]
    linarith
  have htail_base : HasSum (fun k : ℕ => (1 / 17 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹)
      ((1 / 17 : ℝ) * (3 : ℝ)⁻¹) := by
    simpa using (hasSum_inv_mul_succ 3 (by norm_num)).mul_left (1 / 17 : ℝ)
  have htail_sum : Summable (fun k : ℕ =>
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * (((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => by
      have hr : (4 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k + 2) + 2)
      have hsq : (16 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 2 := by nlinarith
      exact le_of_lt (inv_pos.mpr (by nlinarith))) htail_dom htail_base.summable
  have htail_le : ∑' k : ℕ,
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * (((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹ ≤
      (1 / 17 : ℝ) * (3 : ℝ)⁻¹ := by
    rw [← htail_base.tsum_eq]
    exact htail_sum.tsum_le_tsum htail_dom htail_base.summable
  have hnat_info := tsum_nat_shift2
    (f := fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * ((k + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹)
    htail_sum
  have hinv_all := summable_abs_ge_two_of_even
    (f := fun m : ℤ => ((m : ℝ) ^ 4 - (5 / 2 : ℝ) * (m : ℝ) ^ 2 - 3 / 2)⁻¹)
    (fun m => by push_cast; ring) hnat_info.1
  have hinv_bound :
      (3 / 2 : ℝ) * (∑' m : {m : ℤ // 2 ≤ |m|},
        ((m.1 : ℝ) ^ 4 - (5 / 2 : ℝ) * (m.1 : ℝ) ^ 2 - 3 / 2)⁻¹) ≤ 1 := by
    rw [hinv_all.2, hnat_info.2]
    have h0 : ((((0 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * (((0 : ℕ) + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹ = 2 / 9 := by norm_num
    have h1 : ((((1 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - (5 / 2 : ℝ) * (((1 : ℕ) + 2 : ℤ) : ℝ) ^ 2 - 3 / 2)⁻¹ = 1 / 57 := by norm_num
    rw [h0, h1]
    linarith [htail_le]
  have hslice_bound : ∀ (j : Fin 2) (s : Bool),
      (3 / 2 : ℝ) * ‖c (slice2 j s 0)‖ ^ 2 ≤
        ∑' m : {m : ℤ // 2 ≤ |m|}, W (slice2 j s m.1) * ‖c (slice2 j s m.1)‖ ^ 2 := by
    intro j s
    have hslice_inj : Function.Injective (fun m : {m : ℤ // 2 ≤ |m|} => slice2 j s m.1) := by
      intro m₁ m₂ heq
      have h := congrFun heq j
      dsimp only at h
      rw [slice2_apply_self, slice2_apply_self] at h
      exact Subtype.ext h
    have hW_eq : ∀ m : ℤ,
        W (slice2 j s m) = (m : ℝ) ^ 4 - (5 / 2 : ℝ) * (m : ℝ) ^ 2 - 3 / 2 := fun m => by
      simp only [W]
      linarith [sum_pow_four_slice2 j s m, sum_sq_slice2 j s m]
    have hE_sum : Summable (fun m : {m : ℤ // 2 ≤ |m|} =>
        ((m.1 : ℝ) ^ 4 - (5 / 2 : ℝ) * (m.1 : ℝ) ^ 2 - 3 / 2) *
          ‖c (slice2 j s m.1)‖ ^ 2) := by
      have := hW_sum.comp_injective hslice_inj
      simpa [Function.comp_def, hW_eq] using this
    have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => 2 ≤ |m|)
      (c := fun m => c (slice2 j s m))
      (a := fun m => (m : ℝ) ^ 4 - (5 / 2 : ℝ) * (m : ℝ) ^ 2 - 3 / 2)
      (C := 3 / 2) (by norm_num) (by norm_num)
      (hasSum_boundary_cubeFourierCoeff hw j (fun _ => boolSign s))
      (fun m hm hnot => by
        have hm' : ¬ (2 ≤ m ∨ m ≤ -2) := fun h => hnot ((abs_ge_two_iff m).mpr h)
        have hm1 : |m| = 1 := (abs_eq_one_iff m).mpr (by omega)
        apply cubeFourierCoeff_eq_zero_of_abs_eq_2d hw heven hanti
        have h01 : ∀ i : Fin 2, |slice2 j s m i| = 1 := by
          intro i
          by_cases hi : i = j
          · subst hi; rw [slice2_apply_self, hm1]
          · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
            have hq0 : q = 0 := Subsingleton.elim q 0
            subst hq0
            rw [slice2_apply_other, boolSign_abs]
        rw [h01 0, h01 1])
      (fun m => by
        have hm2 : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast m.2
        have hsq : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
        nlinarith)
      hinv_all.1 hinv_bound hE_sum
    simpa [hW_eq] using hbd
  let Pslice : Fin 2 → Bool → (Fin 2 → ℤ) → Prop := fun j s k =>
    2 ≤ |k j| ∧ k (j.succAbove 0) = boolSign s
  have hslice_ind : ∀ (j : Fin 2) (s : Bool),
      Summable (fun k : Fin 2 → ℤ => if Pslice j s k then W k * ‖c k‖ ^ 2 else 0) ∧
      (3 / 2 : ℝ) * ‖c (slice2 j s 0)‖ ^ 2 ≤
        ∑' k : Fin 2 → ℤ, if Pslice j s k then W k * ‖c k‖ ^ 2 else 0 := by
    intro j s
    let g : {m : ℤ // 2 ≤ |m|} → (Fin 2 → ℤ) := fun m => slice2 j s m.1
    have hg : Function.Injective g := by
      intro m₁ m₂ heq
      have h := congrFun heq j
      simp only [g, slice2_apply_self] at h
      exact Subtype.ext h
    have hrange : ∀ k : Fin 2 → ℤ, Pslice j s k ↔ k ∈ Set.range g := by
      intro k
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨k j, h1⟩, ?_⟩
        ext i
        by_cases hi : i = j
        · subst hi; simp [g, slice2_apply_self]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          have hq0 : q = 0 := Subsingleton.elim q 0
          subst hq0
          simp [g, slice2_apply_other, h2]
      · rintro ⟨m, rfl⟩
        exact ⟨by simp [g, slice2_apply_self, m.2], by simp [g, slice2_apply_other]⟩
    have hind := tsum_indicator_range_eq (f := fun k => W k * ‖c k‖ ^ 2) hg
      (hW_sum.comp_injective hg) hrange
    exact ⟨hind.1, by rw [hind.2]; exact hslice_bound j s⟩
  let Bbad : (Fin 2 → ℤ) → Prop := fun k =>
    (k 0 = 0 ∧ |k 1| = 1) ∨ (|k 0| = 1 ∧ k 1 = 0)
  have hBbad_sum :
      Summable (fun k : Fin 2 → ℤ => if Bbad k then W k * ‖c k‖ ^ 2 else 0) ∧
      (∑' k : Fin 2 → ℤ, if Bbad k then W k * ‖c k‖ ^ 2 else 0) =
        -((3 / 2 : ℝ) * ‖c (slice2 0 true 0)‖ ^ 2 + (3 / 2 : ℝ) * ‖c (slice2 0 false 0)‖ ^ 2 +
          (3 / 2 : ℝ) * ‖c (slice2 1 true 0)‖ ^ 2 + (3 / 2 : ℝ) * ‖c (slice2 1 false 0)‖ ^ 2) := by
    let fB : Fin 2 × Bool → (Fin 2 → ℤ) := fun p => slice2 p.1 p.2 0
    let S : Finset (Fin 2 → ℤ) := Finset.univ.image fB
    have hmem : ∀ k : Fin 2 → ℤ, Bbad k ↔ k ∈ S := by
      intro k
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · rcases (abs_eq_one_iff (k 1)).mp h1 with h1' | h1'
          · refine ⟨(0, true), ?_⟩
            ext i; fin_cases i
            · exact h0.symm
            · exact h1'.symm
          · refine ⟨(0, false), ?_⟩
            ext i; fin_cases i
            · exact h0.symm
            · exact h1'.symm
        · rcases (abs_eq_one_iff (k 0)).mp h0 with h0' | h0'
          · refine ⟨(1, true), ?_⟩
            ext i; fin_cases i
            · exact h0'.symm
            · exact h1.symm
          · refine ⟨(1, false), ?_⟩
            ext i; fin_cases i
            · exact h0'.symm
            · exact h1.symm
      · rintro ⟨⟨j, s⟩, rfl⟩
        simp only [Bbad, fB]
        match j with
        | 0 =>
            left
            exact ⟨slice2_apply_self 0 s 0, by rw [show (1 : Fin 2) = (0 : Fin 2).succAbove 0 from rfl, slice2_apply_other, boolSign_abs]⟩
        | 1 =>
            right
            exact ⟨by rw [show (0 : Fin 2) = (1 : Fin 2).succAbove 0 from rfl, slice2_apply_other, boolSign_abs], slice2_apply_self 1 s 0⟩
    refine ⟨summable_of_ne_finset_zero (s := S) (fun k hk => by simp [(hmem k).not.mpr hk]), ?_⟩
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [(hmem k).not.mpr hk]),
      Finset.sum_image (fun a _ b _ h => slice2_zero_injective h)]
    have hterm : ∀ p : Fin 2 × Bool,
        (if Bbad (fB p) then W (fB p) * ‖c (fB p)‖ ^ 2 else 0) =
          -(3 / 2 : ℝ) * ‖c (slice2 p.1 p.2 0)‖ ^ 2 := by
      rintro ⟨j, s⟩
      have hB : Bbad (fB (j, s)) := (hmem _).mpr (Finset.mem_image_of_mem fB (Finset.mem_univ _))
      simp only [hB, ↓reduceIte]
      have hWval : W (fB (j, s)) = -(3 / 2 : ℝ) := by
        have h0 := sum_pow_four_slice2 j s 0
        have h1 := sum_sq_slice2 j s 0
        norm_num at h0 h1
        simp only [W, fB]
        linarith
      rw [hWval]
    rw [Finset.sum_congr rfl fun p _ => hterm p]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
    ring
  have hW_nn_of_ge2 : ∀ m n : ℤ, 2 ≤ |m| → 0 ≤ (m : ℝ) ^ 4 + (n : ℝ) ^ 4 - (5 / 2 : ℝ) * ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
    intro m n hm
    have hm2 : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    have hmsq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ)]
    have hn_ge : -(3 / 2 : ℝ) ≤ (n : ℝ) ^ 4 - (5 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      by_cases hn0 : n = 0
      · subst hn0; norm_num
      · by_cases hn1 : |n| = 1
        · have hnsq : (n : ℝ) ^ 2 = 1 := by
            have : |(n : ℝ)| = 1 := by exact_mod_cast hn1
            nlinarith [sq_abs (n : ℝ)]
          nlinarith
        · have hn2' : 2 ≤ |n| := by
            have h1 := (abs_eq_one_iff n).not.mp hn1
            exact (abs_ge_two_iff n).mpr (by omega)
          have hn2 : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn2'
          have hnsq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
          nlinarith
    nlinarith
  let g_lhs : (Fin 2 → ℤ) → ℝ := fun k =>
    (if Pslice 0 true k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 0 false k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 1 true k then W k * ‖c k‖ ^ 2 else 0) +
    (if Pslice 1 false k then W k * ‖c k‖ ^ 2 else 0) +
    (if Bbad k then W k * ‖c k‖ ^ 2 else 0)
  have hg_sum : Summable g_lhs :=
    ((((hslice_ind 0 true).1.add (hslice_ind 0 false).1).add (hslice_ind 1 true).1).add
      (hslice_ind 1 false).1).add hBbad_sum.1
  have hg_le : ∀ k : Fin 2 → ℤ, g_lhs k ≤ W k * ‖c k‖ ^ 2 := by
    intro k
    by_cases hB : Bbad k
    · have hnot : ∀ j s, ¬ Pslice j s k := by
        intro j s ⟨h1, _⟩
        have h1' := (abs_ge_two_iff (k j)).mp h1
        rcases hB with ⟨h0, h1b⟩ | ⟨h0b, h1⟩
        · have h1b' := (abs_eq_one_iff (k 1)).mp h1b
          match j with | 0 => omega | 1 => omega
        · have h0b' := (abs_eq_one_iff (k 0)).mp h0b
          match j with | 0 => omega | 1 => omega
      simp [g_lhs, hB, hnot 0 true, hnot 0 false, hnot 1 true, hnot 1 false]
    · by_cases h02 : 2 ≤ |k 0|
      · have hW_nn : 0 ≤ W k * ‖c k‖ ^ 2 :=
          mul_nonneg (hW_nn_of_ge2 (k 0) (k 1) h02) (sq_nonneg _)
        have h02' := (abs_ge_two_iff (k 0)).mp h02
        have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
        have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
        by_cases hk1 : k 1 = 1
        · have h0t : Pslice 0 true k := ⟨h02, by simpa [boolSign] using hk1⟩
          have h0f : ¬ Pslice 0 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
          simp [g_lhs, hB, h0t, h0f, h1t, h1f]
        · by_cases hk1' : k 1 = -1
          · have h0t : ¬ Pslice 0 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
            have h0f : Pslice 0 false k := ⟨h02, by simpa [boolSign] using hk1'⟩
            simp [g_lhs, hB, h0t, h0f, h1t, h1f]
          · have h0t : ¬ Pslice 0 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk1 h2
            have h0f : ¬ Pslice 0 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk1' h2
            simp [g_lhs, hB, h0t, h0f, h1t, h1f, hW_nn]
      · by_cases h12 : 2 ≤ |k 1|
        · have hW_nn : 0 ≤ W k * ‖c k‖ ^ 2 := by
            have h1 := hW_nn_of_ge2 (k 1) (k 0) h12
            have hW0 : 0 ≤ W k := by simp only [W]; linarith
            exact mul_nonneg hW0 (sq_nonneg _)
          have h0t : ¬ Pslice 0 true k := by rintro ⟨h1, _⟩; exact h02 h1
          have h0f : ¬ Pslice 0 false k := by rintro ⟨h1, _⟩; exact h02 h1
          by_cases hk0 : k 0 = 1
          · have h1t : Pslice 1 true k := ⟨h12, by simpa [boolSign] using hk0⟩
            have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
            simp [g_lhs, hB, h0t, h0f, h1t, h1f]
          · by_cases hk0' : k 0 = -1
            · have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; omega
              have h1f : Pslice 1 false k := ⟨h12, by simpa [boolSign] using hk0'⟩
              simp [g_lhs, hB, h0t, h0f, h1t, h1f]
            · have h1t : ¬ Pslice 1 true k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk0 h2
              have h1f : ¬ Pslice 1 false k := by rintro ⟨_, h2⟩; simp [boolSign] at h2; exact hk0' h2
              simp [g_lhs, hB, h0t, h0f, h1t, h1f, hW_nn]
        · have h0t : ¬ Pslice 0 true k := by rintro ⟨h1, _⟩; exact h02 h1
          have h0f : ¬ Pslice 0 false k := by rintro ⟨h1, _⟩; exact h02 h1
          have h1t : ¬ Pslice 1 true k := by rintro ⟨h1, _⟩; exact h12 h1
          have h1f : ¬ Pslice 1 false k := by rintro ⟨h1, _⟩; exact h12 h1
          have h0le := (abs_le_one_iff (k 0)).mp (by have := (abs_ge_two_iff (k 0)).not.mp h02; omega)
          have h1le := (abs_le_one_iff (k 1)).mp (by have := (abs_ge_two_iff (k 1)).not.mp h12; omega)
          have habs : |k 0| = |k 1| := by
            simp only [Bbad, abs_eq_one_iff, not_or, not_and] at hB
            rcases (by omega : k 0 = -1 ∨ k 0 = 0 ∨ k 0 = 1) with h0 | h0 | h0 <;>
              rcases (by omega : k 1 = -1 ∨ k 1 = 0 ∨ k 1 = 1) with h1 | h1 | h1 <;>
              simp [h0, h1] at hB ⊢
          have hc0 : c k = 0 := cubeFourierCoeff_eq_zero_of_abs_eq_2d hw heven hanti k habs
          simp [g_lhs, hB, h0t, h0f, h1t, h1f, hc0]
  have htsum_ge : 0 ≤ ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 := by
    have h1 := hg_sum.tsum_le_tsum hg_le hW_sum
    have hg_val : ∑' k : Fin 2 → ℤ, g_lhs k =
        (∑' k, if Pslice 0 true k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 0 false k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 1 true k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Pslice 1 false k then W k * ‖c k‖ ^ 2 else 0) +
        (∑' k, if Bbad k then W k * ‖c k‖ ^ 2 else 0) := by
      have s0t := (hslice_ind 0 true).1
      have s0f := (hslice_ind 0 false).1
      have s1t := (hslice_ind 1 true).1
      have s1f := (hslice_ind 1 false).1
      have sb := hBbad_sum.1
      simp only [g_lhs]
      rw [(((s0t.add s0f).add s1t).add s1f).tsum_add sb,
        ((s0t.add s0f).add s1t).tsum_add s1f,
        (s0t.add s0f).tsum_add s1t, s0t.tsum_add s0f]
    have h0_le : 0 ≤ ∑' k : Fin 2 → ℤ, g_lhs k := by
      rw [hg_val, hBbad_sum.2]
      linarith [(hslice_ind 0 true).2, (hslice_ind 0 false).2,
        (hslice_ind 1 true).2, (hslice_ind 1 false).2]
    linarith
  have hmul : 0 ≤ 16 * Real.pi ^ 4 * ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 :=
    mul_nonneg (by positivity) htsum_ge
  have hdiff_eq : 16 * Real.pi ^ 4 * ∑' k : Fin 2 → ℤ, W k * ‖c k‖ ^ 2 =
      ((∫ x, (secondPartial 0 0 w x) ^ 2) + (∫ x, (secondPartial 1 1 w x) ^ 2)) -
        10 * Real.pi ^ 2 * ((∫ x, (partialDeriv 0 w x) ^ 2) + (∫ x, (partialDeriv 1 w x) ^ 2)) := by
    rw [← tsum_mul_left]
    have h1 : (fun k : Fin 2 → ℤ => 16 * Real.pi ^ 4 * (W k * ‖c k‖ ^ 2)) =
        fun k =>
          ((16 * Real.pi ^ 4 * (k 0 : ℝ) ^ 2 * (k 0 : ℝ) ^ 2) * ‖c k‖ ^ 2 +
           (16 * Real.pi ^ 4 * (k 1 : ℝ) ^ 2 * (k 1 : ℝ) ^ 2) * ‖c k‖ ^ 2) -
          (10 * Real.pi ^ 2) *
            ((4 * Real.pi ^ 2 * (k 0 : ℝ) ^ 2) * ‖c k‖ ^ 2 +
             (4 * Real.pi ^ 2 * (k 1 : ℝ) ^ 2) * ‖c k‖ ^ 2) := funext fun k => by simp only [W]; ring
    rw [h1,
      (h00_sum.summable.add h11_sum.summable).tsum_sub
        ((h0_sum.summable.add h1_sum.summable).mul_left _),
      h00_sum.summable.tsum_add h11_sum.summable, tsum_mul_left,
      h0_sum.summable.tsum_add h1_sum.summable,
      h00_sum.tsum_eq, h11_sum.tsum_eq, h0_sum.tsum_eq, h1_sum.tsum_eq]
  linarith

def modeA3 (ℓ : Fin 3) (s : Bool) : Fin 3 → ℤ :=
  fun i => if i = ℓ then boolSign s else 0

def modeB3 (r : Fin 3) (s₁ s₂ : Bool) : Fin 3 → ℤ :=
  r.insertNth (α := fun _ => ℤ) 0 ![boolSign s₁, boolSign s₂]

def sliceA3 (j : Fin 3) (p : Fin 2) (s : Bool) (m : ℤ) : Fin 3 → ℤ :=
  j.insertNth (α := fun _ => ℤ) m (fun q => if q = p then boolSign s else 0)

def sliceB3 (r : Fin 3) (s₁ s₂ : Bool) (m : ℤ) : Fin 3 → ℤ :=
  r.insertNth (α := fun _ => ℤ) m ![boolSign s₁, boolSign s₂]

lemma sliceA3_apply_self (j : Fin 3) (p : Fin 2) (s : Bool) (m : ℤ) :
    sliceA3 j p s m j = m := by
  simp [sliceA3]

lemma sliceA3_apply_p (j : Fin 3) (p : Fin 2) (s : Bool) (m : ℤ) :
    sliceA3 j p s m (j.succAbove p) = boolSign s := by
  simp [sliceA3]

lemma fin2_one_sub_ne (p : Fin 2) : (1 - p : Fin 2) ≠ p := by
  fin_cases p <;> decide

lemma fin2_eq_one_sub_of_ne {p q : Fin 2} (h : q ≠ p) : q = 1 - p := by
  fin_cases p <;> fin_cases q <;> simp_all

lemma sliceA3_apply_other (j : Fin 3) (p : Fin 2) (s : Bool) (m : ℤ) :
    sliceA3 j p s m (j.succAbove (1 - p)) = 0 := by
  simp [sliceA3, fin2_one_sub_ne p]

lemma sliceB3_apply_self (r : Fin 3) (s₁ s₂ : Bool) (m : ℤ) :
    sliceB3 r s₁ s₂ m r = m := by
  simp [sliceB3]

lemma sliceB3_apply_zero (r : Fin 3) (s₁ s₂ : Bool) (m : ℤ) :
    sliceB3 r s₁ s₂ m (r.succAbove 0) = boolSign s₁ := by
  simp [sliceB3]

lemma sliceB3_apply_one (r : Fin 3) (s₁ s₂ : Bool) (m : ℤ) :
    sliceB3 r s₁ s₂ m (r.succAbove 1) = boolSign s₂ := by
  simp [sliceB3]

lemma sum_pow_four_sliceA3 (j : Fin 3) (p : Fin 2) (s : Bool) (m : ℤ) :
    (sliceA3 j p s m 0 : ℝ) ^ 4 + (sliceA3 j p s m 1 : ℝ) ^ 4 + (sliceA3 j p s m 2 : ℝ) ^ 4 =
      (m : ℝ) ^ 4 + 1 := by
  have hsum : (sliceA3 j p s m 0 : ℝ) ^ 4 + (sliceA3 j p s m 1 : ℝ) ^ 4 + (sliceA3 j p s m 2 : ℝ) ^ 4 =
      ∑ i : Fin 3, (sliceA3 j p s m i : ℝ) ^ 4 := by rw [Fin.sum_univ_three]
  rw [hsum, Fin.sum_univ_succAbove _ j, sliceA3_apply_self, Fin.sum_univ_two]
  fin_cases p
  · simp [sliceA3, boolSign_pow_four]
  · simp [sliceA3, boolSign_pow_four]

lemma sum_pow_four_sliceB3 (r : Fin 3) (s₁ s₂ : Bool) (m : ℤ) :
    (sliceB3 r s₁ s₂ m 0 : ℝ) ^ 4 + (sliceB3 r s₁ s₂ m 1 : ℝ) ^ 4 + (sliceB3 r s₁ s₂ m 2 : ℝ) ^ 4 =
      (m : ℝ) ^ 4 + 2 := by
  have hsum : (sliceB3 r s₁ s₂ m 0 : ℝ) ^ 4 + (sliceB3 r s₁ s₂ m 1 : ℝ) ^ 4 + (sliceB3 r s₁ s₂ m 2 : ℝ) ^ 4 =
      ∑ i : Fin 3, (sliceB3 r s₁ s₂ m i : ℝ) ^ 4 := by rw [Fin.sum_univ_three]
  rw [hsum, Fin.sum_univ_succAbove _ r, sliceB3_apply_self, Fin.sum_univ_two,
    sliceB3_apply_zero, sliceB3_apply_one, boolSign_pow_four, boolSign_pow_four]
  ring

lemma sum_pow_four_modeA3 (ℓ : Fin 3) (s : Bool) :
    (modeA3 ℓ s 0 : ℝ) ^ 4 + (modeA3 ℓ s 1 : ℝ) ^ 4 + (modeA3 ℓ s 2 : ℝ) ^ 4 = 1 := by
  have hsum : (modeA3 ℓ s 0 : ℝ) ^ 4 + (modeA3 ℓ s 1 : ℝ) ^ 4 + (modeA3 ℓ s 2 : ℝ) ^ 4 =
      ∑ i : Fin 3, (modeA3 ℓ s i : ℝ) ^ 4 := by rw [Fin.sum_univ_three]
  rw [hsum, Finset.sum_eq_single ℓ]
  · simp [modeA3, boolSign_pow_four]
  · intro i _ hi; simp [modeA3, hi]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

lemma sum_pow_four_modeB3 (r : Fin 3) (s₁ s₂ : Bool) :
    (modeB3 r s₁ s₂ 0 : ℝ) ^ 4 + (modeB3 r s₁ s₂ 1 : ℝ) ^ 4 + (modeB3 r s₁ s₂ 2 : ℝ) ^ 4 = 2 := by
  simpa [modeB3, sliceB3] using sum_pow_four_sliceB3 r s₁ s₂ 0

lemma modeA3_injective : Function.Injective (fun x : Fin 3 × Bool => modeA3 x.1 x.2) := by
  rintro ⟨ℓ₁, s₁⟩ ⟨ℓ₂, s₂⟩ h
  have hℓ : ℓ₁ = ℓ₂ := by
    by_contra hne
    have hev := congrFun h ℓ₁
    simp [modeA3, hne] at hev
    exact boolSign_ne_zero s₁ hev
  subst hℓ
  have hs : s₁ = s₂ := by
    have hev := congrFun h ℓ₁
    simp [modeA3] at hev
    exact boolSign_injective hev
  subst hs; rfl

lemma modeB3_injective : Function.Injective (fun x : Fin 3 × Bool × Bool => modeB3 x.1 x.2.1 x.2.2) := by
  rintro ⟨r₁, s₁, t₁⟩ ⟨r₂, s₂, t₂⟩ h
  have hr : r₁ = r₂ := by
    by_contra hne
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
    have hev := congrFun h r₁
    dsimp only at hev
    simp only [modeB3, Fin.insertNth_apply_same] at hev
    rw [← hq, Fin.insertNth_apply_succAbove] at hev
    match q with
    | 0 => exact boolSign_ne_zero s₂ hev.symm
    | 1 => exact boolSign_ne_zero t₂ hev.symm
  subst hr
  have hs : s₁ = s₂ := by
    have hev := congrFun h (r₁.succAbove 0)
    dsimp only at hev
    simp only [modeB3, Fin.insertNth_apply_succAbove] at hev
    exact boolSign_injective hev
  have ht : t₁ = t₂ := by
    have hev := congrFun h (r₁.succAbove 1)
    dsimp only at hev
    simp only [modeB3, Fin.insertNth_apply_succAbove] at hev
    exact boolSign_injective hev
  subst hs; subst ht; rfl

lemma modeA3_ne_modeB3 (ℓ : Fin 3) (s : Bool) (r : Fin 3) (s₁ s₂ : Bool) :
    modeA3 ℓ s ≠ modeB3 r s₁ s₂ := by
  intro h
  have h0 : r.succAbove 0 = ℓ := by
    by_contra hne
    have hev := congrFun h (r.succAbove 0)
    simp only [modeA3, hne, ↓reduceIte, modeB3, Fin.insertNth_apply_succAbove] at hev
    exact boolSign_ne_zero s₁ hev.symm
  have h1 : r.succAbove 1 = ℓ := by
    by_contra hne
    have hev := congrFun h (r.succAbove 1)
    simp only [modeA3, hne, ↓reduceIte, modeB3, Fin.insertNth_apply_succAbove] at hev
    exact boolSign_ne_zero s₂ hev.symm
  have h01 : (0 : Fin 2) = 1 := r.succAbove_right_injective (h0.trans h1.symm)
  exact absurd h01 (by decide)

private def W3 (k : Fin 3 → ℤ) : ℝ :=
  (k 0 : ℝ) ^ 4 + (k 1 : ℝ) ^ 4 + (k 2 : ℝ) ^ 4 - 5 / 2

private def aA3 (m : ℤ) : ℝ :=
  if |m| = 1 then 2 else (m : ℝ) ^ 4 - 3 / 2

private abbrev PA3 (j : Fin 3) (p : Fin 2) (s : Bool) (k : Fin 3 → ℤ) : Prop :=
  2 ≤ |k j| ∧ k (j.succAbove p) = boolSign s ∧ k (j.succAbove (1 - p)) = 0

private abbrev PB3 (r : Fin 3) (s₁ s₂ : Bool) (k : Fin 3 → ℤ) : Prop :=
  2 ≤ |k r| ∧ k (r.succAbove 0) = boolSign s₁ ∧ k (r.succAbove 1) = boolSign s₂

private abbrev Bbad3 (k : Fin 3 → ℤ) : Prop :=
  (|k 0| ≤ 1 ∧ |k 1| ≤ 1 ∧ |k 2| ≤ 1) ∧
  (k 0 = 0 ∨ k 1 = 0 ∨ k 2 = 0) ∧
  ¬ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0)

private lemma anti3d_inv_bounds :
    (Summable (fun m : {m : ℤ // 2 ≤ |m|} => ((m.1 : ℝ) ^ 4 - 1 / 2)⁻¹) ∧
      (9 / 2 : ℝ) * (∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 4 - 1 / 2)⁻¹) ≤ 1) ∧
    (Summable (fun m : {m : ℤ // m ≠ 0} => (aA3 m.1)⁻¹) ∧
      (3 / 4 : ℝ) * (∑' m : {m : ℤ // m ≠ 0}, (aA3 m.1)⁻¹) ≤ 1) := by
  have htailA_dom : ∀ k : ℕ,
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ ≤
        (1 / 16 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹ := by
    intro k
    set r : ℝ := (k : ℝ) + 4
    have hr4 : 4 ≤ r := by simp only [r]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hc1 : (((k + 2 : ℕ) + 2 : ℤ) : ℝ) = r := by simp only [r]; push_cast; ring
    have hc2 : (k + 3 : ℝ) * (k + 3 + 1 : ℝ) = (r - 1) * r := by simp only [r]; ring
    rw [hc1, hc2]
    have hden1 : 0 < 16 * ((r - 1) * r) := by nlinarith
    have hden2 : 16 * ((r - 1) * r) ≤ r ^ 4 - 3 / 2 := by
      have hs : 0 ≤ r - 4 := by linarith
      have hid : 2 * (r ^ 4 - 3 / 2 - 16 * ((r - 1) * r)) =
          2 * (r - 4) ^ 4 + 32 * (r - 4) ^ 3 + 160 * (r - 4) ^ 2 + 288 * (r - 4) + 125 := by ring
      nlinarith [sq_nonneg (r - 4), pow_nonneg hs 3, pow_nonneg hs 4]
    have hinv := inv_anti₀ hden1 hden2
    have hmul : (16 * ((r - 1) * r))⁻¹ = (1 / 16 : ℝ) * ((r - 1) * r)⁻¹ := by
      field_simp [ne_of_gt hden1]
    linarith
  have htailB_dom : ∀ k : ℕ,
      ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹ ≤
        (1 / 16 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹ := by
    intro k
    have h1 := htailA_dom k
    have hr : (4 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k + 2) + 2)
    have hr4 := pow4_ge_of_ge (by norm_num : (0 : ℝ) ≤ 4) hr
    have hpos : (0 : ℝ) < (((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2 := by linarith
    have h2 : ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹ ≤
        ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ := inv_anti₀ hpos (by linarith)
    linarith
  have htail_base : HasSum (fun k : ℕ => (1 / 16 : ℝ) * (((k + 3 : ℝ) * (k + 3 + 1 : ℝ)))⁻¹)
      ((1 / 16 : ℝ) * (3 : ℝ)⁻¹) := by
    simpa using (hasSum_inv_mul_succ 3 (by norm_num)).mul_left (1 / 16 : ℝ)
  have htailA_sum : Summable (fun k : ℕ => ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => by
      have hr : (4 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k + 2) + 2)
      have hr4 := pow4_ge_of_ge (by norm_num : (0 : ℝ) ≤ 4) hr
      exact le_of_lt (inv_pos.mpr (by linarith))) htailA_dom htail_base.summable
  have htailB_sum : Summable (fun k : ℕ => ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun k => by
      have hr : (4 : ℝ) ≤ (((k + 2 : ℕ) + 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ (k + 2) + 2)
      have hr4 := pow4_ge_of_ge (by norm_num : (0 : ℝ) ≤ 4) hr
      exact le_of_lt (inv_pos.mpr (by linarith))) htailB_dom htail_base.summable
  have htailA_le : ∑' k : ℕ, ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ ≤ (1 / 16 : ℝ) * (3 : ℝ)⁻¹ := by
    rw [← htail_base.tsum_eq]
    exact htailA_sum.tsum_le_tsum htailA_dom htail_base.summable
  have htailB_le : ∑' k : ℕ, ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹ ≤ (1 / 16 : ℝ) * (3 : ℝ)⁻¹ := by
    rw [← htail_base.tsum_eq]
    exact htailB_sum.tsum_le_tsum htailB_dom htail_base.summable
  have hnatB := tsum_nat_shift2 (f := fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹) htailB_sum
  have hinvB_all := summable_abs_ge_two_of_even
    (f := fun m : ℤ => ((m : ℝ) ^ 4 - 1 / 2)⁻¹) (fun m => by push_cast; ring) hnatB.1
  have hinvB_bound : (9 / 2 : ℝ) * (∑' m : {m : ℤ // 2 ≤ |m|}, ((m.1 : ℝ) ^ 4 - 1 / 2)⁻¹) ≤ 1 := by
    rw [hinvB_all.2, hnatB.2]
    have h0 : ((((0 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹ = 2 / 31 := by norm_num
    have h1 : ((((1 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 1 / 2)⁻¹ = 2 / 161 := by norm_num
    rw [h0, h1]
    linarith [htailB_le]
  have haA_even : ∀ m : ℤ, (aA3 (-m))⁻¹ = (aA3 m)⁻¹ := by
    intro m
    simp only [aA3, abs_neg]
    split_ifs
    · rfl
    · push_cast; ring
  have hnatA_tail : Summable (fun k : ℕ => (aA3 (((k + 1 : ℕ) : ℤ) + 1))⁻¹) := by
    have hnatA2 := tsum_nat_shift2 (f := fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹) htailA_sum
    refine hnatA2.1.congr fun k => ?_
    have hne : |(((k + 1 : ℕ) : ℤ) + 1)| ≠ 1 := (abs_eq_one_iff _).not.mpr (by omega)
    simp only [aA3, hne, ↓reduceIte]
    push_cast; ring
  have hnatA_sum : Summable (fun k : ℕ => (aA3 (k + 1 : ℤ))⁻¹) :=
    (summable_nat_add_iff 1).mp hnatA_tail
  have hinvA_all := summable_ne_zero_of_even (f := fun m : ℤ => (aA3 m)⁻¹) haA_even hnatA_sum
  have hinvA_bound : (3 / 4 : ℝ) * (∑' m : {m : ℤ // m ≠ 0}, (aA3 m.1)⁻¹) ≤ 1 := by
    rw [hinvA_all.2]
    have hsplit1 := hnatA_sum.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit1
    have h0val : (aA3 (((0 : ℕ) : ℤ) + 1))⁻¹ = 1 / 2 := by simp [aA3]
    have htail_eq : (∑' k : ℕ, (aA3 (((k + 1 : ℕ) : ℤ) + 1))⁻¹) =
        ∑' k : ℕ, (((k + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ := by
      refine tsum_congr fun k => ?_
      have hne : |(((k + 1 : ℕ) : ℤ) + 1)| ≠ 1 := (abs_eq_one_iff _).not.mpr (by omega)
      simp only [aA3, hne, ↓reduceIte]; push_cast; ring
    have hnatA2 := tsum_nat_shift2 (f := fun k : ℕ => (((k + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹) htailA_sum
    have h2val : ((((0 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ = 2 / 29 := by norm_num
    have h3val : ((((1 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ = 2 / 159 := by norm_num
    have hsum_nat : ∑' k : ℕ, (aA3 (k + 1 : ℤ))⁻¹ =
        (1 / 2 : ℝ) + 2 / 29 + 2 / 159 + ∑' k : ℕ, ((((k + 2 : ℕ) + 2 : ℤ) : ℝ) ^ 4 - 3 / 2)⁻¹ := by
      linarith [hsplit1, h0val, htail_eq, hnatA2.2, h2val, h3val]
    linarith [hsum_nat, htailA_le]
  exact ⟨⟨hinvB_all.1, hinvB_bound⟩, ⟨hinvA_all.1, hinvA_bound⟩⟩

private lemma anti3d_count_le_one (k : Fin 3 → ℤ) :
    (∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, if PA3 j p s k then (1 : ℝ) else 0) +
    (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then (1 : ℝ) else 0) ≤ 1 := by
  have hPA_disj : ∀ (j₁ j₂ : Fin 3) (p₁ p₂ : Fin 2) (s₁ s₂ : Bool),
      PA3 j₁ p₁ s₁ k → PA3 j₂ p₂ s₂ k → j₁ = j₂ ∧ p₁ = p₂ ∧ s₁ = s₂ := by
    intro j₁ j₂ p₁ p₂ s₁ s₂ ⟨ha1, hb1, hc1⟩ ⟨ha2, hb2, _⟩
    have hj : j₁ = j₂ := by
      by_contra hne
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      rw [← hq] at ha2
      by_cases hqp : q = p₁
      · subst hqp; rw [hb1, boolSign_abs] at ha2; omega
      · have hq' : q = 1 - p₁ := fin2_eq_one_sub_of_ne hqp
        subst hq'; rw [hc1] at ha2; norm_num at ha2
    subst hj
    have hp : p₁ = p₂ := by
      by_contra hne
      have hp2 : p₂ = 1 - p₁ := fin2_eq_one_sub_of_ne (Ne.symm hne)
      rw [hp2, hc1] at hb2
      exact boolSign_ne_zero s₂ hb2.symm
    subst hp
    exact ⟨rfl, rfl, boolSign_injective (hb1.symm.trans hb2)⟩
  have hPB_disj : ∀ (r₁ r₂ : Fin 3) (a₁ b₁ a₂ b₂ : Bool),
      PB3 r₁ a₁ b₁ k → PB3 r₂ a₂ b₂ k → r₁ = r₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
    intro r₁ r₂ a₁ b₁ a₂ b₂ ⟨ha1, hb1, hc1⟩ ⟨ha2, hb2, hc2⟩
    have hr : r₁ = r₂ := by
      by_contra hne
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      rw [← hq] at ha2
      match q with
      | 0 => rw [hb1, boolSign_abs] at ha2; omega
      | 1 => rw [hc1, boolSign_abs] at ha2; omega
    subst hr
    exact ⟨rfl, boolSign_injective (hb1.symm.trans hb2), boolSign_injective (hc1.symm.trans hc2)⟩
  have hAB_disj : ∀ (j : Fin 3) (p : Fin 2) (s : Bool) (r : Fin 3) (s₁ s₂ : Bool),
      PA3 j p s k → PB3 r s₁ s₂ k → False := by
    intro j p s r s₁ s₂ ⟨_, _, hc1⟩ ⟨ha2, hb2, hc2⟩
    have hne0 : ∀ i : Fin 3, k i ≠ 0 := by
      intro i
      by_cases hi : i = r
      · subst hi; have := (abs_ge_two_iff (k i)).mp ha2; omega
      · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
        match q with
        | 0 => rw [hb2]; exact boolSign_ne_zero s₁
        | 1 => rw [hc2]; exact boolSign_ne_zero s₂
    exact hne0 (j.succAbove (1 - p)) hc1
  by_cases hA : ∃ j p s, PA3 j p s k
  · rcases hA with ⟨j₀, p₀, s₀, h0⟩
    have hB0 : (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ =>
        ite_eq_right (fun h => absurd h (fun h' => hAB_disj j₀ p₀ s₀ r s₁ s₂ h0 h'))
    have hA1 : (∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, if PA3 j p s k then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single p₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [h0]
          · intro s _ hs; exact ite_eq_right (fun h => absurd (hPA_disj j₀ j₀ p₀ p₀ s s₀ h h0).2.2 hs)
          · intro h; exact absurd (Finset.mem_univ s₀) h
        · intro p _ hp
          exact Finset.sum_eq_zero fun s _ =>
            ite_eq_right (fun h => absurd (hPA_disj j₀ j₀ p p₀ s s₀ h h0).2.1 hp)
        · intro h; exact absurd (Finset.mem_univ p₀) h
      · intro j _ hj
        exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ =>
          ite_eq_right (fun h => absurd (hPA_disj j j₀ p p₀ s s₀ h h0).1 hj)
      · intro h; exact absurd (Finset.mem_univ j₀) h
    linarith
  · push Not at hA
    have hA0 : (∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, if PA3 j p s k then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ =>
        ite_eq_right (fun h => absurd h (hA j p s))
    by_cases hB : ∃ r s₁ s₂, PB3 r s₁ s₂ k
    · rcases hB with ⟨r₀, a₀, b₀, h0⟩
      have hB1 : (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single a₀]
          · rw [Finset.sum_eq_single b₀]
            · simp [h0]
            · intro b _ hb; exact ite_eq_right (fun h => absurd (hPB_disj r₀ r₀ a₀ b a₀ b₀ h h0).2.2 hb)
            · intro h; exact absurd (Finset.mem_univ b₀) h
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ =>
              ite_eq_right (fun h => absurd (hPB_disj r₀ r₀ a b a₀ b₀ h h0).2.1 ha)
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · intro r _ hr
          exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
            ite_eq_right (fun h => absurd (hPB_disj r r₀ a b a₀ b₀ h h0).1 hr)
        · intro h; exact absurd (Finset.mem_univ r₀) h
      linarith
    · push Not at hB
      have hB0 : (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s₁ _ => Finset.sum_eq_zero fun s₂ _ =>
          ite_eq_right (fun h => absurd h (hB r s₁ s₂))
      linarith

private lemma anti3d_Bbad3_mem (k : Fin 3 → ℤ) :
    Bbad3 k ↔
      k ∈ Finset.univ.image (fun x : Fin 3 × Bool => modeA3 x.1 x.2) ∪
          Finset.univ.image (fun x : Fin 3 × Bool × Bool => modeB3 x.1 x.2.1 x.2.2) := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hB
    have h0le := (abs_le_one_iff (k 0)).mp hB.1.1
    have h1le := (abs_le_one_iff (k 1)).mp hB.1.2.1
    have h2le := (abs_le_one_iff (k 2)).mp hB.1.2.2
    have hmkBool : ∀ z : ℤ, -1 ≤ z → z ≤ 1 → z ≠ 0 → ∃ s : Bool, boolSign s = z := by
      intro z hlo hhi hne
      by_cases h1 : z = 1
      · exact ⟨true, by simp [boolSign, h1]⟩
      · exact ⟨false, by simp [boolSign]; omega⟩
    by_cases z0 : k 0 = 0
    · by_cases z1 : k 1 = 0
      · have z2 : k 2 ≠ 0 := fun h => hB.2.2 ⟨z0, z1, h⟩
        obtain ⟨s, hs⟩ := hmkBool (k 2) h2le.1 h2le.2 z2
        left; refine ⟨(2, s), ?_⟩
        ext i; match i with
        | 0 => simp [modeA3, z0]
        | 1 => simp [modeA3, z1]
        | 2 => simp [modeA3, hs]
      · by_cases z2 : k 2 = 0
        · obtain ⟨s, hs⟩ := hmkBool (k 1) h1le.1 h1le.2 z1
          left; refine ⟨(1, s), ?_⟩
          ext i; match i with
          | 0 => simp [modeA3, z0]
          | 1 => simp [modeA3, hs]
          | 2 => simp [modeA3, z2]
        · obtain ⟨s₁, hs₁⟩ := hmkBool (k 1) h1le.1 h1le.2 z1
          obtain ⟨s₂, hs₂⟩ := hmkBool (k 2) h2le.1 h2le.2 z2
          right; refine ⟨(0, s₁, s₂), ?_⟩
          ext i; match i with
          | 0 => exact z0.symm
          | 1 => exact hs₁
          | 2 => exact hs₂
    · by_cases z1 : k 1 = 0
      · by_cases z2 : k 2 = 0
        · obtain ⟨s, hs⟩ := hmkBool (k 0) h0le.1 h0le.2 z0
          left; refine ⟨(0, s), ?_⟩
          ext i; match i with
          | 0 => simp [modeA3, hs]
          | 1 => simp [modeA3, z1]
          | 2 => simp [modeA3, z2]
        · obtain ⟨s₁, hs₁⟩ := hmkBool (k 0) h0le.1 h0le.2 z0
          obtain ⟨s₂, hs₂⟩ := hmkBool (k 2) h2le.1 h2le.2 z2
          right; refine ⟨(1, s₁, s₂), ?_⟩
          ext i; match i with
          | 0 => exact hs₁
          | 1 => exact z1.symm
          | 2 => exact hs₂
      · have z2 : k 2 = 0 := by rcases hB.2.1 with h | h | h <;> tauto
        obtain ⟨s₁, hs₁⟩ := hmkBool (k 0) h0le.1 h0le.2 z0
        obtain ⟨s₂, hs₂⟩ := hmkBool (k 1) h1le.1 h1le.2 z1
        right; refine ⟨(2, s₁, s₂), ?_⟩
        ext i; match i with
        | 0 => exact hs₁
        | 1 => exact hs₂
        | 2 => exact z2.symm
  · rintro (⟨⟨ℓ, s⟩, rfl⟩ | ⟨⟨r, s₁, s₂⟩, rfl⟩)
    · have hle : ∀ i : Fin 3, |modeA3 ℓ s i| ≤ 1 := by
        intro i; by_cases hi : i = ℓ <;> simp [modeA3, hi, boolSign_abs]
      have hzero : ∃ i : Fin 3, modeA3 ℓ s i = 0 :=
        ⟨ℓ.succAbove 0, by simp [modeA3, Fin.succAbove_ne]⟩
      have hnz : modeA3 ℓ s ℓ ≠ 0 := by simp [modeA3, boolSign_ne_zero]
      refine ⟨⟨hle 0, hle 1, hle 2⟩, ?_, ?_⟩
      · rcases hzero with ⟨i, hi⟩
        match i with
        | 0 => exact Or.inl hi
        | 1 => exact Or.inr (Or.inl hi)
        | 2 => exact Or.inr (Or.inr hi)
      · intro hall
        match ℓ with
        | 0 => exact hnz hall.1
        | 1 => exact hnz hall.2.1
        | 2 => exact hnz hall.2.2
    · have hle : ∀ i : Fin 3, |modeB3 r s₁ s₂ i| ≤ 1 := by
        intro i
        by_cases hi : i = r
        · subst hi; simp [modeB3]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          match q with
          | 0 => simp [modeB3, boolSign_abs]
          | 1 => simp [modeB3, boolSign_abs]
      have hzero : modeB3 r s₁ s₂ r = 0 := by simp [modeB3]
      have hnz : modeB3 r s₁ s₂ (r.succAbove 0) ≠ 0 := by simp [modeB3, boolSign_ne_zero]
      refine ⟨⟨hle 0, hle 1, hle 2⟩, ?_, ?_⟩
      · match r with
        | 0 => exact Or.inl hzero
        | 1 => exact Or.inr (Or.inl hzero)
        | 2 => exact Or.inr (Or.inr hzero)
      · intro hall
        generalize hidx : r.succAbove 0 = i at hnz
        match i with
        | 0 => exact hnz hall.1
        | 1 => exact hnz hall.2.1
        | 2 => exact hnz hall.2.2

private lemma sum_sliceA3_zero (f : (Fin 3 → ℤ) → ℝ) :
    ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, (3 / 4 : ℝ) * f (sliceA3 j p s 0) =
      (3 / 2 : ℝ) * (∑ ℓ : Fin 3, ∑ s : Bool, f (modeA3 ℓ s)) := by
  have heq_fn : ∀ (j : Fin 3) (p : Fin 2) (s : Bool),
      sliceA3 j p s 0 = modeA3 (j.succAbove p) s := by
    intro j p s; ext i
    by_cases hi : i = j
    · subst hi; simp [sliceA3_apply_self, modeA3, (Fin.succAbove_ne i p).symm]
    · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
      by_cases hqp : q = p
      · subst hqp; simp [sliceA3_apply_p, modeA3]
      · have hq' : q = 1 - p := fin2_eq_one_sub_of_ne hqp
        subst hq'
        have hne : j.succAbove (1 - p) ≠ j.succAbove p :=
          fun h => fin2_one_sub_ne p (j.succAbove_right_injective h)
        simp [sliceA3_apply_other, modeA3, hne]
  have h00 : (0 : Fin 3).succAbove 0 = 1 := by decide
  have h01 : (0 : Fin 3).succAbove 1 = 2 := by decide
  have h10 : (1 : Fin 3).succAbove 0 = 0 := by decide
  have h11 : (1 : Fin 3).succAbove 1 = 2 := by decide
  have h20 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h21 : (2 : Fin 3).succAbove 1 = 1 := by decide
  simp_rw [heq_fn]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fintype.sum_bool,
    h00, h01, h10, h11, h20, h21]
  ring

private lemma sum_sliceA3_pm1 (f : (Fin 3 → ℤ) → ℝ) :
    ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool,
      (2 * f (sliceA3 j p s 1) + 2 * f (sliceA3 j p s (-1))) =
      4 * (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, f (modeB3 r s₁ s₂)) := by
  have heq_all :
      (∀ s : Bool, sliceA3 0 0 s 1 = modeB3 2 true s ∧ sliceA3 0 0 s (-1) = modeB3 2 false s) ∧
      (∀ s : Bool, sliceA3 0 1 s 1 = modeB3 1 true s ∧ sliceA3 0 1 s (-1) = modeB3 1 false s) ∧
      (∀ s : Bool, sliceA3 1 0 s 1 = modeB3 2 s true ∧ sliceA3 1 0 s (-1) = modeB3 2 s false) ∧
      (∀ s : Bool, sliceA3 1 1 s 1 = modeB3 0 true s ∧ sliceA3 1 1 s (-1) = modeB3 0 false s) ∧
      (∀ s : Bool, sliceA3 2 0 s 1 = modeB3 1 s true ∧ sliceA3 2 0 s (-1) = modeB3 1 s false) ∧
      (∀ s : Bool, sliceA3 2 1 s 1 = modeB3 0 s true ∧ sliceA3 2 1 s (-1) = modeB3 0 s false) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s <;> constructor <;>
      (ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl)
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fintype.sum_bool]
  rcases heq_all with ⟨h00, h01, h10, h11, h20, h21⟩
  rw [(h00 true).1, (h00 true).2, (h00 false).1, (h00 false).2,
    (h01 true).1, (h01 true).2, (h01 false).1, (h01 false).2,
    (h10 true).1, (h10 true).2, (h10 false).1, (h10 false).2,
    (h11 true).1, (h11 true).2, (h11 false).1, (h11 false).2,
    (h20 true).1, (h20 true).2, (h20 false).1, (h20 false).2,
    (h21 true).1, (h21 true).2, (h21 false).1, (h21 false).2]
  ring

private lemma anti3d_sliceB_bound {w : (Fin 3 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 3) w)
    (heven : ∀ j : Fin 3, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 3), permFun σ w x = 0)
    (hW_sum : Summable (fun k : Fin 3 → ℤ => W3 k * ‖cubeFourierCoeff w k‖ ^ 2))
    (r : Fin 3) (s₁ s₂ : Bool) :
    (9 / 2 : ℝ) * ‖cubeFourierCoeff w (modeB3 r s₁ s₂)‖ ^ 2 ≤
      ∑' m : {m : ℤ // 2 ≤ |m|},
        W3 (sliceB3 r s₁ s₂ m.1) * ‖cubeFourierCoeff w (sliceB3 r s₁ s₂ m.1)‖ ^ 2 := by
  have hinj : Function.Injective (fun m : {m : ℤ // 2 ≤ |m|} => sliceB3 r s₁ s₂ m.1) := by
    intro m₁ m₂ heq
    have h := congrFun heq r
    dsimp only at h
    rw [sliceB3_apply_self, sliceB3_apply_self] at h
    exact Subtype.ext h
  have hW_eq : ∀ m : ℤ, W3 (sliceB3 r s₁ s₂ m) = (m : ℝ) ^ 4 - 1 / 2 := fun m => by
    simp only [W3]
    linarith [sum_pow_four_sliceB3 r s₁ s₂ m]
  have hE_sum : Summable (fun m : {m : ℤ // 2 ≤ |m|} =>
      ((m.1 : ℝ) ^ 4 - 1 / 2) * ‖cubeFourierCoeff w (sliceB3 r s₁ s₂ m.1)‖ ^ 2) := by
    have := hW_sum.comp_injective hinj
    simpa [Function.comp_def, hW_eq] using this
  have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => 2 ≤ |m|)
    (c := fun m => cubeFourierCoeff w (sliceB3 r s₁ s₂ m))
    (a := fun m => (m : ℝ) ^ 4 - 1 / 2)
    (C := 9 / 2) (by norm_num) (by norm_num)
    (hasSum_boundary_cubeFourierCoeff hw r ![boolSign s₁, boolSign s₂])
    (fun m hm hnot => by
      have hm' : ¬ (2 ≤ m ∨ m ≤ -2) := fun h => hnot ((abs_ge_two_iff m).mpr h)
      have hm1 : |m| = 1 := (abs_eq_one_iff m).mpr (by omega)
      have hall1 : ∀ i : Fin 3, |sliceB3 r s₁ s₂ m i| = 1 := by
        intro i
        by_cases hi : i = r
        · subst hi; rw [sliceB3_apply_self, hm1]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          match q with
          | 0 => rw [sliceB3_apply_zero, boolSign_abs]
          | 1 => rw [sliceB3_apply_one, boolSign_abs]
      exact cubeFourierCoeff_eq_zero_of_abs_eq_3d hw heven hanti _
        (by rw [hall1 0, hall1 1]) (by rw [hall1 1, hall1 2]))
    (fun m => by
      have hm2 : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast m.2
      have hsq : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
      nlinarith)
    anti3d_inv_bounds.1.1 anti3d_inv_bounds.1.2 hE_sum
  have hbd' : (9 / 2 : ℝ) * ‖cubeFourierCoeff w (modeB3 r s₁ s₂)‖ ^ 2 ≤
      ∑' m : {m : ℤ // 2 ≤ |m|},
        ((m.1 : ℝ) ^ 4 - 1 / 2) * ‖cubeFourierCoeff w (sliceB3 r s₁ s₂ m.1)‖ ^ 2 := hbd
  have htsum_eq : (∑' m : {m : ℤ // 2 ≤ |m|},
      ((m.1 : ℝ) ^ 4 - 1 / 2) * ‖cubeFourierCoeff w (sliceB3 r s₁ s₂ m.1)‖ ^ 2) =
      ∑' m : {m : ℤ // 2 ≤ |m|},
        W3 (sliceB3 r s₁ s₂ m.1) * ‖cubeFourierCoeff w (sliceB3 r s₁ s₂ m.1)‖ ^ 2 :=
    tsum_congr fun m => by rw [hW_eq m.1]
  linarith [hbd', htsum_eq]

private lemma anti3d_sliceA_bound {w : (Fin 3 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 3) w)
    (hW_sum : Summable (fun k : Fin 3 → ℤ => W3 k * ‖cubeFourierCoeff w k‖ ^ 2))
    (j : Fin 3) (p : Fin 2) (s : Bool) :
    (3 / 4 : ℝ) * ‖cubeFourierCoeff w (sliceA3 j p s 0)‖ ^ 2 ≤
      2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2 +
      2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2 +
      ∑' m : {m : ℤ // 2 ≤ |m|},
        W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2 := by
  have hinj_ne : Function.Injective (fun m : {m : ℤ // m ≠ 0} => sliceA3 j p s m.1) := by
    intro m₁ m₂ heq
    have h := congrFun heq j
    dsimp only at h
    rw [sliceA3_apply_self, sliceA3_apply_self] at h
    exact Subtype.ext h
  have hinj_ge2 : Function.Injective (fun m : {m : ℤ // 2 ≤ |m|} => sliceA3 j p s m.1) := by
    intro m₁ m₂ heq
    have h := congrFun heq j
    dsimp only at h
    rw [sliceA3_apply_self, sliceA3_apply_self] at h
    exact Subtype.ext h
  have hW_eq : ∀ m : ℤ, W3 (sliceA3 j p s m) = (m : ℝ) ^ 4 - 3 / 2 := fun m => by
    simp only [W3]
    linarith [sum_pow_four_sliceA3 j p s m]
  have hE_ge2 : Summable (fun m : {m : ℤ // 2 ≤ |m|} =>
      W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2) :=
    hW_sum.comp_injective hinj_ge2
  have hE_ne : Summable (fun m : {m : ℤ // m ≠ 0} =>
      aA3 m.1 * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2) := by
    have hbase := hW_sum.comp_injective hinj_ne
    refine hbase.congr_cofinite ?_
    have hcof : ({⟨1, by omega⟩, ⟨-1, by omega⟩} : Set {m : ℤ // m ≠ 0})ᶜ ∈ Filter.cofinite :=
      Filter.mem_cofinite.mpr (by simp)
    filter_upwards [hcof] with m hm
    have h1 : m.1 ≠ 1 := fun h => hm (Or.inl (Subtype.ext h))
    have hm1 : m.1 ≠ -1 := fun h => hm (Or.inr (Subtype.ext h))
    have hne1 : |m.1| ≠ 1 := (abs_eq_one_iff m.1).not.mpr (by omega)
    simp only [Function.comp_def, aA3, hne1, ↓reduceIte, hW_eq m.1]
  have hbd := weighted_boundary_zero_bound (P := fun m : ℤ => m ≠ 0)
    (c := fun m => cubeFourierCoeff w (sliceA3 j p s m))
    (a := aA3)
    (C := 3 / 4) (by norm_num) (by simp)
    (hasSum_boundary_cubeFourierCoeff hw j (fun q => if q = p then boolSign s else 0))
    (fun m hm hnot => absurd hm hnot)
    (fun m => by
      by_cases h1 : |m.1| = 1
      · simp [aA3, h1]
      · have hne1 := (abs_eq_one_iff m.1).not.mp h1
        have hge2' : 2 ≤ |m.1| := (abs_ge_two_iff m.1).mpr (by have := m.2; omega)
        have hge2 : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast hge2'
        have hsq : (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by nlinarith [sq_abs (m.1 : ℝ)]
        simp only [aA3, h1, ↓reduceIte]
        nlinarith)
    anti3d_inv_bounds.2.1 anti3d_inv_bounds.2.2 hE_ne
  have hsplit_E : (∑' m : {m : ℤ // m ≠ 0},
      aA3 m.1 * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2) =
      2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2 +
      2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2 +
      ∑' m : {m : ℤ // 2 ≤ |m|},
        W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2 := by
    let f1 : {m : ℤ // m ≠ 0} → ℝ := fun m =>
      if m.1 = 1 then 2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2 else 0
    let fm1 : {m : ℤ // m ≠ 0} → ℝ := fun m =>
      if m.1 = -1 then 2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2 else 0
    let frest : {m : ℤ // m ≠ 0} → ℝ := fun m =>
      if 2 ≤ |m.1| then W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2 else 0
    have h1 : HasSum f1 (2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2) := by
      have := hasSum_ite_eq (⟨1, by omega⟩ : {m : ℤ // m ≠ 0})
        (2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2)
      exact this.congr_fun fun m => by simp [f1, Subtype.ext_iff]
    have h2 : HasSum fm1 (2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2) := by
      have := hasSum_ite_eq (⟨-1, by omega⟩ : {m : ℤ // m ≠ 0})
        (2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2)
      exact this.congr_fun fun m => by simp [fm1, Subtype.ext_iff]
    have h3 : HasSum frest (∑' m : {m : ℤ // 2 ≤ |m|},
        W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2) := by
      let emb : {m : ℤ // 2 ≤ |m|} → {m : ℤ // m ≠ 0} :=
        fun m => ⟨m.1, by have := (abs_ge_two_iff m.1).mp m.2; omega⟩
      have hemb : Function.Injective emb := by
        intro x y h
        exact Subtype.ext (by simpa [emb] using congrArg Subtype.val h)
      have hout : ∀ m : {m : ℤ // m ≠ 0}, m ∉ Set.range emb → frest m = 0 := by
        intro m hm
        by_cases hge : 2 ≤ |m.1|
        · exact absurd ⟨⟨m.1, hge⟩, Subtype.ext rfl⟩ hm
        · simp [frest, hge]
      rw [← hemb.hasSum_iff hout]
      have hcomp : (frest ∘ emb) = fun m : {m : ℤ // 2 ≤ |m|} =>
          W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2 := by
        ext m; simp [frest, emb, m.2]
      rw [hcomp]
      exact hE_ge2.hasSum
    have hall : HasSum (fun m : {m : ℤ // m ≠ 0} =>
        aA3 m.1 * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2)
        (2 * ‖cubeFourierCoeff w (sliceA3 j p s 1)‖ ^ 2 +
         2 * ‖cubeFourierCoeff w (sliceA3 j p s (-1))‖ ^ 2 +
         ∑' m : {m : ℤ // 2 ≤ |m|},
           W3 (sliceA3 j p s m.1) * ‖cubeFourierCoeff w (sliceA3 j p s m.1)‖ ^ 2) := by
      refine ((h1.add h2).add h3).congr_fun fun m => ?_
      by_cases h1' : m.1 = 1
      · simp [f1, fm1, frest, aA3, h1']
      · by_cases hm1' : m.1 = -1
        · simp [f1, fm1, frest, aA3, hm1']
        · have hge : 2 ≤ |m.1| := (abs_ge_two_iff m.1).mpr (by have := m.2; omega)
          have hne1 : |m.1| ≠ 1 := (abs_eq_one_iff m.1).not.mpr (by omega)
          simp [f1, fm1, frest, aA3, h1', hm1', hge, hne1, hW_eq m.1]
    exact hall.tsum_eq
  linarith [hbd, hsplit_E]

lemma anti3d_vibrating_gap {w : (Fin 3 → ℝ) → ℝ}
    (hw : IsTestFun (unitCube 3) w)
    (heven : ∀ j : Fin 3, ∀ x, reflectFun j w x = w x)
    (hanti : ∀ x, ∑ σ : Equiv.Perm (Fin 3), permFun σ w x = 0) :
    40 * Real.pi ^ 4 * ∫ x, (w x) ^ 2 ≤
      ∑ i : Fin 3, ∫ x, (secondPartial i i w x) ^ 2 := by
  have hw_sum := hasSum_sq_cubeFourierCoeff hw
  have h00_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 0 0
  have h11_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 1 1
  have h22_sum := hasSum_sq_cubeFourierCoeff_secondPartial hw 2 2
  have hpi4 : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  let c : (Fin 3 → ℤ) → ℂ := cubeFourierCoeff w
  have hW_sum : Summable (fun k : Fin 3 → ℤ => W3 k * ‖c k‖ ^ 2) := by
    have s0 : Summable (fun k : Fin 3 → ℤ => (k 0 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h00_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    have s1 : Summable (fun k : Fin 3 → ℤ => (k 1 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h11_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    have s2 : Summable (fun k : Fin 3 → ℤ => (k 2 : ℝ) ^ 4 * ‖c k‖ ^ 2) := by
      have := h22_sum.summable.mul_left (16 * Real.pi ^ 4)⁻¹
      refine this.congr fun k => ?_; simp only [c]; field_simp [ne_of_gt hpi4]
    refine (((s0.add s1).add s2).sub (hw_sum.summable.mul_left (5 / 2 : ℝ))).congr fun k => by
      simp only [W3]; ring
  have hPA_ind : ∀ (j : Fin 3) (p : Fin 2) (s : Bool),
      Summable (fun k : Fin 3 → ℤ => if PA3 j p s k then W3 k * ‖c k‖ ^ 2 else 0) ∧
      (∑' k : Fin 3 → ℤ, if PA3 j p s k then W3 k * ‖c k‖ ^ 2 else 0) =
        ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceA3 j p s m.1) * ‖c (sliceA3 j p s m.1)‖ ^ 2 := by
    intro j p s
    let g : {m : ℤ // 2 ≤ |m|} → (Fin 3 → ℤ) := fun m => sliceA3 j p s m.1
    have hg : Function.Injective g := by
      intro m₁ m₂ heq
      have h := congrFun heq j
      simp only [g, sliceA3_apply_self] at h
      exact Subtype.ext h
    have hrange : ∀ k : Fin 3 → ℤ, PA3 j p s k ↔ k ∈ Set.range g := by
      intro k
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨k j, h1⟩, ?_⟩
        ext i
        by_cases hi : i = j
        · subst hi; simp [g, sliceA3_apply_self]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          by_cases hqp : q = p
          · subst hqp; simp [g, sliceA3_apply_p, h2]
          · have hq' : q = 1 - p := fin2_eq_one_sub_of_ne hqp
            subst hq'; simp [g, sliceA3_apply_other, h3]
      · rintro ⟨m, rfl⟩
        exact ⟨by simp [g, sliceA3_apply_self, m.2],
          by simp [g, sliceA3_apply_p], by simp [g, sliceA3_apply_other]⟩
    exact tsum_indicator_range_eq (f := fun k => W3 k * ‖c k‖ ^ 2) hg (hW_sum.comp_injective hg) hrange
  have hPB_ind : ∀ (r : Fin 3) (s₁ s₂ : Bool),
      Summable (fun k : Fin 3 → ℤ => if PB3 r s₁ s₂ k then W3 k * ‖c k‖ ^ 2 else 0) ∧
      (∑' k : Fin 3 → ℤ, if PB3 r s₁ s₂ k then W3 k * ‖c k‖ ^ 2 else 0) =
        ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceB3 r s₁ s₂ m.1) * ‖c (sliceB3 r s₁ s₂ m.1)‖ ^ 2 := by
    intro r s₁ s₂
    let g : {m : ℤ // 2 ≤ |m|} → (Fin 3 → ℤ) := fun m => sliceB3 r s₁ s₂ m.1
    have hg : Function.Injective g := by
      intro m₁ m₂ heq
      have h := congrFun heq r
      simp only [g, sliceB3_apply_self] at h
      exact Subtype.ext h
    have hrange : ∀ k : Fin 3 → ℤ, PB3 r s₁ s₂ k ↔ k ∈ Set.range g := by
      intro k
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨k r, h1⟩, ?_⟩
        ext i
        by_cases hi : i = r
        · subst hi; simp [g, sliceB3_apply_self]
        · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hi
          match q with
          | 0 => simp [g, sliceB3_apply_zero, h2]
          | 1 => simp [g, sliceB3_apply_one, h3]
      · rintro ⟨m, rfl⟩
        exact ⟨by simp [g, sliceB3_apply_self, m.2],
          by simp [g, sliceB3_apply_zero], by simp [g, sliceB3_apply_one]⟩
    exact tsum_indicator_range_eq (f := fun k => W3 k * ‖c k‖ ^ 2) hg (hW_sum.comp_injective hg) hrange
  let gA : (Fin 3 → ℤ) → ℝ := fun k =>
    ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, if PA3 j p s k then W3 k * ‖c k‖ ^ 2 else 0
  let gB : (Fin 3 → ℤ) → ℝ := fun k =>
    ∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then W3 k * ‖c k‖ ^ 2 else 0
  have hgbad_sum : Summable (fun k : Fin 3 → ℤ => if Bbad3 k then W3 k * ‖c k‖ ^ 2 else 0) := by
    let Fbox : Finset (Fin 3 → ℤ) :=
      Fintype.piFinset fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ)
    refine summable_of_ne_finset_zero (s := Fbox) fun k hk => ?_
    have hnot : ¬ Bbad3 k := by
      intro hB
      apply hk
      simp only [Fbox, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
      intro i
      match i with
      | 0 => have := (abs_le_one_iff (k 0)).mp hB.1.1; omega
      | 1 => have := (abs_le_one_iff (k 1)).mp hB.1.2.1; omega
      | 2 => have := (abs_le_one_iff (k 2)).mp hB.1.2.2; omega
    simp [hnot]
  have hgA_sum : Summable gA :=
    summable_sum fun j _ => summable_sum fun p _ => summable_sum fun s _ => (hPA_ind j p s).1
  have hgB_sum : Summable gB :=
    summable_sum fun r _ => summable_sum fun s₁ _ => summable_sum fun s₂ _ => (hPB_ind r s₁ s₂).1
  have hg_le : ∀ k : Fin 3 → ℤ,
      gA k + gB k + (if Bbad3 k then W3 k * ‖c k‖ ^ 2 else 0) ≤ W3 k * ‖c k‖ ^ 2 := by
    intro k
    by_cases hbig : 2 ≤ |k 0| ∨ 2 ≤ |k 1| ∨ 2 ≤ |k 2|
    · have hnotB : ¬ Bbad3 k := by
        intro h; rcases hbig with h0 | h1 | h2
        · have := (abs_ge_two_iff (k 0)).mp h0; have := (abs_le_one_iff (k 0)).mp h.1.1; omega
        · have := (abs_ge_two_iff (k 1)).mp h1; have := (abs_le_one_iff (k 1)).mp h.1.2.1; omega
        · have := (abs_ge_two_iff (k 2)).mp h2; have := (abs_le_one_iff (k 2)).mp h.1.2.2; omega
      have hW_nn : 0 ≤ W3 k * ‖c k‖ ^ 2 := by
        have hW0 : 0 ≤ W3 k := by
          simp only [W3]
          rcases hbig with h0 | h1 | h2
          · have h' : (2 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast h0
            have hsq : (4 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by nlinarith [sq_abs (k 0 : ℝ)]
            nlinarith [pow_nonneg (sq_nonneg (k 1 : ℝ)) 2, pow_nonneg (sq_nonneg (k 2 : ℝ)) 2]
          · have h' : (2 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast h1
            have hsq : (4 : ℝ) ≤ (k 1 : ℝ) ^ 2 := by nlinarith [sq_abs (k 1 : ℝ)]
            nlinarith [pow_nonneg (sq_nonneg (k 0 : ℝ)) 2, pow_nonneg (sq_nonneg (k 2 : ℝ)) 2]
          · have h' : (2 : ℝ) ≤ |(k 2 : ℝ)| := by exact_mod_cast h2
            have hsq : (4 : ℝ) ≤ (k 2 : ℝ) ^ 2 := by nlinarith [sq_abs (k 2 : ℝ)]
            nlinarith [pow_nonneg (sq_nonneg (k 0 : ℝ)) 2, pow_nonneg (sq_nonneg (k 1 : ℝ)) 2]
        exact mul_nonneg hW0 (sq_nonneg _)
      have hfactor : gA k + gB k =
          ((∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, if PA3 j p s k then (1 : ℝ) else 0) +
           (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, if PB3 r s₁ s₂ k then (1 : ℝ) else 0)) *
            (W3 k * ‖c k‖ ^ 2) := by
        simp only [gA, gB, add_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [ite_eq_right (fun h => absurd h hnotB), add_zero, hfactor]
      nlinarith [anti3d_count_le_one k]
    · push Not at hbig
      have h0le := (abs_le_one_iff (k 0)).mp (by have := hbig.1; omega)
      have h1le := (abs_le_one_iff (k 1)).mp (by have := hbig.2.1; omega)
      have h2le := (abs_le_one_iff (k 2)).mp (by have := hbig.2.2; omega)
      have hgA0 : gA k = 0 := by
        simp only [gA]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun s _ => ?_
        have hnot : ¬ PA3 j p s k := by
          rintro ⟨hj, _, _⟩
          have hj' := (abs_ge_two_iff (k j)).mp hj
          match j with | 0 => omega | 1 => omega | 2 => omega
        simp [hnot]
      have hgB0 : gB k = 0 := by
        simp only [gB]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s₁ _ =>
          Finset.sum_eq_zero fun s₂ _ => ?_
        have hnot : ¬ PB3 r s₁ s₂ k := by
          rintro ⟨hr, _, _⟩
          have hr' := (abs_ge_two_iff (k r)).mp hr
          match r with | 0 => omega | 1 => omega | 2 => omega
        simp [hnot]
      rw [hgA0, hgB0, zero_add, zero_add]
      by_cases hB : Bbad3 k
      · rw [ite_eq_left_iff.mpr fun h => absurd hB h]
      · simp only [hB, ↓reduceIte]
        have hle1 : |k 0| ≤ 1 ∧ |k 1| ≤ 1 ∧ |k 2| ≤ 1 :=
          ⟨(abs_le_one_iff _).mpr h0le, (abs_le_one_iff _).mpr h1le, (abs_le_one_iff _).mpr h2le⟩
        have habs : |k 0| = |k 1| ∧ |k 1| = |k 2| := by
          by_cases hz : k 0 = 0 ∨ k 1 = 0 ∨ k 2 = 0
          · have hall0 : k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 0 := by
              by_contra hne
              exact hB ⟨hle1, hz, hne⟩
            simp [hall0.1, hall0.2.1, hall0.2.2]
          · push Not at hz
            have e0 : |k 0| = 1 := (abs_eq_one_iff _).mpr (by omega)
            have e1 : |k 1| = 1 := (abs_eq_one_iff _).mpr (by omega)
            have e2 : |k 2| = 1 := (abs_eq_one_iff _).mpr (by omega)
            exact ⟨e0.trans e1.symm, e1.trans e2.symm⟩
        have hc0 : c k = 0 := cubeFourierCoeff_eq_zero_of_abs_eq_3d hw heven hanti k habs.1 habs.2
        simp [hc0]
  have hgbad_val :
      (∑' k : Fin 3 → ℤ, if Bbad3 k then W3 k * ‖c k‖ ^ 2 else 0) =
      -(3 / 2 : ℝ) * (∑ ℓ : Fin 3, ∑ s : Bool, ‖c (modeA3 ℓ s)‖ ^ 2) -
      (1 / 2 : ℝ) * (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, ‖c (modeB3 r s₁ s₂)‖ ^ 2) := by
    let fA : Fin 3 × Bool → (Fin 3 → ℤ) := fun x => modeA3 x.1 x.2
    let fB : Fin 3 × Bool × Bool → (Fin 3 → ℤ) := fun x => modeB3 x.1 x.2.1 x.2.2
    have hdisj : Disjoint (Finset.univ.image fA) (Finset.univ.image fB) := by
      rw [Finset.disjoint_left]
      intro k hkA hkB
      rcases Finset.mem_image.mp hkA with ⟨⟨ℓ, s⟩, _, rfl⟩
      rcases Finset.mem_image.mp hkB with ⟨⟨r, s₁, s₂⟩, _, h⟩
      exact modeA3_ne_modeB3 ℓ s r s₁ s₂ h.symm
    rw [tsum_eq_sum (s := Finset.univ.image fA ∪ Finset.univ.image fB)
      (fun k hk => by simp [(anti3d_Bbad3_mem k).not.mpr hk]),
      Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => modeA3_injective h),
      Finset.sum_image (fun a _ b _ h => modeB3_injective h)]
    have hA_term : ∀ x : Fin 3 × Bool,
        (if Bbad3 (fA x) then W3 (fA x) * ‖c (fA x)‖ ^ 2 else 0) =
          -(3 / 2 : ℝ) * ‖c (modeA3 x.1 x.2)‖ ^ 2 := by
      rintro ⟨ℓ, s⟩
      have hB : Bbad3 (fA (ℓ, s)) :=
        (anti3d_Bbad3_mem _).mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem fA (Finset.mem_univ _)))
      rw [ite_eq_left_iff.mpr fun h => absurd hB h]
      have hWval : W3 (fA (ℓ, s)) = -(3 / 2 : ℝ) := by
        simp only [W3, fA]
        linarith only [sum_pow_four_modeA3 ℓ s]
      rw [hWval]
    have hB_term : ∀ x : Fin 3 × Bool × Bool,
        (if Bbad3 (fB x) then W3 (fB x) * ‖c (fB x)‖ ^ 2 else 0) =
          -(1 / 2 : ℝ) * ‖c (modeB3 x.1 x.2.1 x.2.2)‖ ^ 2 := by
      rintro ⟨r, s₁, s₂⟩
      have hB : Bbad3 (fB (r, s₁, s₂)) :=
        (anti3d_Bbad3_mem _).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem fB (Finset.mem_univ _)))
      rw [ite_eq_left_iff.mpr fun h => absurd hB h]
      have hWval : W3 (fB (r, s₁, s₂)) = -(1 / 2 : ℝ) := by
        simp only [W3, fB]
        linarith only [sum_pow_four_modeB3 r s₁ s₂]
      rw [hWval]
    rw [Finset.sum_congr rfl fun x _ => hA_term x, Finset.sum_congr rfl fun x _ => hB_term x,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    ring
  have htsumA_ge :
      (3 / 2 : ℝ) * (∑ ℓ : Fin 3, ∑ s : Bool, ‖c (modeA3 ℓ s)‖ ^ 2) ≤
        4 * (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, ‖c (modeB3 r s₁ s₂)‖ ^ 2) +
          ∑' k : Fin 3 → ℤ, gA k := by
    have hsum_A : ∑' k : Fin 3 → ℤ, gA k =
        ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool,
          ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceA3 j p s m.1) * ‖c (sliceA3 j p s m.1)‖ ^ 2 := by
      simp only [gA]
      rw [Summable.tsum_finsetSum (fun j _ => summable_sum fun p _ => summable_sum fun s _ => (hPA_ind j p s).1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Summable.tsum_finsetSum (fun p _ => summable_sum fun s _ => (hPA_ind j p s).1)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Summable.tsum_finsetSum (fun s _ => (hPA_ind j p s).1)]
      refine Finset.sum_congr rfl fun s _ => (hPA_ind j p s).2
    have hbound_sum :
        ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, (3 / 4 : ℝ) * ‖c (sliceA3 j p s 0)‖ ^ 2 ≤
        (∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool,
          (2 * ‖c (sliceA3 j p s 1)‖ ^ 2 + 2 * ‖c (sliceA3 j p s (-1))‖ ^ 2)) +
        ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool,
          ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceA3 j p s m.1) * ‖c (sliceA3 j p s m.1)‖ ^ 2 := by
      have h0 : ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool, (3 / 4 : ℝ) * ‖c (sliceA3 j p s 0)‖ ^ 2 ≤
          ∑ j : Fin 3, ∑ p : Fin 2, ∑ s : Bool,
            ((2 * ‖c (sliceA3 j p s 1)‖ ^ 2 + 2 * ‖c (sliceA3 j p s (-1))‖ ^ 2) +
              ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceA3 j p s m.1) * ‖c (sliceA3 j p s m.1)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun s _ =>
          anti3d_sliceA_bound hw hW_sum j p s
      simpa only [Finset.sum_add_distrib] using h0
    have hL_eq := sum_sliceA3_zero (fun k => ‖c k‖ ^ 2)
    have hR_eq := sum_sliceA3_pm1 (fun k => ‖c k‖ ^ 2)
    linarith only [hbound_sum, hL_eq, hR_eq, hsum_A]
  have htsumB_ge :
      (9 / 2 : ℝ) * (∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool, ‖c (modeB3 r s₁ s₂)‖ ^ 2) ≤
        ∑' k : Fin 3 → ℤ, gB k := by
    have hsum_B : ∑' k : Fin 3 → ℤ, gB k =
        ∑ r : Fin 3, ∑ s₁ : Bool, ∑ s₂ : Bool,
          ∑' m : {m : ℤ // 2 ≤ |m|}, W3 (sliceB3 r s₁ s₂ m.1) * ‖c (sliceB3 r s₁ s₂ m.1)‖ ^ 2 := by
      simp only [gB]
      rw [Summable.tsum_finsetSum (fun r _ => summable_sum fun s₁ _ => summable_sum fun s₂ _ => (hPB_ind r s₁ s₂).1)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Summable.tsum_finsetSum (fun s₁ _ => summable_sum fun s₂ _ => (hPB_ind r s₁ s₂).1)]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      rw [Summable.tsum_finsetSum (fun s₂ _ => (hPB_ind r s₁ s₂).1)]
      refine Finset.sum_congr rfl fun s₂ _ => (hPB_ind r s₁ s₂).2
    rw [hsum_B, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s₂ _ => anti3d_sliceB_bound hw heven hanti hW_sum r s₁ s₂
  have htsum_ge : 0 ≤ ∑' k : Fin 3 → ℤ, W3 k * ‖c k‖ ^ 2 := by
    have h1 := ((hgA_sum.add hgB_sum).add hgbad_sum).tsum_le_tsum hg_le hW_sum
    rw [(hgA_sum.add hgB_sum).tsum_add hgbad_sum, hgA_sum.tsum_add hgB_sum, hgbad_val] at h1
    linarith only [h1, htsumA_ge, htsumB_ge]
  have hmul : 0 ≤ 16 * Real.pi ^ 4 * ∑' k : Fin 3 → ℤ, W3 k * ‖c k‖ ^ 2 :=
    mul_nonneg (by positivity) htsum_ge
  have hdiff_eq : 16 * Real.pi ^ 4 * ∑' k : Fin 3 → ℤ, W3 k * ‖c k‖ ^ 2 =
      (∑ i : Fin 3, ∫ x, (secondPartial i i w x) ^ 2) - 40 * Real.pi ^ 4 * ∫ x, (w x) ^ 2 := by
    rw [← tsum_mul_left, Fin.sum_univ_three]
    have h1 : (fun k : Fin 3 → ℤ => 16 * Real.pi ^ 4 * (W3 k * ‖c k‖ ^ 2)) =
        fun k =>
          (((16 * Real.pi ^ 4 * (k 0 : ℝ) ^ 2 * (k 0 : ℝ) ^ 2) * ‖c k‖ ^ 2 +
            (16 * Real.pi ^ 4 * (k 1 : ℝ) ^ 2 * (k 1 : ℝ) ^ 2) * ‖c k‖ ^ 2) +
           (16 * Real.pi ^ 4 * (k 2 : ℝ) ^ 2 * (k 2 : ℝ) ^ 2) * ‖c k‖ ^ 2) -
          (40 * Real.pi ^ 4) * ‖c k‖ ^ 2 := funext fun k => by simp only [W3]; ring
    rw [h1,
      ((h00_sum.summable.add h11_sum.summable).add h22_sum.summable).tsum_sub
        (hw_sum.summable.mul_left _),
      (h00_sum.summable.add h11_sum.summable).tsum_add h22_sum.summable,
      h00_sum.summable.tsum_add h11_sum.summable, tsum_mul_left,
      h00_sum.tsum_eq, h11_sum.tsum_eq, h22_sum.tsum_eq, hw_sum.tsum_eq]
  linarith

end ClampedPlate
