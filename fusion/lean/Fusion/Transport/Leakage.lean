module

public import Fusion.Transport.ApertureFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S} {U W C H σ : ℝ} {k n : ℕ}

theorem window_dark (hn : 0 < n) (y : ℝ) (hh : 0 < H) (hy : H ≤ |y - C|) :
    window C H n y = 0 := by
  have he := pow_le_pow_left₀ hh.le hy 2
  rw [sq_abs] at he
  rw [window, max_eq_right (sub_nonpos.mpr he), zero_pow hn.ne']

theorem window_trace (P : FiniteMeasure (Segment W)) (C : ℝ) (hh : 0 < H) (hn : 3 ≤ n) :
    trace P (window C H n) ≤ (H ^ 2) ^ n * through P C H := by
  let s := {y : Segment W | |y.val - C| < H}
  have hm : MeasurableSet s := measurableSet_lt
    (continuous_subtypeVal.sub continuous_const).abs.measurable measurable_const
  have hc : Continuous (fun y : Segment W => window C H n y) :=
    (window_smooth C H hn).continuous.comp continuous_subtypeVal
  rw [trace, through, mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hm]
  apply integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((integrable_const _).indicator hm)
  intro y
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)) _
  · rw [Set.indicator_of_notMem hy]
    exact (window_dark (by omega : 0 < n) y hh (le_of_not_gt hy)).le

private theorem window_ends (hh : 0 < H) (h : |C| + H ≤ W) (hn : 3 ≤ n) :
    window C H n W = 0 ∧ window C H n (-W) = 0 := by
  exact ⟨window_dark (by omega) _ hh (by linarith [le_abs_self C, le_abs_self (W-C)]),
    window_dark (by omega) _ hh (by linarith [neg_le_abs C, neg_le_abs (-W-C)])⟩

private theorem edge_sum (hk : 2 ≤ k) (U : ℝ) (hs : σ = 1 ∨ σ = -1)
    (P N : FiniteMeasure (Segment W)) (g : ℝ → ℝ) :
    edge U σ k U * trace P g + edge U σ k (-U) * trace N g =
      (2 * U) ^ k * trace (oriented P N σ) g := by
  have h : k ≠ 0 := by omega
  rcases hs with rfl | rfl <;> simp [edge, oriented, h, two_mul, show (-1 : ℝ) ≠ 1 by norm_num]

private theorem upper_trace (hU : 0 < U) (P : FiniteMeasure (Segment W)) (C : ℝ)
    (hh : 0 < H) (hn : 3 ≤ n) (k : ℕ) :
    (2 * U) ^ k * trace P (window C H n) ≤ (2 * U) ^ k * (H ^ 2) ^ n * through P C H := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (window_trace P C hh hn) (by positivity)

theorem aperture_x (hs : F.steady K) :
    aperture K S.R S.Q id S.sourceY F.plus F.minus := by
  intro C H hh h
  refine ⟨powers_exist S.layer hh _ _ _ _, fun k n hk σ hσ => ⟨?_,
    upper_trace S.span _ C hh hk.2.1 k⟩⟩
  have hm (z : Rect S) : 0 ≤ K.operate (edge S.R σ k) (window C H n) z := by
    obtain ⟨hr, hr', hv, hu, hw⟩ := K.range z
    exact Band.band_floor hh (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
      ((sub_nonneg.mpr K.attenuation.2.le).trans hr) hr' hv hu hw hσ hk
  have hl := (hs _ _ (edge_smooth S.R σ k) (window_smooth C H hk.2.1)).2
  obtain ⟨hp, hn⟩ := window_ends hh h hk.2.1
  rw [Flux.outflow, hp, hn, edge_sum hk.1 _ hσ, zero_mul, zero_mul, add_zero, add_zero] at hl
  rw [hl]
  exact le_add_of_nonneg_right (integral_nonneg hm)

theorem aperture_y (hs : F.steady K) :
    aperture K S.Q S.R S.sourceY id F.high F.low := by
  intro C H hh h
  refine ⟨powers_exist S.layer hh _ _ _ _, fun k n hk σ hσ => ⟨?_,
    upper_trace S.depth _ C hh hk.2.1 k⟩⟩
  have hm (z : Rect S) : 0 ≤ K.operate (window C H n) (edge S.Q σ k) z := by
    obtain ⟨hr, hr', hv, hu, hw⟩ := K.range z
    have e := Band.band_floor (C := C) hh (abs_le.mpr z.2.property) (abs_le.mpr z.1.property)
      ((sub_nonneg.mpr K.attenuation.2.le).trans hr) hr' (by rwa [abs_neg] : |-K.variation z| ≤ K.χ)
      hw hu hσ hk
    rw [neg_neg] at e
    unfold Coefficients.operate
    linarith only [e]
  have hl := (hs _ _ (window_smooth C H hk.2.1) (edge_smooth S.Q σ k)).2
  obtain ⟨hp, hn⟩ := window_ends hh h hk.2.1
  rw [Flux.outflow, hp, hn, zero_mul, zero_mul, zero_add, zero_add, edge_sum hk.1 _ hσ] at hl
  rw [hl, show (fun t => edge S.Q σ k (S.sourceY t) * window C H n (id t)) =
      (fun t => window C H n t * edge S.Q σ k (S.sourceY t)) from funext fun _ => mul_comm _ _]
  exact le_add_of_nonneg_right (integral_nonneg hm)

theorem Cell.incident_positive (S : Cell) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, |x - S.d| ≤ S.w + S.b → 0 < f x) : 0 < S.incident f := by
  let s := Set.Icc (S.d - (S.w + S.b)) (S.d + (S.w + S.b))
  have hd : S.d ∈ s := by
    exact ⟨sub_le_self _ (add_nonneg S.thickness S.width.le),
      le_add_of_nonneg_right (add_nonneg S.thickness S.width.le)⟩
  have he (x : ℝ) : x ∈ s ↔ |x - S.d| ≤ S.w + S.b := by
    rw [abs_le]
    unfold s
    rw [Set.mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  obtain ⟨x, hx, hw⟩ := isCompact_Icc.exists_isMinOn ⟨_, hd⟩ hf.continuousOn
  exact (h x ((he x).mp hx)).trans_le
    (S.incident_floor hf fun y hy => hw ((he y).mpr hy))

theorem lit_pair {x y : ℝ → ℝ} {P N : FiniteMeasure (Segment W)}
    (h : aperture K U W x y P N) (hx : Continuous x) (hy : Continuous y)
    (hu : 0 < U) (hw : 0 < W)
    (hi : ∀ t, |t - S.d| ≤ S.w + S.b → |x t| < U ∧ |y t| < W) :
    0 < through P 0 W ∧ 0 < through N 0 W := by
  obtain ⟨⟨k, n, hk⟩, hb⟩ := h 0 W hw (by simp)
  have he (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : 0 < through (oriented P N σ) 0 W := by
    have hh := (hb k n hk σ hs).1.trans (hb k n hk σ hs).2
    have hc := ((edge_smooth U σ k).continuous.comp hx).mul
      ((window_smooth 0 W hk.2.1).continuous.comp hy)
    have ht (t : ℝ) (h₁ : |t - S.d| ≤ S.w + S.b) :
        0 < edge U σ k (x t) * window 0 W n (y t) := by
      obtain ⟨h₂, h₃⟩ := hi t h₁
      have h₄ : |σ * x t| < U := by
        rwa [abs_mul, show |σ| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
      have h₅ : 0 < U + σ * x t := by linarith [(abs_lt.mp h₄).1]
      have h₆ : (y t - 0) ^ 2 < W ^ 2 := by
        rw [sub_zero, sq_lt_sq, abs_of_pos hw]
        exact h₃
      unfold edge window
      exact mul_pos (pow_pos h₅ _) (pow_pos (lt_max_of_lt_left (sub_pos.mpr h₆)) _)
    have hp := (S.incident_positive hc ht).trans_le hh
    exact pos_of_mul_pos_right hp (by positivity)
  exact ⟨by simpa [oriented] using he 1 (Or.inl rfl),
    by simpa [oriented, show (-1 : ℝ) ≠ 1 by norm_num] using he (-1) (Or.inr rfl)⟩

theorem Flux.lit_of_steady (hs : F.steady K) (hr : |S.d| + S.w + S.b < S.R)
    (hq : |S.c| + |S.m| * (S.w + S.b) < S.Q) : F.lit := by
  have ht (t : ℝ) (h : |t - S.d| ≤ S.w + S.b) :
      |t| < S.R ∧ |S.sourceY t| < S.Q :=
    ⟨(S.source_bounds h).1.trans_lt hr, (S.source_bounds h).2.trans_lt hq⟩
  obtain ⟨hp, hn⟩ := lit_pair (aperture_x hs) continuous_id S.source_continuous S.span S.depth ht
  exact ⟨hp, hn, lit_pair (aperture_y hs) S.source_continuous continuous_id S.depth S.span
    (fun t h => (ht t h).symm)⟩

theorem aperture_bounds : ApertureTarget := by
  intro S K
  exact ⟨realized_flux, fun _ hg => Coefficients.regular_of_normalized hg,
    fun _ hs => ⟨aperture_x hs, aperture_y hs, Flux.lit_of_steady hs⟩⟩

end Fusion.Transport
