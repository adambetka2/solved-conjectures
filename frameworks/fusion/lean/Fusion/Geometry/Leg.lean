module

public import Fusion.Geometry.Plate
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Plate

open Set

variable {C : Plate} {R v s t : ℝ} {U Y : ℝ → ℝ}

theorem chart_inverse (m N Z s U Y : ℝ) :
    coordinate m N Z 0 (x m N Z s U Y) (y m N Z s U Y) = s * U ∧
    stable m N Z 0 (x m N Z s U Y) (y m N Z s U Y) = Y := by
  unfold coordinate stable y x shift
  constructor <;> field_simp <;> ring

theorem extreme_ray (C : Plate) (R : ℝ) (ht : |t| = 1) : C.ray R (C.fast R) (C.outer t) := by
  have hQ := C.shrinking.trans C.margin.le
  refine ⟨by simp [fast], by simp [outer, abs_mul, ht, abs_of_nonneg hQ], ?_⟩
  intro r hr
  have hp := zero_lt_one.trans_le hr
  have h₁ : HasDerivAt (C.fast R) (R + C.δ) r := by
    unfold fast
    simpa only [mul_one] using (((hasDerivAt_id' r).const_mul (R + C.δ)).sub_const C.δ)
  have h₂ : HasDerivAt (C.outer t) (t * (-(C.Q - C.η) / r ^ 2)) r := by
    unfold outer
    simpa only [Pi.div_def, zero_mul, mul_one, zero_sub] using ((((hasDerivAt_const r (C.Q - C.η)).div
      (hasDerivAt_id' r) hp.ne').const_add C.η).const_mul t)
  refine ⟨h₁.differentiableAt, h₂.differentiableAt, ?_, ?_⟩
  · rw [h₁.deriv, fast, show r * (R + C.δ) - ((R + C.δ) * r - C.δ) = C.δ by ring,
      abs_of_nonneg C.growing]
  · rw [h₂.deriv, outer, show r * (t * (-(C.Q - C.η) / r ^ 2)) +
        t * (C.η + (C.Q - C.η) / r) = t * C.η by field_simp; ring,
      abs_mul, ht, one_mul, abs_of_nonneg C.shrinking]

theorem growing_bound (h : C.ray R U Y) (hv : 1 ≤ v) (hs : |s| = 1) :
    (s * R - C.δ) * v + C.δ ≤ s * U v := by
  let f (z : ℝ) := (s * U z - C.δ) / z
  have he (z : ℝ) (hz : z ∈ Ici (1 : ℝ)) :
      HasDerivAt f ((s * deriv U z * z - (s * U z - C.δ)) / z ^ 2) z := by
    have hp := zero_lt_one.trans_le hz
    simpa [f, Pi.div_def] using ((((h.2.2 z hz).1.hasDerivAt.const_mul s).sub_const
      C.δ).div (hasDerivAt_id' z) hp.ne')
  have hm : MonotoneOn f (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz => (he z hz).continuousAt.continuousWithinAt)
      (fun z hz => (he z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' := interior_subset hz
    rw [(he z hz').deriv]
    apply div_nonneg _ (sq_nonneg _)
    have h₀ : |s * (z * deriv U z - U z)| ≤ C.δ := by
      rw [abs_mul, hs, one_mul]
      exact (h.2.2 z hz').2.2.1
    linarith [(abs_le.mp h₀).1]
  have h₁ := hm (mem_Ici.mpr le_rfl) hv hv
  dsimp [f] at h₁
  rw [h.1, div_one, le_div_iff₀ (zero_lt_one.trans_le hv)] at h₁
  linarith

theorem shrinking_bound (h : C.ray R U Y) (hv : 1 ≤ v) (ht : |t| = 1) :
    (t * Y v - C.η) * v ≤ C.Q - C.η := by
  let f (z : ℝ) := (C.η - t * Y z) * z
  have he (z : ℝ) (hz : z ∈ Ici (1 : ℝ)) :
      HasDerivAt f (-(t * deriv Y z) * z + (C.η - t * Y z)) z := by
    simpa [f, Pi.mul_def] using ((((h.2.2 z hz).2.1.hasDerivAt.const_mul t).const_sub
      C.η).mul (hasDerivAt_id' z))
  have hm : MonotoneOn f (Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz => (he z hz).continuousAt.continuousWithinAt)
      (fun z hz => (he z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' := interior_subset hz
    rw [(he z hz').deriv]
    have h₀ : |t * (z * deriv Y z + Y z)| ≤ C.η := by
      rw [abs_mul, ht, one_mul]
      exact (h.2.2 z hz').2.2.2
    linarith [(abs_le.mp h₀).2]
  have h₁ := hm (mem_Ici.mpr le_rfl) hv hv
  have h₂ : t * Y 1 ≤ C.Q := by
    apply (le_abs_self _).trans
    rw [abs_mul, ht, one_mul]
    exact h.2.1
  dsimp [f] at h₁
  linarith

theorem ray_bounds (h : C.ray R U Y) (hv : 1 ≤ v) :
    (R - C.δ) * v + C.δ ≤ U v ∧ U v ≤ C.fast R v ∧ |Y v| ≤ C.Q := by
  have hp := growing_bound h hv (s := 1) (by simp)
  have hn := growing_bound h hv (s := -1) (by simp)
  have hy := shrinking_bound h hv (t := 1) (by simp)
  have hz := shrinking_bound h hv (t := -1) (by simp)
  unfold fast
  have hQ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr C.margin.le)
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
  · apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hv)
    linarith
  · apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hv)
    linarith

theorem extreme_projection (hs : |s| = 1) (hy : |v| ≤ C.Q) (m : ℝ) :
    |s * m * v| ≤ |m| * C.Q := by
  rw [abs_mul, abs_mul, hs, one_mul]
  exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)

theorem signed_position (hs : |s| = 1) (m N Z u z : ℝ) :
    (1 + m ^ 2) * (s * x m N Z s u z) = u - s * m * z - s * shift m N Z := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;> unfold x <;> field_simp
  ring

theorem on_plane (hs : |s| = 1) {m N Z u z : ℝ} :
    x m N Z s u z = s * C.D ↔ u - s * m * z = C.plane m N Z s := by
  have hp := signed_position hs m N Z u z
  unfold plane
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · constructor
    · intro he
      rw [he] at hp
      linarith
    · intro he
      apply mul_left_cancel₀ (by positivity : 1 + m ^ 2 ≠ 0)
      linarith
  · constructor
    · intro he
      rw [he] at hp
      linarith
    · intro he
      apply mul_left_cancel₀ (by positivity : 1 + m ^ 2 ≠ 0)
      linarith

theorem between_planes (hs : |s| = 1) {m N Z u z : ℝ} :
    |x m N Z s u z| < C.D ↔
      -C.plane m N Z (-s) < u - s * m * z ∧ u - s * m * z < C.plane m N Z s := by
  have h := signed_position hs m N Z u z
  rw [← show |s * x m N Z s u z| = |x m N Z s u z| by rw [abs_mul, hs, one_mul], abs_lt]
  have hp : 0 < 1 + m ^ 2 := by positivity
  unfold plane
  apply and_congr <;> rw [← mul_lt_mul_iff_right₀ hp] <;> constructor <;> intro hj <;> linarith

theorem first_arrival {m N Z : ℝ} (hR : C.δ < R) (hs : |s| = 1)
    (hK : R + |m| * C.Q < C.plane m N Z s)
    (hK' : R + |m| * C.Q < C.plane m N Z (-s)) (h : C.ray R U Y) :
    ∃ v : ℝ, 1 < v ∧ (∀ r ∈ Ico 1 v, |x m N Z s (U r) (Y r)| < C.D) ∧
      x m N Z s (U v) (Y v) = s * C.D := by
  let K := C.plane m N Z s
  let f (z : ℝ) := U z - s * m * Y z
  have hp := C.growing.trans_lt hR
  have hQ := C.shrinking.trans C.margin.le
  have hmq := mul_nonneg (abs_nonneg m) hQ
  have hk : 0 < K := (add_pos_of_pos_of_nonneg hp hmq).trans hK
  let b := 1 + (K + |m| * C.Q) / (R - C.δ)
  have hδ := sub_pos.mpr hR
  have hb : 1 ≤ b := le_add_of_nonneg_right (div_nonneg (by positivity) hδ.le)
  have hstart : f 1 < K := by
    have hu := abs_le.mp (extreme_projection hs h.2.1 m)
    dsimp [f, K]
    rw [h.1]
    linarith
  have hend : K ≤ f b := by
    obtain ⟨hl, _, hy⟩ := ray_bounds h hb
    have hu := abs_le.mp (extreme_projection hs hy m)
    have he : (R - C.δ) * b = (R - C.δ) + (K + |m| * C.Q) := by
      unfold b
      field_simp
    dsimp [f]
    linarith
  have hcont : ContinuousOn f (Icc 1 b) := by
    intro z hz
    obtain ⟨hu, hy, _⟩ := h.2.2 z hz.1
    exact (hu.continuousAt.sub (continuousAt_const.mul hy.continuousAt)).continuousWithinAt
  have he : IsClosed (Icc 1 b ∩ f ⁻¹' Ici K) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨v, hmin⟩ := (isCompact_Icc.of_isClosed_subset he inter_subset_left).exists_isLeast
    ⟨b, ⟨hb, le_rfl⟩, hend⟩
  have hv := hmin.1.1
  have hfv : K ≤ f v := hmin.1.2
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hv.1
    (hcont.mono (Icc_subset_Icc_right hv.2)) (show K ∈ Icc (f 1) (f v) from ⟨hstart.le, hfv⟩)
  have hvw : v ≤ w := hmin.2 ⟨⟨hw.1, hw.2.trans hv.2⟩, hfw.ge⟩
  have hit : f v = K := (congrArg f (hvw.antisymm hw.2)).trans hfw
  refine ⟨v, hv.1.lt_of_ne (fun heq => hstart.ne ((congrArg f heq).trans hit)), ?_,
    (on_plane hs).mpr hit⟩
  intro r hr
  apply (between_planes hs).mpr
  constructor
  · obtain ⟨hl, _, hy⟩ := ray_bounds h hr.1
    have hu := abs_le.mp (extreme_projection hs hy m)
    have hbase := mul_le_mul_of_nonneg_left hr.1 hδ.le
    linarith
  · exact lt_of_not_ge (fun hge =>
      hr.2.not_ge (hmin.2 ⟨⟨hr.1, hr.2.le.trans hv.2⟩, hge⟩))

end Fusion.Geometry.Plate
