module

public import Fusion.Geometry.Opening

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Plate

open Set Real

variable {C : Plate} {R K a m N Z s t u v w M : ℝ}

def windowValue (C : Plate) (N Z s t m : ℝ) : ℝ :=
  (C.edge m N Z s t - C.η) * (C.plane m N Z s + s * m * t * C.edge m N Z s t + C.δ)

theorem last_edge (hK : R + |a| * C.Q < K) : C.product R K a C.Q := by
  have he := mul_le_mul_of_nonneg_right (neg_le_abs a) (C.shrinking.trans C.margin.le)
  exact ⟨C.margin, mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr C.margin.le)⟩

theorem window_interpolate (hs : |s| = 1) (ht : |t| = 1) (hn : |N| < C.D) (hz : |Z| < C.B)
    (hu : u ≤ m) (hv : m ≤ v) (hu' : C.base R ≤ C.windowValue N Z s t u)
    (hv' : C.base R ≤ C.windowValue N Z s t v) :
    C.base R ≤ C.windowValue N Z s t m := by
  rcases (hu.trans hv).eq_or_lt with he | he
  · rwa [le_antisymm (hv.trans he.ge) hu]
  have h₁ : 0 ≤ C.D - s * N := sub_nonneg.mpr (le_trans (le_abs_self _) (by
    rw [abs_mul, hs, one_mul]; exact hn.le))
  have h₂ : 0 ≤ C.B + t * Z := by
    have hh := neg_le_abs (t * Z)
    rw [abs_mul, ht, one_mul] at hh
    linarith
  have hh : (v - u) * C.windowValue N Z s t m - (v - m) * C.windowValue N Z s t u -
      (m - u) * C.windowValue N Z s t v =
      (C.D - s * N) * (C.B + t * Z) * (v - u) * (m - u) * (v - m) := by
    unfold windowValue plane edge shift
    rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;>
      rcases (abs_eq zero_le_one).mp ht with rfl | rfl <;> ring
  have h₃ := sub_nonneg.mpr hu
  have h₄ := sub_nonneg.mpr hv
  have h₅ := sub_pos.mpr he
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₅.le) h₃) h₄
  apply le_of_mul_le_mul_left _ h₅
  linarith only [hh,hp,mul_le_mul_of_nonneg_left hu' h₄,mul_le_mul_of_nonneg_left hv' h₃]

theorem tilt_window (hM : 0 ≤ M) (hm : |m| ≤ M) (hn : |N| < C.D) (hz : |Z| < C.B)
    (hK : ∀ a, |a| ≤ M → ∀ s, |s| = 1 → R + |a| * C.Q < C.plane a N Z s)
    (hc : ∀ a, |a| = M → C.aperture R a N Z) : C.aperture R m N Z := by
  intro s hs
  refine ⟨hK m hm s hs, ?_⟩
  intro t ht
  let f := fun a => C.edge a N Z s t
  have h₀ (a : ℝ) (ha : |a| ≤ M) : C.product R (C.plane a N Z s) (s * a * t) C.Q :=
    last_edge (by rw [signed_magnitude hs ht]; exact hK a ha s hs)
  rcases le_total C.Q (f m) with hq | hq
  · rw [min_eq_left hq]
    exact h₀ m hm
  rw [min_eq_right hq]
  have h₁ (a : ℝ) (ha : |a| = M) (hu : f a ≤ C.Q) :
      C.η < f a ∧ C.base R ≤ C.windowValue N Z s t a := by
    have he := (hc a ha s hs).2 t ht
    rw [min_eq_right hu] at he
    exact he
  have h₂ (a : ℝ) (ha : |a| ≤ M) (hu : f a = C.Q) :
      C.η < f a ∧ C.base R ≤ C.windowValue N Z s t a := by
    have he := h₀ a ha
    rw [← hu] at he
    exact he
  have ht' : Continuous f := by unfold f edge; fun_prop
  obtain ⟨hl,hr⟩ := abs_le.mp hm
  obtain ⟨u,hu,hu',hv⟩ : ∃ u, u ≤ m ∧ C.η < f u ∧ C.base R ≤ C.windowValue N Z s t u := by
    rcases le_total (f (-M)) C.Q with hq' | hq'
    · exact ⟨-M,hl,h₁ _ (by rw [abs_neg,abs_of_nonneg hM]) hq'⟩
    obtain ⟨u,⟨ha,hb⟩,he⟩ := intermediate_value_Icc' hl ht'.continuousOn
      (show C.Q ∈ Icc (f m) (f (-M)) from ⟨hq,hq'⟩)
    exact ⟨u,hb,h₂ u (abs_le.mpr ⟨ha, hb.trans hr⟩) he⟩
  obtain ⟨w,hw,hw',hy⟩ : ∃ w, m ≤ w ∧ C.η < f w ∧ C.base R ≤ C.windowValue N Z s t w := by
    rcases le_total (f M) C.Q with hq' | hq'
    · exact ⟨M,hr,h₁ _ (abs_of_nonneg hM) hq'⟩
    obtain ⟨w,⟨ha,hb⟩,he⟩ := intermediate_value_Icc hr ht'.continuousOn
      (show C.Q ∈ Icc (f m) (f M) from ⟨hq,hq'⟩)
    exact ⟨w,ha,h₂ w (abs_le.mpr ⟨hl.trans ha, hb⟩) he⟩
  refine ⟨?_, window_interpolate hs ht hn hz hu hw hv hy⟩
  unfold f edge at hu' hw'
  unfold f edge
  rcases le_total 0 (t * (s * C.D - N)) with ha | ha
  · linarith only [hw',mul_le_mul_of_nonneg_right hw ha]
  · linarith only [hu',mul_le_mul_of_nonpos_right hu ha]

end Fusion.Geometry.Plate
