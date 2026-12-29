module

public import Fusion.Geometry.FlightInput
public import Fusion.Geometry.FlightSupport
public import Fusion.Transport.LowExposure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

def small (l : ℝ) (z : Rect c) : ℝ :=
  if z.1.val*z.2.val ≤ l^2/2 then z.1.val^2+z.2.val^2 else 0

def density (k θ : ℝ) (u : Test) (z : Rect c) : ℝ :=
  Island.gain k θ z.1 z.2 * u (point z)

theorem small_int (l : ℝ) (F : Flux c) : Integrable (small l) (F.heat : Measure (Rect c)) := by
  let A := {z : Rect c | z.1.val*z.2.val ≤ l^2/2}
  have hm : MeasurableSet A := measurableSet_le
    (measurable_fst.subtypeVal.mul measurable_snd.subtypeVal) measurable_const
  have he : small (c := c) l = A.indicator (fun z => z.1.val^2+z.2.val^2) := by
    funext z
    simp [small,Set.indicator,A]
  rw [he]
  exact F.weighted_integrable.indicator hm

theorem density_int (ha : Island.admissible c k θ) (hu : Continuous u) (F : Flux c) :
    Integrable (density k θ u) (F.heat : Measure (Rect c)) := by
  have hm : Measurable (density (c := c) k θ u) := by
    have hu' : Measurable (fun z : Rect c => u (point z)) :=
      hu.measurable.comp (measurable_fst.subtypeVal.prodMk measurable_snd.subtypeVal)
    apply Measurable.mul _ hu'
    unfold Island.gain strength Geometry.normSq heightSq
    fun_prop
  have hx : Continuous (fun z : Rect c => u (point z)) :=
    hu.comp (continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal)
  refine (hx.abs.integrable_of_hasCompactSupport (μ := (F.heat : Measure (Rect c)))
    (HasCompactSupport.of_compactSpace _)).mono' hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,density,abs_mul,abs_of_pos (gain_pos ha z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (gain_range ha z).2

theorem cut_error (hb : B.contains c k θ) (hp : B.bounded P L) (z : Rect c) :
    |(1-window B z.1 z.2)*density k θ (P (k,θ)) z| ≤ L*small B.l z := by
  have hv := hb.2.2.2.1
  unfold small
  split
  next =>
    have hh := step_range (4*(z.1.val*z.2.val)/B.l^2-1)
    have hw : |1-window B z.1 z.2| ≤ 1 :=
      abs_le.mpr (by unfold window; constructor <;> linarith)
    rw [abs_mul,density,abs_mul,abs_of_pos (gain_pos hv z)]
    refine (mul_le_of_le_one_left (mul_nonneg (gain_pos hv z).le (abs_nonneg _)) hw).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (gain_range hv z).2).trans ?_)
    exact hp.2.2 k θ _ _ hv.1.le (by rw [← hb.1,← hb.2.1]; exact hv.2.1) hv.2.2.1
      hb.2.2.2.2.1 ((abs_le.mpr z.1.property).trans_eq hb.1)
      ((abs_le.mpr z.2.property).trans_eq hb.2.1)
  next h => simp [window_open (not_le.mp h).le]

variable {C : ℝ}

theorem point_error (hb : B.contains c k θ) (hp : B.bounded P L)
    (hw : |ω| ≤ B.Ω) (hβ : 0 ≤ β) (hC : 0 < C)
    (hc : ∀ z ∈ domain B.R B.Q B.Θ, budget B (fun p => primitive B (P p)) z ≤ C)
    (z : Rect c) :
    |moving k θ (swirl c k θ 1 β ω) (primitive B (P (k,θ))) z + β*density k θ (P (k,θ)) z| ≤
      C/(B.l^2/2)*(z.1.val^2+z.2.val^2) + β*L*small B.l z := by
  have hh := mul_le_mul_of_nonneg_left (cut_error hb hp z) hβ
  rw [← abs_of_nonneg hβ,← abs_mul,abs_of_nonneg hβ,← mul_assoc β L] at hh
  refine le_trans (le_of_eq ?_) ((abs_add_le ..).trans
    (add_le_add (slow_bound hb hw hp.1 hC hc z) hh))
  rw [transport_rate hb (slice_test hp.1 _)]
  unfold density
  congr 1
  ring

theorem balance_error (hb : B.contains c k θ) (ht : F.turns k θ 1 β ω B.Ω)
    (hp : B.bounded P L) (hC : 0 < C)
    (hc : ∀ z ∈ domain B.R B.Q B.Θ, budget B (fun p => primitive B (P p)) z ≤ C) :
    |β*bulk F k θ (P (k,θ))-action c k (P (k,θ))| ≤
      C/(B.l^2/2)*F.weighted + β*L*F.lowHeat B.l + C*(1-F.leader 1) := by
  let u := P (k,θ)
  let v := swirl c k θ 1 β ω
  let p := primitive B u
  have hu : ContDiff ℝ 2 u := slice_test hp.1 _
  obtain ⟨hi,he⟩ := ht.2.2.2 _ (primitive_test B hu)
  rw [input_path hb u] at he
  have hd := (density_int hb.2.2.2.1 hu.continuous F).const_mul β
  have h₁ := F.weighted_integrable.const_mul (C/(B.l^2/2))
  have h₂ := (small_int B.l F).const_mul (β*L)
  have hh : ‖∫ z, moving k θ v p z + β*density k θ u z ∂(F.heat : Measure (Rect c))‖ ≤
      ∫ z, C/(B.l^2/2)*(z.1.val^2+z.2.val^2) + β*L*small B.l z ∂(F.heat : Measure (Rect c)) :=
    norm_integral_le_of_norm_le (h₁.add h₂)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact point_error hb hp ht.2.2.1 ht.2.1 hC hc z)
  rw [Real.norm_eq_abs,integral_add hi hd,integral_const_mul,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul] at hh
  change |(∫ z, moving k θ v p z ∂(F.heat : Measure (Rect c))) + β*bulk F k θ u| ≤
    C/(B.l^2/2)*F.weighted + β*L*F.lowHeat B.l at hh
  have hl := outlet_loss hb (Flux.moving_total ht.2.2.2) hC hc
  change F.output p = action c k u + ∫ z, moving k θ v p z ∂(F.heat : Measure (Rect c)) at he
  change |F.output p| ≤ _ at hl
  change |β*bulk F k θ u-action c k u| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hl,abs_le.mp hh,he]

end Fusion.Geometry.Flight
