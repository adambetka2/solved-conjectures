module

public import Fusion.Geometry.FrameMap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory

variable {T : Rig} {c : Cell} {F G : Flux c} {q r s : Frame}
    {f g : Bank} {M H ε ρ σ x y : ℝ} {L : NNReal}

def position (c : Cell) (σ z : ℝ) : Segment c.Q :=
  ⟨trim c.Q (z/(σ*c.R)),abs_le.mp (trim_range c.depth.le _)⟩

theorem position_label (hs : |σ| = 1) (y : Segment c.Q) :
    position c σ (σ*c.R*y.val) = y := by
  have hn := abs_pos.mp (by rw [hs]; norm_num : 0 < |σ|)
  apply Subtype.ext
  change trim c.Q (_/_) = _
  rw [mul_div_cancel_left₀ _ (mul_ne_zero hn c.span.ne'),trim,min_eq_right y.property.2,
    max_eq_right y.property.1]

theorem position_step (c : Cell) (hs : |σ| = 1) (x y : ℝ) :
    |(position c σ x).val-(position c σ y).val| ≤ |x-y|/c.R := by
  have hf : LipschitzWith 1 (trim c.Q) :=
    (LipschitzWith.id.const_min c.Q).const_max (-c.Q)
  have hi := hf.dist_le_mul (x/(σ*c.R)) (y/(σ*c.R))
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_mul,hs,
    one_mul,abs_of_pos c.span] at hi
  exact hi

theorem recovery_pos (T : Rig) : 0 < recovery T :=
  lt_max_of_lt_right (one_div_pos.mpr T.c.depth)

def decodePlate (T : Rig) (σ : ℝ) (φ : ℝ → ℝ) : Prop :=
  LipschitzWith (recovery T).toNNReal φ ∧
  ∀ (F : Flux T.c) (μ : Landing T.c), T.exactFace σ F μ →
    ((oriented F.plus F.minus σ).map (fun z => σ*T.c.R*z.val)).map φ = μ.map Prod.snd

theorem decoder (hr : T.ready) (hs : |σ| = 1) :
    ∃ φ : ℝ → ℝ, decodePlate T σ φ := by
  obtain ⟨ha,hb⟩ := Rig.registered hr hs
  obtain ⟨a,_,hh,he⟩ := Hardware.ideal_map ha hb (Rig.radii hr).2
  let ψ := a ∘ position T.c σ
  have hu (z : Segment T.c.Q) : a z ∈ T.D.slab T.K T.V T.E.B σ := (ha.2.1 _ _ (hh z)).1
  have hi : LipschitzWith (recovery T).toNNReal ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hl := (Hardware.register_bounds hb (hu (position T.c σ x)) (hu (position T.c σ y))).1
    rw [he,he] at hl
    have hl' := hl.trans (position_step T.c hs x y)
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (recovery_pos T).le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    change |a _-a _| ≤ _
    have := T.c.span
    have := hb.1
    field_simp
    rw [le_div_iff₀ T.c.span] at hl'
    linarith only [hl']
  refine ⟨ψ,hi,?_⟩
  intro F μ hm
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map]
  rw [Measure.map_map hi.continuous.measurable (label_map _),← hm.1.1,
    Measure.map_map (hi.continuous.measurable.comp (label_map _)) measurable_fst]
  apply Measure.map_congr
  filter_upwards [hm.1.2,hm.2] with z hz ht
  change a (position T.c σ (σ*T.c.R*z.1.val)) = z.2
  rw [position_label hs]
  apply (Hardware.registration_order hb).injOn (hu _) (ha.2.1 _ _ hz).1
  exact (he _).trans ht.symm

theorem wall_decoder (T : Rig) (hs : |σ| = 1) :
    LipschitzWith (recovery T).toNNReal (fun x => x/(σ*T.c.Q)) ∧
      ∀ μ : FiniteMeasure (Segment T.c.R),
        (μ.map (fun x => σ*T.c.Q*x.val)).map (fun x => x/(σ*T.c.Q)) = μ.map Subtype.val := by
  have hh : LipschitzWith (recovery T).toNNReal (fun x => x/(σ*T.c.Q)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (recovery_pos T).le,← sub_div,abs_div,
      abs_mul,hs,one_mul,abs_of_pos T.c.depth]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ (1/T.c.Q)) (abs_nonneg _))
  refine ⟨hh,?_⟩
  intro μ
  have hn := abs_pos.mp (by rw [hs]; norm_num : 0 < |σ|)
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map]
  rw [Measure.map_map hh.continuous.measurable (label_map _)]
  apply Measure.map_congr
  exact ae_of_all _ fun x => mul_div_cancel_left₀ x.val (mul_ne_zero hn T.c.depth.ne')

theorem frame_decoder (hr : T.ready) :
    ∃ ψ : Bank, sensitive ψ (recovery T).toNNReal ∧
    ∀ (F : Flux T.c) (P : Camera T.c), T.exactCamera F P → send ψ (ideal F) = raw F P := by
  obtain ⟨a,ha,ha'⟩ := decoder hr abs_one
  obtain ⟨b,hb,hb'⟩ := decoder hr (by norm_num : |(-1:ℝ)| = 1)
  obtain ⟨hu,hu'⟩ := wall_decoder T abs_one
  obtain ⟨hv,hv'⟩ := wall_decoder T (by norm_num : |(-1:ℝ)| = 1)
  refine ⟨⟨a,b,_,_⟩,⟨ha,hb,hu,hv⟩,?_⟩
  intro F P hp
  have h₁ := ha' F P.up hp.2.2.1
  have h₂ := hb' F P.down hp.2.2.2
  have h₃ := hu' F.high
  have h₄ := hv' F.low
  norm_num [oriented] at h₁ h₂ h₃ h₄
  simp only [send,ideal,raw,one_mul,neg_mul,h₁,h₂,h₃,h₄]

end Fusion.Geometry.Imaging
