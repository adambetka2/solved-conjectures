module

public import Fusion.Transport.BandTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry Island Set

variable {S : Cell} {F : Flux S} {k θ α β σ δ : ℝ}

theorem Flux.band_mono (F : Flux S) (σ α β : ℝ) :
    F.openBand σ α β ≤ F.closedBand σ α β :=
  measureReal_mono (fun _ h => ⟨le_of_lt h.1,le_of_lt h.2⟩)

theorem Flux.open_lower (F : Flux S) (σ α β : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hu : ∀ t, f t ≤ 1) (hout : ∀ t, ¬(α < t ∧ t < β) → f t = 0) :
    trace (oriented F.plus F.minus σ) f ≤ F.openBand σ α β := by
  let P := oriented F.plus F.minus σ
  have he : MeasurableSet {y : Segment S.Q | α < y.val ∧ y.val < β} :=
    (measurableSet_lt measurable_const continuous_subtypeVal.measurable).inter
      (measurableSet_lt continuous_subtypeVal.measurable measurable_const)
  rw [openBand,← integral_indicator_one he]
  refine integral_mono (trace_integrable P hf) ((integrable_const (1:ℝ)).indicator he) fun y => ?_
  by_cases h : α < y.val ∧ y.val < β
  · rw [indicator_of_mem h]; exact hu _
  · rw [indicator_of_notMem h,hout y h]

theorem Flux.closed_upper (F : Flux S) (σ α β : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hl : ∀ t, 0 ≤ f t) (hin : ∀ t, α ≤ t → t ≤ β → f t = 1) :
    F.closedBand σ α β ≤ trace (oriented F.plus F.minus σ) f := by
  let P := oriented F.plus F.minus σ
  have he : MeasurableSet {y : Segment S.Q | α ≤ y.val ∧ y.val ≤ β} :=
    (measurableSet_le measurable_const continuous_subtypeVal.measurable).inter
      (measurableSet_le continuous_subtypeVal.measurable measurable_const)
  rw [closedBand,← integral_indicator_one he]
  refine integral_mono ((integrable_const (1:ℝ)).indicator he) (trace_integrable P hf) fun y => ?_
  by_cases h : α ≤ y.val ∧ y.val ≤ β
  · rw [indicator_of_mem h,hin y h.1 h.2]; exact le_rfl
  · rw [indicator_of_notMem h]; exact hl _

namespace Island

def sampleLabel (S : Cell) (k x : ℝ) : ℝ :=
  bentX k x (S.sourceY x) * bentY k x (S.sourceY x)

def sampleShare (S : Cell) (k θ σ x : ℝ) : ℝ :=
  curvedShare k θ S.R S.Q σ (bentX k x (S.sourceY x)) (bentY k x (S.sourceY x))

def strip (S : Cell) (k θ σ α β x : ℝ) : ℝ :=
  if α ≤ σ*sampleLabel S k x/S.R ∧ σ*sampleLabel S k x/S.R ≤ β then sampleShare S k θ σ x else 0

theorem label_continuous (S : Cell) (k : ℝ) : Continuous (sampleLabel S k) :=
  (S.bent_continuous k).fst.mul (S.bent_continuous k).snd

theorem strip_measurable (S : Cell) (k θ σ α β : ℝ) : Measurable (strip S k θ σ α β) := by
  have hm := ((continuous_const (y := σ)).mul (label_continuous S k)).div_const S.R
  exact Measurable.ite ((measurableSet_le measurable_const hm.measurable).inter
    (measurableSet_le hm.measurable measurable_const)) (S.curved_measurable k θ σ) measurable_const

theorem strip_range (ha : admissible S k θ) (hb : branch σ) (α β x : ℝ)
    (hx : |x - S.d| ≤ S.w+S.b) : 0 ≤ strip S k θ σ α β x ∧ strip S k θ σ α β x ≤ 1 := by
  unfold strip
  split
  · exact S.curved_at ha σ hb x hx
  · exact ⟨le_rfl,zero_le_one⟩

theorem strip_compare (ha : admissible S k θ) (hb : branch σ) (α β : ℝ) (hδ : 0 < δ) :
    S.bentBand k θ σ (α+δ) (β-δ) ≤ predicted S k θ σ (labelWindow S.R σ α β δ) ∧
    predicted S k θ σ (labelWindow S.R σ α β δ) ≤ S.bentBand k θ σ α β := by
  let f := labelWindow S.R σ α β δ
  let g (x : ℝ) := sampleShare S k θ σ x * f (sampleLabel S k x)
  have hg : Measurable g :=
    (S.curved_measurable k θ σ).mul ((label_smooth _ _ _ _ _).continuous.comp
      (label_continuous S k)).measurable
  have hu (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
      0 ≤ g x ∧ g x ≤ 1 ∧ strip S k θ σ (α+δ) (β-δ) x ≤ g x ∧ g x ≤ strip S k θ σ α β x := by
    let t := σ*sampleLabel S k x/S.R
    have hh : 0 ≤ sampleShare S k θ σ x ∧ sampleShare S k θ σ x ≤ 1 := S.curved_at ha σ hb x hx
    have hw := window_range α β δ t
    have hp : g x ≤ sampleShare S k θ σ x := mul_le_of_le_one_right hh.1 hw.2
    have hn : 0 ≤ g x := mul_nonneg hh.1 hw.1
    refine ⟨hn,hp.trans hh.2,?_,?_⟩
    · unfold strip
      split
      · next h => change _ ≤ sampleShare S k θ σ x * window α β δ t
                  rw [window_full hδ h.1 h.2,mul_one]
      · exact hn
    · unfold strip
      split
      · exact hp
      · next h =>
          have he : ¬(α < t ∧ t < β) := fun h' => h ⟨h'.1.le,h'.2.le⟩
          change sampleShare S k θ σ x * window α β δ t ≤ _
          rw [window_out hδ he,mul_zero]
  exact ⟨(S.incident_order (strip_measurable _ _ _ _ _ _) hg fun x hx =>
    ⟨(strip_range ha hb _ _ x hx).1,(hu x hx).2.2.1,(hu x hx).2.1⟩).2.1,
    (S.incident_order hg (strip_measurable _ _ _ _ _ _) fun x hx =>
    ⟨(hu x hx).1,(hu x hx).2.2.2,(strip_range ha hb _ _ x hx).2⟩).2.1⟩

end Island

end Fusion.Transport
