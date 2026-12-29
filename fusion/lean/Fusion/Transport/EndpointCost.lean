module

public import Fusion.Transport.StreamHeat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Filter Topology Set Classical

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K d a b t A : ℝ} {E : Set ℝ}

theorem endpoint_rates (hd : 0 < d) (a b t : ℝ) :
    |deriv (window a b d) t| ≤ 8*(kernel a d t+kernel b d t)/d ∧
    |deriv (deriv (window a b d)) t| ≤ 76*(kernel a d t+kernel b d t)/d^2 := by
  have ha := kernel_pos a d t
  have hb := kernel_pos b d t
  have hm (h : 1/2 ≤ kernel a d t+kernel b d t) :
      |deriv (window a b d) t| ≤ 8*(kernel a d t+kernel b d t)/d ∧
      |deriv (deriv (window a b d)) t| ≤ 76*(kernel a d t+kernel b d t)/d^2 := by
    have hu := label_rates zero_lt_one (Or.inl rfl) hd a b t
    have he : labelWindow 1 1 a b d = window a b d := by funext z; simp [labelWindow]
    rw [he,one_mul] at hu
    constructor
    · refine hu.1.trans ?_
      field_simp
      linarith only [h]
    · refine hu.2.trans ?_
      field_simp
      linarith only [h]
  rcases le_or_gt |t-a| d with h | hl
  · exact hm ((kernel_half hd h).trans (le_add_of_nonneg_right hb.le))
  rcases le_or_gt |t-b| d with h | hr
  · exact hm ((kernel_half hd h).trans (le_add_of_nonneg_left ha.le))
  have he : ∃ c : ℝ, window a b d =ᶠ[𝓝 t] fun _ => c := by
    rcases lt_or_ge t a with h | h
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds h] with z hz
      exact window_out hd (fun h' => lt_asymm hz h'.1)
    rcases lt_or_ge b t with h' | h'
    · refine ⟨0,?_⟩
      filter_upwards [lt_mem_nhds h'] with z hz
      exact window_out hd (fun h'' => lt_asymm hz h''.2)
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hl
    rw [abs_of_nonpos (sub_nonpos.mpr h')] at hr
    refine ⟨1,?_⟩
    filter_upwards [lt_mem_nhds (show a+d < t by linarith only [hl]),
      gt_mem_nhds (show t < b-d by linarith only [hr])] with z hz hz'
    exact window_full hd hz.le hz'.le
  obtain ⟨c,hc⟩ := he
  rw [hc.deriv_eq,hc.deriv.deriv_eq,deriv_const',deriv_const']
  simp only [abs_zero]
  constructor <;> positivity

def Bracket (E : Set ℝ) (A a b : ℝ) : Prop :=
  Ioo a b ⊆ E ∧ E ∩ Icc (-A) A ⊆ Icc a b

theorem bracket_exists (A : ℝ) (he : OrdConnected E) : ∃ a b, Bracket E A a b := by
  let D := E ∩ Icc (-A) A
  by_cases hd : D.Nonempty
  · refine ⟨sInf D,sSup D,fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨y,hy,hyx⟩ := exists_lt_of_csInf_lt hd hx.1
      obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup hd hx.2
      exact he.out hy.1 hz.1 ⟨hyx.le,hxz.le⟩
    · have h₁ : BddBelow D := ⟨-A,fun _ h => h.2.1⟩
      have h₂ : BddAbove D := ⟨A,fun _ h => h.2.2⟩
      exact ⟨csInf_le h₁ hx,le_csSup h₂ hx⟩
  exact ⟨0,0,fun _ h => False.elim (lt_asymm h.1 h.2),fun x h => False.elim (hd ⟨x,h⟩)⟩

theorem Bracket.indicator (hb : Bracket E A a b) (hd : 0 < d) (ht : |t| ≤ A) :
    window a b d t ≤ (if t ∈ E then (1:ℝ) else 0) ∧
    (if t ∈ E then (1:ℝ) else 0) ≤ window a b d t+2*(kernel a d t+kernel b d t) := by
  have hw := window_range a b d t
  have h₁ := kernel_pos a d t
  have h₂ := kernel_pos b d t
  by_cases he : t ∈ E
  · rw [ite_eq_left he]
    obtain ⟨hl,hr⟩ := hb.2 ⟨he,abs_le.mp ht⟩
    refine ⟨hw.2,?_⟩
    rcases le_or_gt (a+d) t with hx | hx
    · rcases le_or_gt t (b-d) with hy | hy
      · rw [window_full hd hx hy]
        exact le_add_of_nonneg_right (by positivity)
      · have hh := kernel_half hd (show |t-b| ≤ d from abs_le.mpr ⟨by linarith,by linarith⟩)
        linarith only [hh,hw.1,h₁]
    have hh := kernel_half hd (show |t-a| ≤ d from abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [hh,hw.1,h₂]
  rw [ite_eq_right he,window_out hd (show ¬(a < t ∧ t < b) from fun h => he (hb.1 h))]
  exact ⟨le_rfl,by positivity⟩

theorem cut_trace {r : ℝ} (P : FiniteMeasure (Segment r)) (he : MeasurableSet E)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun z : Segment r => if f z ∈ E then (1:ℝ) else 0) (P : Measure (Segment r)) := by
  have hm : MeasurableSet {z : Segment r | f z ∈ E} :=
    he.preimage (hf.comp continuous_subtypeVal).measurable
  refine ((integrable_const (μ := (P : Measure (Segment r))) (1:ℝ)).indicator hm).congr
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : f z ∈ E
  · exact (indicator_of_mem (show z ∈ {u : Segment r | f u ∈ E} from hz) (fun _ => (1:ℝ))).trans
      (ite_eq_left hz).symm
  exact (indicator_of_notMem (show z ∉ {u : Segment r | f u ∈ E} from hz) (fun _ => (1:ℝ))).trans
    (ite_eq_right hz).symm

theorem Bracket.trace {r : ℝ} (hb : Bracket E A a b) (hd : 0 < d) (he : MeasurableSet E)
    (P : FiniteMeasure (Segment r)) {f : ℝ → ℝ} (hf : Continuous f)
    (hh : ∀ t, |t| ≤ r → |f t| ≤ A) :
    Fusion.Transport.trace P (fun z => window a b d (f z)) ≤
      Fusion.Transport.trace P (fun z => if f z ∈ E then 1 else 0) ∧
    Fusion.Transport.trace P (fun z => if f z ∈ E then 1 else 0) ≤
      Fusion.Transport.trace P (fun z => window a b d (f z))+
      2*(Fusion.Transport.trace P (fun z => kernel a d (f z))+
        Fusion.Transport.trace P (fun z => kernel b d (f z))) := by
  have hc : Continuous fun t => window a b d (f t) := (window_smooth _ _ _).continuous.comp hf
  have h₁ : Continuous fun t => kernel a d (f t) := (kernel_smooth _ _).continuous.comp hf
  have h₂ : Continuous fun t => kernel b d (f t) := (kernel_smooth _ _).continuous.comp hf
  have hi := cut_trace P he hf
  have hm (t : Segment r) := hb.indicator hd (hh t (abs_le.mpr t.property))
  refine ⟨integral_mono (trace_integrable P hc) hi (fun t => (hm t).1),?_⟩
  have hh' : Continuous fun t => 2*(kernel a d (f t)+kernel b d (f t)) :=
    continuous_const.mul (h₁.add h₂)
  rw [← trace_add P h₁ h₂,← trace_scale,← trace_add P hc hh']
  exact integral_mono hi (trace_integrable P (hc.add hh'))
    (fun t => (hm t).2)

theorem Bracket.output (hb : Bracket E (S.R*S.Q) a b) (hd : 0 < d) (he : MeasurableSet E)
    (F : Flux S) :
    F.output (carried (window a b d)) ≤ F.onLabels E ∧
    F.onLabels E ≤ F.output (carried (window a b d))+2*(F.output (focus a d)+F.output (focus b d)) := by
  have hr := abs_of_pos S.span
  have hq := abs_of_pos S.depth
  have h₁ := hb.trace hd he F.plus (continuous_const.mul continuous_id)
    (fun y hy => label_span hr.le hy)
  have h₂ := hb.trace hd he F.minus (continuous_const.mul continuous_id)
    (fun y hy => label_span (show |-S.R| ≤ S.R by rw [abs_neg,hr]) hy)
  have h₃ := hb.trace hd he F.high (continuous_id.mul continuous_const)
    (fun x hx => label_span hx hq.le)
  have h₄ := hb.trace hd he F.low (continuous_id.mul continuous_const)
    (fun x hx => label_span hx (show |-S.Q| ≤ S.Q by rw [abs_neg,hq]))
  refine ⟨add_le_add (add_le_add (add_le_add h₁.1 h₂.1) h₃.1) h₄.1,?_⟩
  refine (add_le_add (add_le_add (add_le_add h₁.2 h₂.2) h₃.2) h₄.2).trans_eq ?_
  simp only [Flux.output,focus,carried,Pi.mul_apply,id_eq]
  ring

theorem Rapid.cuts (p : Rapid S k θ Θ Ω K β d) (ht : F.turns k θ e β ω Ω)
    (he : MeasurableSet E) (hb : Bracket E (S.R*S.Q) a b) :
    let I := bentInput S k (fun x y => window a b d (x*y))
    let J := envelope S k a d+envelope S k b d
    I-J ≤ F.onLabels E ∧ F.onLabels E ≤ I+5*J := by
  have hh := abs_le.mp (p.band ht a b (window_smooth a b d)
    (fun t => (endpoint_rates p.width a b t).1) (fun t => (endpoint_rates p.width a b t).2))
  have hu := hb.output p.width he F
  dsimp only
  exact ⟨by linarith only [hu.1,hh.1],by linarith only [hu.2,hh.2,p.lift ht a,p.lift ht b]⟩

end Island

end Fusion.Transport
