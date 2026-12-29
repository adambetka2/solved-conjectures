module

public import Fusion.Geometry.StripGrade
public import Fusion.Transport.LabelMoment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {M : ℝ} {f : ℝ → ℝ}

def observed (F : Flux c) (f : ℝ → ℝ) : ℝ :=
  F.output (Island.carried (fun z => f (part (c.R*c.Q) z)))

def ideal (F : Flux c) : ℝ := trace F.plus (part c.Q)

theorem collected (h : T.D.lands T.V T.E.B 1 F μ) :
    Measure.map Prod.fst (μ : Measure (Segment T.c.Q × ℝ)) = (F.plus : Measure (Segment T.c.Q)) ∧
    load μ = load F.plus := by
  have he : Measure.map Prod.fst (μ : Measure (Segment T.c.Q × ℝ)) =
      (F.plus : Measure (Segment T.c.Q)) := by simpa [oriented] using h.1
  refine ⟨he,?_⟩
  rw [load,load,Measure.real,Measure.real,←he,Measure.map_apply measurable_fst MeasurableSet.univ]
  rfl

theorem landing_trace (h : T.D.lands T.V T.E.B 1 F μ) (hf : Continuous f) :
    trace F.plus (fun y => f (part T.c.Q y)) =
      ∫ z : Segment T.c.Q × ℝ, f (part T.c.Q z.1.val) ∂(μ : Measure (Segment T.c.Q × ℝ)) := by
  have hc : Continuous (fun z : Segment T.c.Q => f (part T.c.Q z.val)) := by
    unfold part
    fun_prop
  rw [trace,←(collected h).1,integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]

theorem ideal_right (hr : T.ready) (hf : T.exactFace 1 F μ) : right μ (resistor T) = ideal F := by
  refine Eq.trans ?_ (landing_trace (f := id) hf.1 continuous_id).symm
  exact integral_congr_ae (exact_grade hr hf)

theorem meter_integral (μ : Landing c) (hg : grade r) (hf : Continuous f)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M) :
    Integrable (fun z : Segment c.Q × ℝ => f (r z.2)) (μ : Measure (Segment c.Q × ℝ)) :=
  Integrable.of_bound (hf.comp (hg.1.comp continuous_snd)).aestronglyMeasurable M
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _ (hg.2.2 z.2))

theorem face_cost (h : calibrated T β ρ F μ r) (hf : Continuous f)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ |x-y|) :
    |deposit μ r f - trace F.plus (fun y => f (part T.c.Q y))| ≤ ρ/β*load F.plus := by
  have hq := T.c.depth
  have hi : Integrable (fun z : Segment T.c.Q × ℝ => f (part T.c.Q z.1.val))
      (μ : Measure (Segment T.c.Q × ℝ)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold part; fun_prop))
      M (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb _ (part_range hq (abs_le.mpr z.1.property))
  rw [deposit,landing_trace h.1 hf,←integral_sub (meter_integral μ h.2.1 hf hb) hi,
    ← Real.norm_eq_abs,← (collected h.1).2]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [h.2.2] with z hz
  rw [Real.norm_eq_abs]
  exact (hl _ (h.2.1.2.2 z.2) _ (part_range hq (abs_le.mpr z.1.property))).trans hz

theorem split_missing {F : Flux c} (hf : F.total = 1) :
    1-load F.plus = load F.minus + load F.high + load F.low := by
  rw [←hf,Flux.total,Flux.escape]
  ring

theorem captured {F : Flux c} (hf : F.total = 1) : load F.plus ≤ 1 :=
  sub_nonneg.mp ((split_missing hf).symm ▸
    (add_nonneg (add_nonneg (load_nonneg F.minus) (load_nonneg F.high)) (load_nonneg F.low)))

theorem missed_cost {c : Cell} (F : Flux c) (hf : F.total = 1)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M) :
    |trace F.plus (fun y => f (part c.Q y)) - observed F f| ≤ M*(1-load F.plus) := by
  have hr := c.span
  have hq := c.depth
  let g (x y : ℝ) := f (part (c.R*c.Q) (x*y))
  have hg (x y : ℝ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) : |g x y| ≤ M :=
    hb _ (part_range (mul_pos hr hq) (by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hr.le))
  have hp : (fun y => f (part c.Q y)) = g c.R := by
    funext y
    unfold g part
    rw [mul_div_mul_left _ _ hr.ne']
  have he : observed F f = trace F.plus (g c.R) + trace F.minus (g (-c.R)) +
      trace F.high (fun x => g x c.Q) + trace F.low (fun x => g x (-c.Q)) := rfl
  have hn := trace_bound F.minus (fun y hy => hg (-c.R) y (by rw [abs_neg,abs_of_pos hr]) hy)
  have hh := trace_bound F.high (fun x hx => hg x c.Q hx (abs_of_pos hq).le)
  have hl := trace_bound F.low (fun x hx => hg x (-c.Q) hx (by rw [abs_neg,abs_of_pos hq]))
  rw [hp,he,abs_sub_comm,sub_eq_iff_eq_add'.mpr
      (show _ = trace F.plus (g c.R) + (trace F.minus (g (-c.R)) +
        trace F.high (fun x => g x c.Q) + trace F.low (fun x => g x (-c.Q))) from
          by simp only [add_assoc]),split_missing hf,mul_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hn hh)) hl)

theorem circuit_cost (h : calibrated T β ρ F μ r) (ht : F.total = 1) (hf : Continuous f)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ M)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |f x-f y| ≤ |x-y|) :
    |deposit μ r f - observed F f| ≤ ρ/β*load F.plus+M*(1-load F.plus) :=
  (abs_sub_le _ _ _).trans (add_le_add (face_cost h hf hb hl) (missed_cost F ht hb))

theorem split_output {v : Flow T.c} (hf : F.movingSteady T.E.B.k T.E.θ v) :
    observed F id = part (T.c.R*T.c.Q) F.labelMoment ∧
    observed F (fun x => 1-x) = 1 - part (T.c.R*T.c.Q) F.labelMoment := by
  let A := T.c.R*T.c.Q
  let g : Test := fun x => x.1*x.2
  have hc : Continuous g := continuous_fst.mul continuous_snd
  have hh (p s : ℝ) (u : ℝ → ℝ)
      (he : ∀ x, u (part A x) = p+s*x) :
      observed F u = p+s*F.labelMoment := by
    have hu : Island.carried (fun z => u (part A z)) = (fun _ => p) + s • g :=
      funext fun _ => he _
    unfold observed
    rw [hu,F.output_add (u := fun _ => p) (v := s • g) continuous_const (continuous_const.mul hc),
      F.moving_const hf,F.output_scale]
    rfl
  constructor
  · rw [hh (1/2) (1/(2*A)) id (by intro x; simp only [id_eq,part]; ring)]
    unfold A part
    ring
  rw [hh (1/2) (-(1/(2*A))) (fun x => 1-x) (by intro x; unfold part; ring)]
  unfold A part
  ring

theorem end_powers {v : Flow T.c} (hf : F.movingSteady T.E.B.k T.E.θ v) (h : calibrated T β ρ F μ r) :
    let p := load F.plus
    let v := part (T.c.R*T.c.Q) F.labelMoment
    0 ≤ right μ r ∧ 0 ≤ left μ r ∧ right μ r + left μ r = p ∧ p ≤ 1 ∧
    |right μ r - v| ≤ ρ/β*p+(1-p) ∧ |left μ r - (1-v)| ≤ ρ/β*p+(1-p) := by
  let g := fun x : ℝ => 1-x
  have hr (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |id x| ≤ 1 := by
    simpa [abs_of_nonneg hx.1] using hx.2
  have hl (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |g x| ≤ 1 :=
    (abs_of_nonneg (sub_nonneg.mpr hx.2)).le.trans (sub_le_self _ hx.1)
  have hc : Continuous g := continuous_const.sub continuous_id
  have hb := F.moving_total hf
  have hs := circuit_cost h hb continuous_id hr (fun _ _ _ _ => le_rfl)
  have ht := circuit_cost h hb hc hl (fun x _ y _ => by
    rw [show g x-g y = y-x by unfold g; ring,abs_sub_comm])
  rw [(split_output hf).1,one_mul] at hs
  rw [(split_output hf).2,one_mul] at ht
  refine ⟨integral_nonneg (fun z => (h.2.1.2.2 z.2).1),
    integral_nonneg (fun z => sub_nonneg.mpr (h.2.1.2.2 z.2).2),?_,captured hb,hs,ht⟩
  rw [right,left,deposit,deposit,←integral_add (meter_integral μ h.2.1 continuous_id hr)
    (meter_integral μ h.2.1 hc hl),←(collected h.1).2]
  simp [load,g]

end Fusion.Geometry.Strip
