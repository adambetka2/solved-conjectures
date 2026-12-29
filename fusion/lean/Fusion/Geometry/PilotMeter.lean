module

public import Fusion.Geometry.PilotBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

variable (a : Station W T D β C h)

include a

theorem Station.grade (hs : D.allowed s) : graded (blend β s.φ) :=
  blended hs.2 a.drive ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right a.allowed.2.2.2) a.scale)
    (by norm_num : (0:ℝ) ≤ 2)).trans a.room)

theorem Station.steady (s : State) (j : ℝ) : ∃ F, T.runs 1 β (s.ω+j) F :=
  (power_law.1 T a.cover.1 β (s.ω+j) a.drive.le).1

theorem Station.reading_range (hs : D.allowed s) (hf : T.runs 1 β (s.ω+j) F) :
    reading T β s F ∈ Icc (0:ℝ) 1 := by
  let f (z : ℝ) := blend β s.φ (part T.c.Q z)
  have he (z : ℝ) (hz : |z| ≤ T.c.Q) : f z ∈ Icc (0:ℝ) 1 :=
    (a.grade hs).interval (part_range T.c.depth hz)
  have hc : Continuous f := (a.grade hs).1.comp (by unfold part; fun_prop)
  change Transport.trace F.plus f ∈ Icc (0:ℝ) 1
  have hh := trace_mono F.plus (g := fun _ => 1) hc continuous_const (fun z hz => (he z hz).2)
  rw [trace_const,mul_one] at hh
  exact ⟨integral_nonneg (fun z => (he z (abs_le.mpr z.property)).1),
    hh.trans (captured (F.moving_total hf))⟩

theorem Station.reading_price (hs : D.allowed s) (hj : |j| ≤ D.I)
    (hf : T.runs 1 β (s.ω+j) F) :
    |β*(reading T β s F-base T β)-(signal T s+response T*j)| ≤ C/β := by
  have hh := (a.account _ F (offset_bounds hs hj) hf).2.2.2 D.c s.φ
    (le_add_of_nonneg_right a.allowed.2.2.2) hs.2
  rw [show signal T s+response T*j = response T*(s.ω+j)+share T s.φ by unfold signal; ring]
  exact hh

theorem Station.pilot_exists (hs : D.allowed s) (hη : 0 ≤ η) : ∃ y, D.pilot T β η s y := by
  choose F hf using a.steady s
  refine ⟨fun j => reading T β s (F j),?_⟩
  intro j _
  refine ⟨a.reading_range hs (hf j),F j,hf j,?_⟩
  rw [sub_self,abs_zero]
  exact div_nonneg hη a.drive.le

theorem Station.honest (hs : D.allowed s) (hp : D.deploy T β s j p) :
    calibrated T β (D.c+D.u) p.F p.μ p.r := by
  obtain ⟨_,hl,hg,he⟩ := hp
  refine ⟨hl,hg,?_⟩
  filter_upwards [he] with q hq
  let x := part T.c.Q q.1.val
  have hh : |s.φ x| ≤ D.c := (hs.2.2.2.2 _ (part_range T.c.depth (abs_le.mpr q.1.property))).1
  have hu : |blend β s.φ x-x| ≤ D.c/β := by
    rw [blend,add_sub_cancel_left,abs_div,abs_of_pos a.drive]
    exact div_le_div_of_nonneg_right hh a.drive.le
  exact (abs_sub_le _ (blend β s.φ x) _).trans ((add_le_add hq hu).trans_eq
    (by rw [add_div,add_comm]))

theorem Station.offset_record (hs : D.allowed s) (j : ℝ) (hg : shape D.u D.L ψ) :
    ∃ p, D.deploy T β s j p ∧ exact T p ∧
      right p.μ p.r = Transport.trace p.F.plus (fun z => blend β (s.φ+ψ) (part T.c.Q z)) := by
  obtain ⟨F,hF⟩ := a.steady s j
  obtain ⟨μ,hμ⟩ := ((reception T a.cover.1).2 F β 0 a.drive le_rfl).1
  let g := blend β (s.φ+ψ)
  have he : graded g := blended (added hs.2 hg) a.drive a.room
  let p : Trial T := ⟨F,μ,g ∘ resistor T⟩
  have hh := exact_grade a.cover.1 hμ
  have hf : ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)),
      |(g ∘ resistor T) z.2-blend β s.φ (part T.c.Q z.1.val)| ≤ D.u/β := by
    filter_upwards [hh] with q hq
    have hu := (hg.2.2.2 _ (part_range T.c.depth (abs_le.mpr q.1.property))).1
    rw [Function.comp_apply,hq]
    let t := part T.c.Q q.1.val
    rw [show g t-blend β s.φ t = ψ t/β by unfold g blend; rw [Pi.add_apply,add_div]; ring,
      abs_div,abs_of_pos a.drive]
    exact div_le_div_of_nonneg_right hu a.drive.le
  have hr : right μ (g ∘ resistor T) = Transport.trace F.plus (fun z => g (part T.c.Q z)) := by
    rw [right,deposit,landing_trace hμ.1 he.1]
    exact integral_congr_ae (hh.mono (fun _ hz => congrArg g hz))
  exact ⟨p,⟨hF,hμ.1,he.plate a.cover.1,hf⟩,⟨hμ,g,he,rfl⟩,hr⟩

theorem Station.exact_trial (hs : D.allowed s) (j : ℝ) :
    ∃ p, D.deploy T β s j p ∧ exact T p := by
  obtain ⟨ψ,hψ,_⟩ := a.grades D.u 0 (by rw [abs_zero]; exact a.allowed.2.2.2)
  obtain ⟨p,hp,he,_⟩ := a.offset_record hs j hψ
  exact ⟨p,hp,he⟩

theorem Station.production_charge (hs : D.allowed s) (hp : D.deploy T β s j p) :
    |right p.μ p.r - reading T β s p.F| ≤ D.u/β := by
  let g := blend β s.φ
  have hg := a.grade hs
  have hi := meter_integral p.μ hp.2.2.1 (f := id) continuous_id
    (M := 1) (fun x hx => by simpa [abs_of_nonneg hx.1] using hx.2)
  have hc : Continuous (part T.c.Q) := by unfold part; fun_prop
  have hj : Integrable (fun z : Segment T.c.Q × ℝ => g (part T.c.Q z.1.val))
      (p.μ : Measure (Segment T.c.Q × ℝ)) := by
    refine Integrable.of_bound (hg.1.comp (hc.comp
      (continuous_fst.subtypeVal))).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    have hx := hg.interval (part_range T.c.depth (abs_le.mpr z.1.property))
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hb : load p.μ ≤ 1 := (collected hp.2.1).2.le.trans (captured (p.F.moving_total hp.1))
  have hn := div_nonneg a.allowed.2.2.2 a.drive.le
  refine le_trans ?_ (mul_le_of_le_one_right hn hb)
  rw [right,deposit,reading,landing_trace hp.2.1 hg.1,←integral_sub hi hj,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hp.2.2.2] with z hz
  rw [Real.norm_eq_abs]
  exact hz

end Fusion.Geometry.Pilot
