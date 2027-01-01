module

public import Fusion.Geometry.IdealCamera
public import Fusion.Geometry.StripPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

theorem part_range {q x : ℝ} (hq : 0 < q) (hx : |x| ≤ q) :
    part q x ∈ Icc 0 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have ha : -1 ≤ x/q := (le_div_iff₀ hq).mpr (by simpa using hl)
  have hb : x/q ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using hu)
  unfold part
  exact ⟨by linarith, by linarith⟩

theorem part_diff (q x y : ℝ) : part q x - part q y = (x-y)/(2*q) := by
  unfold part
  ring

theorem physical_grade (hr : T.ready) : grade (resistor T) := by
  let A := Survey.mk T.E.B T.E.B 0
  have hh := (Rig.registered hr abs_one).2
  have hc : Continuous (index T) :=
    continuous_iff_continuousAt.mpr fun y =>
      (T.E.B.register_rate y hr.2.2.2.2.1.1 _ _ _).continuousAt
  have hp : Continuous (projected T) := by unfold projected Survey.adjusted; fun_prop
  have hq := T.c.depth
  refine ⟨?_,?_,fun _ => part_range hq (trim_range hq.le _)⟩
  · have hi : Continuous (fun x => index T (projected T x)) := hc.comp hp
    unfold resistor part Geometry.trim
    fun_prop
  intro x y hxy
  have he : projected T x ≤ projected T y := by simp only [projected,Survey.adjusted]; gcongr
  have hf : index T (projected T x) ≤ index T (projected T y) :=
    (Hardware.registration_order hh).monotoneOn (A.adjusts hr.2.1 1 x) (A.adjusts hr.2.1 1 y) he
  unfold resistor part Geometry.trim
  gcongr

theorem projected_fixed {y : ℝ} (hy : y ∈ T.D.slab T.K T.V T.E.B 1) : projected T y = y := by
  have hb := (Survey.mk T.E.B T.E.B 0).adjust_error (y := y) 1 hy
  rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hb
  exact hb

theorem nominal {x y : ℝ} (hy : y ∈ T.D.slab T.K T.V T.E.B 1) (he : index T y = x)
    (hx : |x| ≤ T.c.Q) : resistor T y = part T.c.Q x := by
  rw [resistor,projected_fixed hy,he,Geometry.trim,min_eq_right (abs_le.mp hx).2,
    max_eq_right (abs_le.mp hx).1]

theorem grade_span (hr : T.ready) : physical T := by
  obtain ⟨hl,hm⟩ := Rig.registered hr abs_one
  have hq := (Rig.radii hr).2
  have hp := T.c.depth
  obtain ⟨a,ha,ha'⟩ := Hardware.ideal_contact hl (z := -T.c.Q)
    (by rw [abs_neg,abs_of_pos hp,hq])
  obtain ⟨b,hb,hb'⟩ := Hardware.ideal_contact hl (z := T.c.Q) (by rw [abs_of_pos hp,hq])
  obtain ⟨hu,hu',_⟩ := hl.2.1 _ _ ha
  obtain ⟨hv,hv',_⟩ := hl.2.1 _ _ hb
  have ho := (Hardware.registration_order hm).monotoneOn
  have hab : a < b := by
    by_contra! h
    have := ho hv hu h
    rw [ha',hb'] at this
    linarith
  have hsub : Icc a b ⊆ T.D.slab T.K T.V T.E.B 1 := Icc_subset_Icc hu.1 hv.2
  have he (y : ℝ) (hy : y ∈ Icc a b) : resistor T y = part T.c.Q (index T y) :=
    nominal (hsub hy) rfl (abs_le.mpr ⟨ha' ▸ ho hu (hsub hy) hy.1,hb' ▸ ho (hsub hy) hv hy.2⟩)
  refine ⟨physical_grade hr,a,b,hu',hv',hab,ha,hb,ha',hb',?_,?_,?_⟩
  · rw [he a ⟨le_rfl,hab.le⟩,index,ha',part,neg_div,div_self hp.ne']
    norm_num
  · rw [he b ⟨hab.le,le_rfl⟩,index,hb',part,div_self hp.ne']
    norm_num
  intro x hx y hy hxy
  rw [he x hx,he y hy,part_diff]
  have h := hm.2.2 _ (hsub hx) _ (hsub hy) hxy
  exact ⟨div_le_div_of_nonneg_right h.1 (by positivity),
    div_le_div_of_nonneg_right h.2 (by positivity)⟩

theorem exact_grade (hr : T.ready) (hf : T.exactFace 1 F μ) :
    ∀ᵐ z ∂(μ : Measure (Segment T.c.Q × ℝ)), resistor T z.2 = part T.c.Q z.1.val := by
  filter_upwards [hf.1.2,hf.2] with z hz he
  exact nominal ((Rig.registered hr abs_one).1.2.1 _ _ hz).1 he (abs_le.mpr z.1.property)

theorem grade_error (hr : T.ready) {x y : ℝ} (hx : |x| ≤ T.c.Q)
    (hy : T.D.reaches T.V T.E.B 1 x y) :
    |resistor T y - part T.c.Q x| ≤ T.D.labelError T.V/(2*T.c.Q) := by
  obtain ⟨hu,_,he⟩ := (Rig.registered hr abs_one).1.2.1 _ _ hy
  have hh : 0 ≤ T.D.labelError T.V := (abs_nonneg _).trans he
  have hq := T.c.depth
  rw [resistor,projected_fixed hu,part_diff,abs_div,abs_of_pos (by positivity : 0 < 2*T.c.Q),
    abs_sub_comm]
  exact div_le_div_of_nonneg_right (trim_margin hq.le
    (hx.trans (le_add_of_nonneg_right hh)) (by rw [abs_sub_comm]; exact he)) (by positivity)

theorem reception : StripReceiverTarget := by
  intro T hr
  refine ⟨grade_span hr,?_⟩
  intro F β ρ hb hp
  obtain ⟨P,hP⟩ := Rig.exact_camera hr F
  refine ⟨⟨P.up,hP.2.2.1⟩,?_,?_⟩
  · intro μ hm
    refine ⟨hm.1,physical_grade hr,?_⟩
    filter_upwards [exact_grade hr hm] with z hz
    rw [hz,sub_self,abs_zero]
    positivity
  intro μ r ε hμ hg _ he hb
  refine ⟨hμ,hg,?_⟩
  filter_upwards [hμ.2] with z hz
  exact (abs_sub_le _ (resistor T z.2) _).trans ((add_le_add
    (he _ ((Rig.registered hr abs_one).1.2.1 _ _ hz).1)
    (grade_error hr (abs_le.mpr z.1.property) hz)).trans hb)

end Fusion.Geometry.Strip
