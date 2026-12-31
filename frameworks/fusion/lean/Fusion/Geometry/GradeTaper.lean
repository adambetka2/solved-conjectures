module

public import Fusion.Geometry.PilotGrade

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Pilot

open Set Real Transport Island

open MeasureTheory CellTest Strip

variable {W : ScanRange} {T : Rig} {D : Limits} {s : State} {p : Trial T} {F : Flux T.c}
    {β η j C L h x y z u b : ℝ} {φ ψ : ℝ → ℝ}

def taper (W : ScanRange) (x : ℝ) : ℝ :=
  smoothTransition (4*W.R*x*(1-x)/W.l)

def available (W : ScanRange) (L : ℝ) : Prop :=
  ∀ c q, |q| ≤ c → ∃ φ, shape c L φ ∧ ∀ T, W.covers T → share T φ = q

theorem taper_smooth (W : ScanRange) : ContDiff ℝ 2 (taper W) :=
  smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)).div_const _)

theorem taper_full (hw : W.valid) (ht : W.covers T) (hx : |x-T.c.d| ≤ T.c.w+T.c.b) :
    taper W (part (T.c.R*T.c.Q) (sampleLabel T.c T.E.B.k x)) = 1 := by
  obtain ⟨_,hr,hq,_,_,hp,_⟩ := ht
  obtain ⟨ha,hb,hc,hd⟩ := hp x hx
  let X := bentX T.E.B.k x (T.c.sourceY x)
  let Y := bentY T.E.B.k x (T.c.sourceY x)
  have hl := hw.2.2.2.2.1
  have hr' := T.c.span
  have hq' := T.c.depth
  have hh : 0 ≤ X*Y := mul_nonneg (hl.le.trans ha) (hl.le.trans hc)
  have hu : X*Y ≤ (T.c.R-W.l)*T.c.Q :=
    mul_le_mul (le_sub_iff_add_le.mpr hb) (by linarith only [hd,hl] : Y ≤ T.c.Q)
      (hl.le.trans hc) (by linarith only [hb,ha,hl])
  let t := part (T.c.R*T.c.Q) (X*Y)
  have ht₁ : 1/2 ≤ t := by
    unfold t part
    linarith only [div_nonneg hh (mul_pos hr' hq').le]
  have ht₂ : W.l ≤ 2*T.c.R*(1-t) := by
    unfold t part
    field_simp
    linarith only [hu]
  apply smoothTransition.one_of_one_le
  rw [le_div_iff₀ hl,one_mul,←hr]
  change W.l ≤ 4*T.c.R*t*(1-t)
  have hv := mul_le_mul_of_nonneg_right ht₁ (hl.le.trans ht₂)
  linarith only [hv,ht₂]

theorem taper_input (hw : W.valid) (ht : W.covers T) (b : ℝ) :
    share T (fun x => b*taper W x) = b := by
  have hc : Continuous (part (T.c.R*T.c.Q)) := by unfold part; fun_prop
  have hm := (taper_smooth W).continuous.comp (hc.comp (label_continuous T.c T.E.B.k))
  refine Eq.trans ?_ (T.c.incident_const b)
  refine T.c.incident_congr (continuous_const.mul hm) continuous_const ?_
  intro x hx
  change b*taper W (part _ (sampleLabel _ _ x)) = b
  rw [taper_full hw ht hx,mul_one]

theorem grade_family (hw : W.valid) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → available W L := by
  have hc := taper_smooth W
  have hd : ContDiff ℝ 1 (deriv (taper W)) := hc.deriv'
  obtain ⟨U,hu⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv (by decide)).continuousOn
  obtain ⟨V,hv⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hd.continuous_deriv (by decide)).continuousOn
  refine ⟨max 1 (max U V),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L hl c q hq
  have hu' := (le_max_of_le_right (le_max_left U V) : U ≤ max 1 (max U V)).trans hl
  have hv' := (le_max_of_le_right (le_max_right U V) : V ≤ max 1 (max U V)).trans hl
  have he : deriv (fun z => q*taper W z) = fun z => q*deriv (taper W) z :=
    funext fun _ => deriv_const_mul q (hc.differentiable (by decide) _)
  have hn := (abs_nonneg _).trans hq
  refine ⟨fun z => q*taper W z,⟨contDiff_const.mul hc,by simp [taper],by simp [taper],?_⟩,
    fun _ h => taper_input hw h q⟩
  intro x hx
  rw [he,deriv_const_mul q (hd.differentiable (by decide) _),abs_mul,abs_mul,abs_mul]
  have h₁ : |deriv (taper W) x| ≤ L := by simpa using (hu x hx).trans hu'
  have h₂ : |deriv (deriv (taper W)) x| ≤ L := by simpa using (hv x hx).trans hv'
  refine ⟨(mul_le_of_le_one_right (abs_nonneg _) ?_).trans hq,
    mul_le_mul hq h₁ (abs_nonneg _) hn,mul_le_mul hq h₂ (abs_nonneg _) hn⟩
  unfold taper
  rw [abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

theorem share_add (T : Rig) (hf : Continuous φ) (hg : Continuous ψ) :
    share T (φ+ψ) = share T φ + share T ψ := by
  have hc : Continuous (part (T.c.R*T.c.Q)) := by unfold part; fun_prop
  have hb := hc.comp (label_continuous T.c T.E.B.k)
  exact T.c.incident_add (hf.comp hb) (hg.comp hb)

theorem share_bound (ht : T.ready) (hf : shape b L φ) : |share T φ| ≤ b := by
  have hc : Continuous (part (T.c.R*T.c.Q)) := by unfold part; fun_prop
  let f (z : ℝ) := φ (part (T.c.R*T.c.Q) (sampleLabel T.c T.E.B.k z))
  have hh : Continuous f := hf.1.continuous.comp (hc.comp (label_continuous T.c T.E.B.k))
  have he (z : ℝ) (hz : |z-T.c.d| ≤ T.c.w+T.c.b) : -b ≤ f z ∧ f z ≤ b := by
    obtain ⟨hx,hy⟩ := (Rig.admissible ht).2.2.2 z hz
    have hd := part_range (x := sampleLabel T.c T.E.B.k z) (mul_pos T.c.span T.c.depth)
    refine abs_le.mp (hf.2.2.2 _ (hd ?_)).1
    rw [sampleLabel,abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) T.c.span.le
  change |T.c.incident f| ≤ b
  rw [abs_le]
  exact ⟨(T.c.incident_const (-b)).symm.le.trans (T.c.incident_compare (f := fun _ => -b) continuous_const hh
      (fun z hz => (he z hz).1)),
    (T.c.incident_compare (g := fun _ => b) hh continuous_const (fun z hz => (he z hz).2)).trans_eq
      (T.c.incident_const b)⟩

end Fusion.Geometry.Pilot
