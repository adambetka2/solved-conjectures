module

public import Fusion.Transport.ContactPrice
public import Fusion.Transport.DriftPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ ν a m : ℝ} {v w : Flow S} {u : Test}
  {ψ : Rect S → ℝ} {f : Marks S}

theorem log_floor (ha : admissible S k θ) (hw : limited w ν)
    (hu : ContDiff ℝ 2 u) (hn : ∀ z, moving k θ w u z ≤ 0) (ha' : 0 < a)
    (he : a • f.exponential ≤ Marks.restrict S hu.continuous) :
    ∀ z : Rect S, a*exp (-‖f‖)/2 < u (point z) := by
  let d := a*exp (-‖f‖)
  have hlo := Marks.exp_mono (Marks.below f)
  have hl : Marks.uniform S d ≤ Marks.restrict S hu.continuous :=
    ⟨⟨fun y => (mul_le_mul_of_nonneg_left (hlo.1.1 y) ha'.le).trans (he.1.1 y),
      fun y => (mul_le_mul_of_nonneg_left (hlo.1.2 y) ha'.le).trans (he.1.2 y)⟩,
      ⟨fun x => (mul_le_mul_of_nonneg_left (hlo.2.1 x) ha'.le).trans (he.2.1 x),
      fun x => (mul_le_mul_of_nonneg_left (hlo.2.2 x) ha'.le).trans (he.2.2 x)⟩⟩
  have hb : edgeFloor S (u+(fun _ => -d)) :=
    ⟨fun y => ⟨sub_nonneg.mpr (hl.1.1 y),sub_nonneg.mpr (hl.1.2 y)⟩,
      fun x => ⟨sub_nonneg.mpr (hl.2.1 x),sub_nonneg.mpr (hl.2.2 x)⟩⟩
  have hg (z : Rect S) : (movingLaw ha hw).run (u+(fun _ => -d)) z ≤ 0 := by
    change moving k θ w (u+(fun _ => -d)) z ≤ 0
    rw [moving_add k θ w hu contDiff_const,moving_const,add_zero]
    exact hn z
  intro z
  exact lt_of_lt_of_le (half_lt_self (by positivity))
    (sub_nonneg.mp (box_floor (hu.add contDiff_const) hb hg z))

theorem log_marks (hs : F.movingSteady k θ v) (hu : ContDiff ℝ 2 u) (hm : 0 < m)
    (ha : 0 < a) (he : a • f.exponential ≤ Marks.restrict S hu.continuous)
    (hl : ∀ z : Rect S, m < u (point z)) :
    log a+F.score f ≤ F.output (fun p => safeLog m (u p)) := by
  have h {b : ℝ} (z : Rect S) (hx : a*exp b ≤ u (point z)) :
      log a+b ≤ safeLog m (u (point z)) := by
    rw [safeLog,level_eq hm (hl z).le,le_log_iff_exp_le (hm.trans (hl z)),exp_add,exp_log ha]
    exact hx
  have hx := neg_le_self S.span.le
  have hy := neg_le_self S.depth.le
  have hb : Marks.uniform S (log a)+f ≤
      Marks.restrict S ((safeLog_smooth hm).continuous.comp hu.continuous) :=
    ⟨⟨fun y => h (⟨S.R,hx,le_rfl⟩,y) (he.1.1 y),
      fun y => h (⟨-S.R,le_rfl,hx⟩,y) (he.1.2 y)⟩,
      ⟨fun x => h (x,⟨S.Q,hy,le_rfl⟩) (he.2.1 x),
       fun x => h (x,⟨-S.Q,le_rfl,hy⟩) (he.2.2 x)⟩⟩
  have hh := F.score_mono hb
  rw [F.score_add,F.score_const hs,F.score_restrict] at hh
  exact hh

theorem log_intake (A : HeatLaw S) (hu : ContDiff ℝ 2 u) (hm : 0 < m) (ha : 0 < a)
    (hl : ∀ z : Rect S, m < u (point z)) :
    A.intake (fun p => safeLog m (u p)) ≤ a⁻¹*A.intake u+(log a-1) := by
  let f (x : ℝ) := u (A.sample x)
  have hf : Continuous f := hu.continuous.comp A.regular
  have hg : Continuous (fun x => a⁻¹*f x) := continuous_const.mul hf
  have hn := S.incident_compare ((safeLog_smooth hm).continuous.comp hf)
    (hg.add (continuous_const (y := log a-1)))
  change S.incident (fun x => safeLog m (f x)) ≤ a⁻¹*S.incident f+(log a-1)
  apply le_trans (hn ?_)
  · change S.incident (fun x => a⁻¹*f x + (log a-1)) ≤ _
    rw [S.incident_add hg continuous_const,S.incident_const,S.incident_scale]
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := A.visible x hx
  have he : m < f x := hl (⟨(A.sample x).1,abs_le.mp hx₁⟩,⟨(A.sample x).2,abs_le.mp hx₂⟩)
  have hp := hm.trans he
  have hs := log_le_sub_one_of_pos (div_pos hp ha)
  rw [log_div hp.ne' ha.ne',div_eq_inv_mul] at hs
  change safeLog m (f x) ≤ a⁻¹*f x + (log a-1)
  rw [safeLog,level_eq hm he.le]
  linarith

theorem moving_protects (ha : admissible S k θ) (hw : limited w ν)
    (hs : F.movingSteady k θ v) (hi : Integrable ψ (F.heat : Measure (Rect S)))
    (hp : priced k θ v w ψ) :
    protects (movingLaw ha hw) F (∫ z, ψ z ∂(F.heat : Measure (Rect S))) := by
  intro u hu hn a f ha' hf he
  let m := a*exp (-‖f‖)/2
  have hm : 0 < m := by unfold m; positivity
  have hl := log_floor ha hw hu hn ha' he
  have h₁ := log_marks hs hu hm ha' he hl
  have h₂ := log_intake (movingLaw ha hw) hu hm ha' hl
  obtain ⟨ht,h₃⟩ := hs (fun p => safeLog m (u p)) ((safeLog_smooth hm).comp hu)
  change _ = (movingLaw ha hw).intake (fun p => safeLog m (u p))+_ at h₃
  have h₄ := integral_mono ht hi fun z => safeLog_rate ha hp hu z (hn z) hm (hl z)
  have h₅ : 1 ≤ a⁻¹*(movingLaw ha hw).intake u := by linarith only [hf,h₁,h₂,h₃,h₄]
  simpa only [mul_one] using (le_inv_mul_iff₀ ha').mp h₅

theorem select_flow (ha : admissible S k θ) (hc : Continuous w) (hw : limited w ν)
    (hs : F.movingSteady k θ v) (hi : Integrable ψ (F.heat : Measure (Rect S)))
    (hp : priced k θ v w ψ) :
    ∃ G : Flux S, G.movingSteady k θ w ∧
      ∀ f : Marks S, exp (F.score f-∫ z, ψ z ∂(F.heat : Measure (Rect S))) ≤
        G.score f.exponential := by
  obtain ⟨G,hG,h⟩ := contact_lift (moving_protects ha hw hs hi hp) hs
  exact ⟨G,fun u hu => hG u hu (moving_continuous ha hc hu),h⟩

end Island

end Fusion.Transport
