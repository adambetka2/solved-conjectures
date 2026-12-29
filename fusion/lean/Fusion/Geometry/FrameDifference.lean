module

public import Fusion.Geometry.FrameSignal
public import Fusion.Geometry.LabelDistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Imaging

open Set Real Transport Island

open MeasureTheory Probe

variable {T : Rig} {c : Cell} {F G : Flux c} {q : Frame} {A : Schedule}
    {B : FlightBox} {E : Experiment} {f g : Bank} {L : NNReal}
    {k θ β e ω ω' t h M δ D p u ε ρ η s j C : ℝ}

open Beam

def primary (f : Bank) (e : ℝ) : ℝ → ℝ := if e = 1 then f.plus else f.high

theorem primary_bound (hf : bounded f M) (e : ℝ) :
    Measurable (primary f e) ∧ ∀ x, |primary f e x| ≤ M := by
  obtain ⟨hl,_,hh,_,hl',_,hh',_⟩ := hf
  unfold primary
  split
  · exact ⟨hl,hl'⟩
  exact ⟨hh,hh'⟩

theorem primary_size (hf : sensitive f L) (e : ℝ) : LipschitzWith L (primary f e) := by
  unfold primary
  split
  · exact hf.1
  exact hf.2.2.1

theorem marked_power (F : Flux c) (hf : bounded f M) (e : ℝ) :
    tally (ideal F) f = F.output (carried (primary f e)) + tally (ideal (off F e)) f -
      tally (ideal (off F e)) (liftBank (primary f e)) := by
  obtain ⟨hh,hj⟩ := primary_bound hf e
  rw [← lift_output F hh hj,ideal_tally F hf,ideal_tally F (lift_bounded hh hj),
    ideal_tally _ hf,ideal_tally _ (lift_bounded hh hj)]
  by_cases he : e = 1 <;> simp [primary,off,he,Flux.read,liftBank] <;> ring

def variations (c : Cell) (F G : Flux c) (L D : ℝ) : Prop :=
  ∀ (K : NNReal) (a : ℝ → ℝ), LipschitzWith K a →
    |F.output (carried a)-G.output (carried a)| ≤ L*(K:ℝ)*D

theorem marked_gap (hM : 0 ≤ M) (hf : bounded f M) (hs : sensitive f L)
    (hv : variations c F G C D) (e : ℝ) :
    |tally (ideal F) f-tally (ideal G) f| ≤
      C*(L:ℝ)*D+2*M*(off F e).distance (off G e) := by
  obtain ⟨hh,hj⟩ := primary_bound hf e
  rw [marked_power F hf e,marked_power G hf e,sub_sub_sub_comm,add_sub_add_comm]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (hv L _ (primary_size hs e))
      (ideal_difference _ _ hM hf)))
    (ideal_difference _ _ hM (lift_bounded hh hj))).trans_eq ?_)
  ring

structure Comparison (B : FlightBox) (C b₀ : ℝ) : Prop where
  positive : 0 < C
  high : 0 < b₀
  fast : rapidFloor B.R B.Q B.Θ B.K ≤ b₀
  shift : ∀ (c : Cell) (F : Flux c) (k θ e β ω ω' : ℝ), B.contains c k θ →
    F.turns k θ e β ω B.Ω → b₀ ≤ β → |ω'| ≤ B.Ω →
    ∃ G : Flux c, G.turns k θ e β ω' B.Ω ∧
      (off F e).distance (off G e) ≤ C*obscurity B c β ω ω' ∧
      ∀ t h : ℝ, 0 ≤ h → feed c k t h → variations c F G C (stepSize B c β ω ω' h)

theorem comparison_box (B : FlightBox) : ∃ C b₀ : ℝ, Comparison B C b₀ := by
  obtain ⟨C,b₀,hc,hb,hm⟩ := exit_stability B
  refine ⟨C,max b₀ (rapidFloor B.R B.Q B.Θ B.K),hc,lt_max_of_lt_left hb,le_max_right _ _,?_⟩
  intro c F k θ e β ω ω' hv ht hh hw
  obtain ⟨G,hg,_,_,hp,hi⟩ := hm c F k θ e β ω ω' hv ht ((le_max_left _ _).trans hh) hw
  exact ⟨G,hg,hp,hi⟩

theorem drive_cost (B : FlightBox) (c : Cell) (hd : E.valid B) (hs : |ω-ω'| ≤ s) :
    obscurity B c E.β ω ω' ≤ obscurity B c E.β s 0 ∧
    stepSize B c E.β ω ω' E.h ≤ stepSize B c E.β s 0 E.h := by
  have hh : |ω-ω'| ≤ |s-0| := by rw [sub_zero]; exact hs.trans (le_abs_self _)
  have he : min 1 (ratio c E.β ω ω') ≤ min 1 (ratio c E.β s 0) :=
    min_le_min le_rfl (div_le_div_of_nonneg_right hh (mul_nonneg c.layer.le (sqrt_nonneg _)))
  exact ⟨mul_le_mul_of_nonneg_left he (exp_pos _).le,add_le_add
    (div_le_div_of_nonneg_right hh hd.fast.le)
    (mul_le_mul_of_nonneg_left he (width_pos B c hd.fast hd.2.2.2.1).le)⟩

theorem precision_zero (hd : E.valid B) (hc : 0 < C) (ha : Imaging.split B c E C η s)
    (hρ : E.ρ = 0) : s = 0 := by
  have hs : s/E.β ≤ stepSize B c E.β s 0 E.h := by
    refine le_trans (b := |s-0|/E.β) ?_ (le_add_of_nonneg_right ?_)
    · exact div_le_div_of_nonneg_right (by rw [sub_zero]; exact le_abs_self _) hd.fast.le
    exact mul_nonneg (width_pos B c hd.fast hd.2.2.2.1).le
      (le_min zero_le_one (ratio_nonneg _ _ _ _))
  have hg := (mul_le_mul_of_nonneg_left hs hc.le).trans ha.2.2.2
  exact le_antisymm (le_of_not_gt fun h => (mul_pos hc (div_pos h hd.fast)).not_ge
    (hg.trans_eq hρ)) ha.2.1

end Fusion.Geometry.Imaging
