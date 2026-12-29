module

public import Fusion.Geometry.GreenFlow
public import Fusion.Geometry.PooledPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open MeasureTheory CellTest

variable {c : Cell} {T : Rig} {F : Flux T.c} {μ : Landing T.c} {r : ℝ → ℝ}
    {β ω ρ t δ : ℝ}

variable {k θ : ℝ} {v : Flow c}

theorem round_input (c : Cell) (k t : ℝ) (hd : 0 < δ) :
    let b := bentInput c k (fun x y => profile (c.R*c.Q) t δ (x*y))
    b ≤ ambient c k t ∧ ambient c k t ≤ b + δ/2 := by
  let f (z : ℝ) := profile (c.R*c.Q) t δ (sampleLabel c k z)
  let g (z : ℝ) := green t (part (c.R*c.Q) (sampleLabel c k z))
  have hf : Continuous f := (profile_smooth hd _ _).continuous.comp (label_continuous c k)
  have hg : Continuous g := (green_continuous t).comp
    ((show Continuous (part (c.R*c.Q)) by unfold part; fun_prop).comp (label_continuous c k))
  change c.incident f ≤ c.incident g ∧ c.incident g ≤ c.incident f + δ/2
  refine ⟨c.incident_compare hf hg (fun x _ => (profile_round hd _ t (sampleLabel c k x)).1),?_⟩
  have hh : c.incident g ≤ c.incident (fun z => f z + δ/2) :=
    c.incident_compare hg (hf.add continuous_const)
      (fun x _ => (profile_round hd _ t (sampleLabel c k x)).2)
  rw [c.incident_add hf continuous_const,c.incident_const] at hh
  exact hh

theorem round_output {F : Flux c} (hf : F.movingSteady k θ v) (t : ℝ) (hd : 0 < δ) :
    let b := F.output (carried (profile (c.R*c.Q) t δ))
    b ≤ observed F (green t) ∧ observed F (green t) ≤ b + δ/2 := by
  let u := carried (profile (c.R*c.Q) t δ)
  let w := carried (fun z => green t (part (c.R*c.Q) z))
  have hu : Continuous u := (carried_smooth (profile_smooth hd _ _)).continuous
  have hw : Continuous w := by unfold w carried green part; fun_prop
  refine ⟨F.output_compare hu hw (fun x y _ _ => (profile_round hd _ t (x*y)).1),?_⟩
  have hh : F.output w ≤ F.output (u + fun _ => δ/2) :=
    F.output_compare hw (hu.add continuous_const) (fun x y _ _ => (profile_round hd _ t (x*y)).2)
  rw [F.output_add hu continuous_const,F.moving_const hf] at hh
  exact hh

theorem thermal_shift {F : Flux c} (ha : Island.admissible c k θ) (hv : Island.transverse v |ω|)
    (hf : F.movingSteady k θ v) (ht : t ∈ Icc (0:ℝ) 1) :
    observed F (green t)-ambient c k t ≤ advective c k ω*F.weighted ∧
    ∀ δ : ℝ, 0 < δ → |observed F (green t)-ambient c k t| ≤
      δ/2 + price c k ω δ * F.weighted := by
  have hu : observed F (green t)-ambient c k t ≤ advective c k ω*F.weighted := by
    apply le_of_forall_pos_le_add
    intro δ hd
    have hh := (rounded_flow ha hv hf ht hd).2
    have hi := (round_input c k t hd).1
    have ho := (round_output hf t hd).2
    linarith only [hh,hi,ho,hd]
  refine ⟨hu,?_⟩
  intro δ hd
  rw [abs_le]
  constructor
  · have hh := (rounded_flow ha hv hf ht hd).1
    have hi := (round_input c k t hd).2
    have ho := (round_output hf t hd).1
    linarith only [hh,hi,ho]
  have he : advective c k ω ≤ price c k ω δ := le_add_of_nonneg_right (by positivity)
  have hw : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  exact hu.trans ((mul_le_mul_of_nonneg_right he hw).trans (le_add_of_nonneg_left (by positivity)))

theorem run_shift (hr : T.ready) (hb : 0 ≤ β) (hf : T.runs 1 β ω F)
    (ht : t ∈ Icc (0:ℝ) 1) :
    observed F (green t)-ambient T.c T.E.B.k t ≤ advective T.c T.E.B.k ω*F.weighted ∧
    ∀ δ : ℝ, 0 < δ → |observed F (green t)-ambient T.c T.E.B.k t| ≤
      δ/2 + price T.c T.E.B.k ω δ * F.weighted :=
  thermal_shift (Rig.admissible hr)
    (swirl_transverse (Rig.admissible hr) abs_one β (le_refl |ω|))
    (Rig.turning hr abs_one hb (le_refl |ω|) hf).2.2.2 ht

theorem finite_budget (hr : T.ready) (hb : 0 ≤ β) (hf : T.runs 1 β ω F)
    (h : calibrated T β ρ F μ r) : ledger F μ r T.E.B.k β ω ρ := by
  obtain ⟨hl,hu,he,hp,ha,hb'⟩ := end_powers hf h
  refine ⟨hl,hu,he,hp,ha,hb',?_⟩
  intro t ht
  obtain ⟨hg,hh,hc⟩ := thermal_power (F.moving_total hf) h ht
  refine ⟨hg,hh,?_⟩
  intro δ hd
  refine (abs_sub_le _ (observed F (green t)) _).trans ?_
  exact (add_le_add hc ((run_shift hr hb hf ht).2 δ hd)).trans_eq (by ring)

end Fusion.Geometry.Strip
