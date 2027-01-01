module

public import Fusion.Geometry.FaceGauge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

theorem focus_moment (ha : Estimate B q δ β) (hc : B.contains c k θ)
    (ht : F.turns k θ e β ω B.Ω) (hh : 0 ≤ h) (hf : feed c k t h)
    (hw : δ*offset B ≤ decay B*B.l) (hb : threshold B ≤ β) (hg : edgeCost B ≤ β) :
    F.output (gauge (δ/2/width B c β h) (focus c k e β ω) (carried id)) ≤
      exp (premium B δ)*(2*budget B δ) + leakage B := by
  let Z := shifted c e β ω
  let u := gauge (δ/width B c β h) (Z (entry c k c.d)) Z
  have hu : Continuous u := gauge_continuous (shifted_continuous _ _ _ _) _ _
  have hv : Continuous (carried id) := continuous_fst.mul continuous_snd
  refine (face_gauge F (Flux.moving_total ht.2.2.2) e (exp (decay B*β))
    (gauge_continuous hv _ _) (hu.const_smul (exp (premium B δ)))
    (fun _ _ => gauge_cross hc ht ha.unit hh ha.strict hw)
    (fun _ _ => gauge_leading hc ht ha.unit hh ha.strict hg)).trans ?_
  rw [F.output_scale]
  refine add_le_add (mul_le_mul_of_nonneg_left (shift_moment ha hc ht hh hf) (exp_pos _).le) ?_
  refine (mul_le_mul_of_nonneg_left (leakage_bound hc ht hb) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,neg_mul,add_neg_cancel,exp_zero,mul_one]

theorem constants (B : FlightBox) :
    ∃ q δ b₀ : ℝ, 0 < δ ∧ 0 < b₀ ∧ δ*offset B ≤ decay B*B.l ∧
      ∀ β : ℝ, b₀ ≤ β → Estimate B q δ β ∧ threshold B ≤ β ∧ edgeCost B ≤ β := by
  let q := min 1 (gainFloor B.R B.Q B.Θ / tariff B)
  have hp := B.pad
  have hu := B.drive
  have ht := tariff_pos B
  have hr := gain_floor_pos B.R B.Q B.guide
  have ho := offset_nonneg B
  have hg := (decay_pos B).1
  have hq : 0 < q := by unfold q; positivity
  let δ := min q (min (q*B.l/(B.Ω+1)) (decay B*B.l/(offset B+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hl := le_min_iff.mp (show δ ≤ min (q*B.l/(B.Ω+1)) (decay B*B.l/(offset B+1))
    from min_le_right _ _)
  have he := (le_div_iff₀ (by positivity : 0 < B.Ω+1)).mp hl.1
  have hw := (le_div_iff₀ (by positivity : 0 < offset B+1)).mp hl.2
  refine ⟨q,δ,max (max 1 ((2/q)^2)) (max (threshold B) (edgeCost B)),hd,
    lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one),by linarith only [hw,hd],?_⟩
  intro β hb
  obtain ⟨hi,hj⟩ := max_le_iff.mp hb
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hi
  exact ⟨⟨hq,min_le_left _ _,(le_div_iff₀ ht).mp (min_le_right _ _),hd,min_le_left _ _,
    by linarith only [he,hd],ha,hb'⟩,max_le_iff.mp hj⟩

end Fusion.Geometry.Beam

namespace Fusion.Geometry

open Beam Transport Island Real

theorem centered_exit : CenteredExitTarget := by
  intro B
  obtain ⟨q,δ,b₀,hd,hb,hw,hh⟩ := constants B
  have ha : 0 < 2*budget B δ := by unfold budget; positivity
  refine ⟨δ/2,max (2*budget B δ) (exp (premium B δ)*(2*budget B δ)+leakage B),
    b₀,by positivity,lt_max_of_lt_left ha,hb,?_⟩
  intro c F k θ e β ω t h hc ht hb' hu hf
  obtain ⟨he,hj,hg⟩ := hh β hb'
  refine ⟨le_max_of_le_left ?_,le_max_of_le_right (focus_moment he hc ht hu hf hw hj hg)⟩
  have hz := shifted_continuous c e β ω
  refine le_trans (F.output_compare (gauge_continuous hz _ _) (gauge_continuous hz _ _) ?_)
    (shift_moment he hc ht hu hf)
  intro x y _ _
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith only [hd]) (width_pos B c
      (zero_lt_one.trans_le he.unit) hu).le) (abs_nonneg _))

end Fusion.Geometry
