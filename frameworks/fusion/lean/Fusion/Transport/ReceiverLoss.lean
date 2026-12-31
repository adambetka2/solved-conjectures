module

public import Fusion.Transport.PlateBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a r q t B A : ℝ}

theorem Island.pilot_fee (hb : 0 < B) (ha : 0 ≤ A) (hl : 0 < l)
    (hq : l ≤ q) {T V : ℝ} (hv : 0 ≤ V) (he : t*T ≤ 2*V) :
    4*sideSlope t B q*clearance t B r*A*T ≤ (A*V/(2*B*l^2))*clearance t B r := by
  have hp := hl.trans_le hq
  have hc : 0 ≤ clearance t B r := (exp_pos _).le
  have hd : t*T/(4*B*q^2) ≤ 2*V/(4*B*l^2) :=
    (div_le_div_of_nonneg_right he (by positivity)).trans (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl.le hq 2) (by positivity)))
  refine le_trans (b := A*clearance t B r*(t*T/(4*B*q^2)))
    (le_of_eq (by unfold sideSlope; ring)) ?_
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

theorem plate_loss : PlateLossTarget := by
  intro R Q Θ Ω K l hr hq ht ho _ hl
  have hg := gain_floor_pos R Q ht
  have hb : 0 < diffusionCap R Q K := by unfold diffusionCap; positivity
  have ha : 0 < plateCost R Q Ω K := by unfold plateCost velocityCap; positivity
  refine ⟨by unfold plateDecay; positivity,by unfold plateFactor; positivity,
    by unfold plateThreshold; positivity,?_⟩
  rintro S F k θ e β ω rfl rfl hk hv hc hp hf hu
  let t := β*gainFloor S.R S.Q Θ
  let B := diffusionCap S.R S.Q K
  let A := plateCost S.R S.Q Ω K
  let q := sideWidth S e
  have ht' : 0 ≤ t := mul_nonneg hf.2.1 hg.le
  have hu' := max_le_iff.mp hu
  have hh : 8*A ≤ t*l^2 := by
    have hh := (div_le_iff₀ (by positivity)).mp hu'.2
    simpa only [← mul_assoc] using hh
  have hw := rapid_weight hv hc hk hf hu'.1
  have hw' : t*F.weighted ≤ 2*S.diameterSq := by
    rw [rapidCap,le_div_iff₀ hg] at hw
    unfold t
    rw [mul_right_comm]
    exact hw
  have hs := hf.2.2.2
  obtain ⟨hi,he⟩ := hs (pilot e t B q l) (pilot_smooth _ _ _ _ _)
  have he' := pilot_output ht' hb hl e F
  have hi' := pilot_input ht' hb hl e hp
  change F.output (pilot e t B q l) ≤ _ at he'
  rw [he] at he'
  have hj := integral_mono (F.weighted_integrable.const_mul _) hi (pilot_run hv hc hk hf hl hp hh)
  rw [integral_const_mul,neg_mul] at hj
  change -(4*sideSlope t B q*clearance t B l*A*F.weighted) ≤ _ at hj
  have hd := pilot_fee (r := l) (t := t) hb ha.le (lt_min hr hq) (side_width e S).2 (size_pos S).le hw'
  have hu'' : exp (-(plateDecay S.R S.Q Θ K l)*β) = clearance t B l := by
    unfold plateDecay clearance t B
    congr 1
    ring
  rw [hu'',plateFactor]
  change 1-F.leader e ≤ (4+A*S.diameterSq/(2*B*(min S.R S.Q)^2))*clearance t B l
  linarith only [hj,he',hi',hd]

theorem quadratic_loss : QuadraticLossTarget := by
  intro R Q Θ Ω K l hr hq ht ho hk hl
  obtain ⟨hd,hf,hb,h⟩ := plate_loss R Q Θ Ω K l hr hq ht ho hk hl
  let γ := plateDecay R Q Θ K l
  let L := plateFactor R Q Ω K
  let B₀ := plateThreshold R Q Θ Ω K l
  refine ⟨max (B₀^2) (2*L/γ^2),lt_max_of_lt_left (sq_pos_of_pos hb),?_⟩
  intro S F k θ e β ω hs hs' ha hv hc hp he
  rcases le_total β B₀ with hu | hu
  · have hh : 0 ≤ F.leader e := by unfold Flux.leader; split <;> exact load_nonneg _
    exact le_max_of_le_left ((mul_le_of_le_one_right (sq_nonneg β) (sub_le_self _ hh)).trans
      (pow_le_pow_left₀ he.2.1 hu 2))
  refine le_max_of_le_right ((mul_le_mul_of_nonneg_left (h S F k θ e β ω hs hs' ha hv hc hp he hu)
    (sq_nonneg β)).trans ?_)
  have hz : (γ*β)^2/2 ≤ exp (γ*β) := by
    simpa using pow_div_factorial_le_exp _ (mul_nonneg hd.le he.2.1) 2
  change β^2*(L*exp (-γ*β)) ≤ 2*L/γ^2
  rw [neg_mul,exp_neg]
  have hg : 0 < γ := hd
  field_simp
  have hj := mul_le_mul_of_nonneg_left hz (show 0 ≤ L from hf.le)
  rw [mul_comm γ β] at hj
  linarith only [hj]

end Fusion.Transport
