module

public import Fusion.Transport.AxisMoment
public import Fusion.Transport.CornerCaps

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open Gate CellTest LabelTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {ρ θ Θ σ x y : ℝ}

def flagCut (S : Cell) (ρ σ : ℝ) : Test :=
  carried (Gate.cutoff (S.R*S.Q) ρ) (select S ρ σ) (fun _ => 1)

def hybrid (S : Cell) (θ ρ σ : ℝ) : Test :=
  filled S σ + (carriedShare S θ ρ σ - flagCut S ρ σ)

theorem flag_cont (S : Cell) (ρ σ : ℝ) : Continuous (flagCut S ρ σ) :=
  (((cutoff_smooth _ _).continuous.comp (continuous_fst.mul continuous_snd)).mul
    (((select_smooth S ρ σ).continuous.comp continuous_fst).mul continuous_const))

theorem flag_value (S : Cell) (hρ : 0 < ρ) (hb : branch σ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    flagCut S ρ σ (x,y) = Gate.cutoff (S.R*S.Q) ρ (x*y) * flag σ x := by
  simp only [flagCut,carried,mul_one]
  rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with h | h
  · rw [(cutoff_quiet hρ h).eq_of_nhds, zero_mul, zero_mul]
  have ht := (active S (le_refl (0:ℝ)) hρ (label_span hx hy) h).2.2.1
  have hp := (active_pair S hx hy ht).1
  rw [(select_near S hρ hb hp).eq_of_nhds]

theorem flag_error (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) (hb : branch σ) :
    |F.net (flagCut S ρ σ)| ≤ 2016*reserve S.R S.Q Θ*(S.a/ρ)^2 := by
  have hm := weighted_product (g := fun _ => 1) hs
    (select_smooth S ρ σ) contDiff_const (cutoff_smooth (S.R*S.Q) ρ)
  refine (integrated (ρ := ρ) (J := 0) hθ hk hs (by norm_num : (0:ℝ) ≤ 2016) hm ?_).trans ?_
  · intro z
    have hx := abs_le.mpr z.1.property
    have hy := abs_le.mpr z.2.property
    have hd := label_span hx hy
    let x := z.1.val
    let y := z.2.val
    rcases lt_or_ge |pinch (S.R*S.Q) (x*y)| (ρ/4) with h | h
    · dsimp only [x,y] at h
      have he := cutoff_quiet hρ h
      simp only [mix,he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
      simp [budget]
      positivity
    have ht' := (active S hθ hρ hd h).2.2.1
    have hp := (active_pair S hx hy ht').1
    obtain ⟨hl,hl',hl'',_⟩ := select_jet S hρ hb hp
    obtain ⟨hu,hw⟩ := Coefficients.motionless hv z
    have he := (cutoff_rates hρ hr hd).2
    have hf := flag_bound σ x
    simp [mix,Coefficients.operate,projected,slopeCost,curvature,hl,hl',hl'',hu,hw,budget]
    rw [abs_of_nonneg (add_nonneg (sq_nonneg z.1.val) (sq_nonneg z.2.val))]
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hi := mul_le_mul he hf (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hi
      (show 0 ≤ S.a^2*(z.1.val^2+z.2.val^2) by positivity)]
  · simp only [penalty,zero_mul,zero_div,add_zero]
    have hh := radial_le F hθ ht hv
    gcongr

theorem share_limit (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) (hb : branch σ) :
    |F.net (carriedShare S θ ρ σ)| ≤ secondRatio (S.factor Θ)*reserve S.R S.Q Θ*(S.a/ρ)^2 := by
  have hh := radial_le F hθ ht hv
  rw [hv] at hh
  refine (share_error hθ hk hs hρ hr hb).trans ?_
  simp only [penalty,hv,mul_zero,zero_mul,zero_div,add_zero]
  have hu := factor_le S ht
  have hd := zero_lt_one.trans_le (S.factor_one hθ)
  have he := hd.trans_le hu
  have hp : 0 ≤ F.radial θ 0 := by
    unfold Flux.radial Cell.diameterSq
    have := S.span
    have := S.depth
    have := load_nonneg F.heat
    positivity
  unfold secondRatio secondWeight firstWeight
  gcongr

theorem hybrid_cont (hs : F.steady K) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (σ : ℝ) :
    Continuous (hybrid S θ ρ σ) :=
  (filled_cont S σ).add ((carried_test hs hθ hρ σ).cont.sub (flag_cont S ρ σ))

theorem hybrid_net (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hρ : 0 < ρ) (hr : ρ ≤ S.R*S.Q) (hb : branch σ) :
    |F.net (hybrid S θ ρ σ)| ≤ 3*Θ*reserve S.R S.Q Θ/S.N +
      (secondRatio (S.factor Θ)+2016)*reserve S.R S.Q Θ*(S.a/ρ)^2 := by
  have hu := (carried_test hs hθ hρ σ).cont
  have hf := flag_cont S ρ σ
  rw [hybrid, F.net_add (filled_cont S σ) (hu.sub hf), F.net_sub hu hf]
  refine (abs_add_le _ _).trans (add_le_add (filled_error hθ ht hk hv hs hb)
    ((abs_sub _ _).trans ((add_le_add (share_limit hθ ht hk hv hs hρ hr hb)
      (flag_error hθ ht hk hv hs hρ hr hb)).trans ?_)))
  exact le_of_eq (by ring)

end Axis

end Fusion.Transport
