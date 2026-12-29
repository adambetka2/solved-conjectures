module

public import Fusion.Transport.RatioRates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest Filter Topology

variable {S : Cell} {ρ θ x y σ : ℝ}

def flag (σ x : ℝ) : ℝ := if σ = 0 ∨ 0 < σ*x then 1 else 0

def pick (Q ρ σ x : ℝ) : ℝ :=
  if σ = 0 then 1 else step (8*Q*(σ*x)/ρ)

def select (S : Cell) (ρ σ : ℝ) : ℝ → ℝ := pick S.Q ρ σ

def quadratic (S : Cell) (ρ σ x : ℝ) : ℝ := select S ρ σ x * x^2

def logBand (R ρ y : ℝ) : ℝ := mask (16*R*y/ρ) * log y

def safeLog (S : Cell) (ρ : ℝ) : ℝ → ℝ := logBand S.R ρ

def bend (S : Cell) (θ y : ℝ) : ℝ := θ * (1 - y^2 / S.Q^2) / 2

def base (S : Cell) (θ ρ y : ℝ) : ℝ := log S.Q - safeLog S ρ y + bend S θ y * S.Q^2

theorem flag_bound (σ x : ℝ) : |flag σ x| ≤ 1 := by unfold flag; split <;> norm_num

theorem pick_smooth (Q : ℝ) (ρ σ : ℝ) : ContDiff ℝ 2 (pick Q ρ σ) := by
  by_cases hs : σ = 0
  · rw [show pick Q ρ σ = fun _ => 1 by ext; simp [pick, hs]]
    exact contDiff_const
  · unfold pick
    simp only [hs, ite_false]
    exact step_smooth.comp ((contDiff_const.mul (contDiff_const.mul contDiff_id)).div_const _)

theorem select_smooth (S : Cell) (ρ σ : ℝ) : ContDiff ℝ 2 (select S ρ σ) :=
  pick_smooth S.Q ρ σ

theorem quadratic_smooth (S : Cell) (ρ σ : ℝ) : ContDiff ℝ 2 (quadratic S ρ σ) :=
  (select_smooth S ρ σ).mul (contDiff_id.pow _)

theorem logBand_smooth (R : ℝ) (ρ : ℝ) : ContDiff ℝ 2 (logBand R ρ) := by
  have hc : ContDiff ℝ 2 (fun y : ℝ => 16*R*y/ρ) :=
    (contDiff_const.mul contDiff_id).div_const _
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have he : |16*R*(0 : ℝ)/ρ| < 1 := by simp
    filter_upwards [hc.continuous.abs.continuousAt.eventually (gt_mem_nhds he)] with z hz
    rw [logBand, mask_zero (le_of_lt hz), zero_mul]
  · exact ((mask_smooth.comp hc).contDiffAt).mul (contDiffAt_id.log hy)

theorem safe_smooth (S : Cell) (ρ : ℝ) : ContDiff ℝ 2 (safeLog S ρ) :=
  logBand_smooth S.R ρ

theorem bend_smooth (S : Cell) (θ : ℝ) : ContDiff ℝ 2 (bend S θ) :=
  (contDiff_const.mul (contDiff_const.sub ((contDiff_id.pow _).div_const _))).div_const _

theorem base_smooth (S : Cell) (θ ρ : ℝ) : ContDiff ℝ 2 (base S θ ρ) :=
  (contDiff_const.sub (safe_smooth S ρ)).add ((bend_smooth S θ).mul contDiff_const)

theorem pick_near {Q : ℝ} (hQ : 0 < Q) (hρ : 0 < ρ) (hs : branch σ) (hx : ρ ≤ 4 * |x| * Q) :
    pick Q ρ σ =ᶠ[𝓝 x] fun _ => flag σ x := by
  by_cases h : σ = 0
  · exact Filter.Eventually.of_forall fun _ => by simp [pick,flag,h]
  have he : |σ| = 1 := by rcases hs with rfl | rfl | rfl <;> norm_num at *
  have ht : 1 < |8*Q*(σ*x)/ρ| := by
    rw [abs_div, abs_of_pos hρ, abs_mul, abs_mul σ, he, one_mul,
      abs_of_pos (by positivity : 0 < 8 * Q), lt_div_iff₀ hρ]
    linarith
  have hc : Continuous (fun t : ℝ => 8*Q*(σ*t)/ρ) :=
    (continuous_const.mul (continuous_const.mul continuous_id)).div_const _
  by_cases hp : 0 < σ*x
  · have hh : 1 < 8*Q*(σ*x)/ρ := by
      rwa [abs_of_pos (by positivity : 0 < 8*Q*(σ*x)/ρ)] at ht
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with t h₁
    simp only [flag, hp, or_true, ite_true, pick, h, ite_false]
    exact step_one (le_of_lt h₁)
  · have hn := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8 * Q)
        (le_of_not_gt hp)) hρ.le
    rw [abs_of_nonpos hn] at ht
    have hh : 8*Q*(σ*x)/ρ < 0 := by linarith
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with t h₁
    simp only [pick, flag, h, hp, or_self, ite_false]
    exact step_zero (le_of_lt h₁)

theorem select_near (S : Cell) (hρ : 0 < ρ) (hs : branch σ) (hx : ρ ≤ 4 * |x| * S.Q) :
    select S ρ σ =ᶠ[𝓝 x] fun _ => flag σ x :=
  pick_near S.depth hρ hs hx

theorem logBand_near {R : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hy : ρ ≤ 4 * R * |y|) :
    logBand R ρ =ᶠ[𝓝 y] log := by
  have ht : 2 < |16*R*y/ρ| := by
    rw [abs_div, abs_of_pos hρ, abs_mul, abs_of_pos (by positivity : 0 < 16 * R),
      lt_div_iff₀ hρ]
    linarith
  have hc : Continuous (fun t : ℝ => 16*R*t/ρ) := (continuous_const.mul continuous_id).div_const _
  filter_upwards [hc.abs.continuousAt.eventually (lt_mem_nhds ht)] with t h₁
  rw [logBand, mask_one (le_of_lt h₁), one_mul]

theorem safe_near (S : Cell) (hρ : 0 < ρ) (hy : ρ ≤ 4 * S.R * |y|) :
    safeLog S ρ =ᶠ[𝓝 y] log :=
  logBand_near S.span hρ hy

theorem select_jet (S : Cell) (hρ : 0 < ρ) (hs : branch σ) (hx : ρ ≤ 4 * |x| * S.Q) :
    let b := flag σ x
    select S ρ σ x = b ∧ deriv (select S ρ σ) x = 0 ∧ deriv (deriv (select S ρ σ)) x = 0 ∧
    quadratic S ρ σ x = b*x^2 ∧ deriv (quadratic S ρ σ) x = b*(2*x) ∧
    deriv (deriv (quadratic S ρ σ)) x = b*2 := by
  intro b
  have he := select_near S hρ hs hx
  have hq : quadratic S ρ σ =ᶠ[𝓝 x] fun u => b*u^2 := by
    filter_upwards [he] with u hu
    exact congrArg (· * u^2) hu
  have hd (t : ℝ) : deriv (fun u => b*u^2) t = b*(2*t) :=
    (((hasDerivAt_id' t).fun_pow 2).const_mul b).deriv.trans (by push_cast; ring)
  refine ⟨he.eq_of_nhds, he.deriv_eq.trans (by simp), he.deriv.deriv_eq.trans (by simp),
    hq.eq_of_nhds, hq.deriv_eq.trans (hd x), hq.deriv.deriv_eq.trans ?_⟩
  rw [funext hd]
  exact (((hasDerivAt_id' x).const_mul 2).const_mul b).deriv.trans (by ring)

theorem bend_first (S : Cell) (θ y : ℝ) : deriv (bend S θ) y = -θ*y/S.Q^2 := by
  have hd := (((((hasDerivAt_id' y).fun_pow 2).div_const (S.Q^2)).const_sub 1
    ).const_mul θ).div_const 2
  exact hd.deriv.trans (by push_cast; ring)

theorem bend_second (S : Cell) (θ y : ℝ) : deriv (deriv (bend S θ)) y = -θ/S.Q^2 := by
  rw [funext (bend_first S θ)]
  exact (((hasDerivAt_id' y).const_mul (-θ)).div_const (S.Q^2)).deriv.trans (by ring)

theorem base_jet (S : Cell) (θ : ℝ) (hρ : 0 < ρ) (hy : ρ ≤ 4 * S.R * |y|) (hy' : y ≠ 0) :
    base S θ ρ y = log S.Q - log y + bend S θ y * S.Q^2 ∧
    deriv (base S θ ρ) y = -y⁻¹ + deriv (bend S θ) y * S.Q^2 ∧
    deriv (deriv (base S θ ρ)) y = (y^2)⁻¹ + deriv (deriv (bend S θ)) y * S.Q^2 := by
  have he := safe_near S hρ hy
  have hc := bend_smooth S θ
  have h : deriv (base S θ ρ) =ᶠ[𝓝 y] fun t => -t⁻¹ + deriv (bend S θ) t * S.Q^2 := by
    filter_upwards [eventually_ne_nhds hy', he.deriv] with t ht hu
    have hl := ((safe_smooth S ρ).differentiable (by decide) t).hasDerivAt
    have hb := (hc.differentiable (by decide) t).hasDerivAt
    refine ((hl.const_sub (log S.Q)).add (hb.mul_const (S.Q^2))).deriv.trans ?_
    rw [hu, (hasDerivAt_log ht).deriv]
  refine ⟨by rw [base, he.eq_of_nhds], h.eq_of_nhds, h.deriv_eq.trans ?_⟩
  have hd := ((deriv_smooth hc).differentiable one_ne_zero y).hasDerivAt
  exact ((hasDerivAt_inv hy').neg.add (hd.mul_const (S.Q^2))).deriv.trans (by ring)

end Gate

end Fusion.Transport
