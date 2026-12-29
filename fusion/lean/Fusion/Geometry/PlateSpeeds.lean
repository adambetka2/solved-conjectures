module

public import Fusion.Geometry.SignalComparison
public import Fusion.Geometry.PhysicalRecords

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}
variable {L U κ m R : ℝ}

structure tuning (B : FlightBox) (α L U E κ m K β₀ w₀ : ℝ) : Prop where
  thick : 0 < α
  lower : 0 < L
  upper : 0 < U
  charge : 0 < E
  fraction : 0 < κ
  small : κ ≤ 1
  enough : U*κ ≤ L/4
  short : 0 < m
  light : m ≤ 1
  absorb : 32*E*m ≤ L*α^2
  ratio : 1 < K
  faster : 1 ≤ κ^2*K
  interval : onset B ≤ β₀
  drift : (B.Ω/α)^2 ≤ β₀
  blur : (B.K/m)^2 ≤ β₀
  limit : w₀ ∈ Ioc 0 (B.R/256)
  width : w₀^2 ≤ m

theorem tune (B : FlightBox) (ha : 0 < α) (hl : 0 < L) (hu : 0 < U) (he : 0 < E) :
    ∃ κ m K β₀ w₀, tuning B α L U E κ m K β₀ w₀ := by
  let κ := min (1/2) (L/(4*U))
  let m := min 1 (L*α^2/(32*E))
  have hr := B.span
  have hk : 0 < κ := by unfold κ; positivity
  have hm : 0 < m := by unfold m; positivity
  have hs : κ ≤ 1/2 := min_le_left _ _
  have ht : κ ≤ L/(4*U) := min_le_right _ _
  have hd : m ≤ L*α^2/(32*E) := min_le_right _ _
  refine ⟨κ,m,1/κ^2,max (onset B) (max ((B.Ω/α)^2) ((B.K/m)^2)),min (B.R/256) (√m),
    ha,hl,hu,he,hk,by linarith,?_,hm,min_le_left _ _,(le_div_iff₀' (by positivity)).mp hd,?_,?_,
    le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),⟨by positivity,min_le_left _ _⟩,?_⟩
  · linarith only [(le_div_iff₀ (by positivity)).mp ht]
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · field_simp
    exact le_rfl
  exact (pow_le_pow_left₀ (by positivity) (min_le_right (B.R/256) (√m)) 2).trans_eq
    (Real.sq_sqrt hm.le)

theorem tuning.one (p : tuning B α L U E κ m K β₀ w₀) : 1 ≤ β₀ := (onset_one B).trans p.interval

theorem tuning.base (p : tuning B α L U E κ m K β₀ w₀)
    (e : O.eligible B.R α K β₀ w₀ β γ r) : 0 < β := zero_lt_one.trans_le (p.one.trans e.speed)

theorem tuning.order (p : tuning B α L U E κ m K β₀ w₀)
    (e : O.eligible B.R α K β₀ w₀ β γ r) : β ≤ γ :=
  (le_mul_of_one_le_left (p.base e).le p.ratio.le).trans e.ratio

variable (p : tuning B α L U E κ m K β₀ w₀) (e : O.eligible B.R α K β₀ w₀ β γ r)

include p e

theorem tuning.dominate (hv : β ≤ V) (hw : |ω| ≤ B.Ω) :
    |ω|/V ≤ O.scattering V := by
  have hh := p.thick
  have ht := hh.trans_le e.depth
  have hp := (p.base e).trans_le hv
  have hn := Real.sqrt_pos.mpr hp
  have hx : B.Ω/α ≤ √V := Real.le_sqrt_of_sq_le (p.drift.trans (e.speed.trans hv))
  have he := ((div_le_iff₀ hh).mp hx).trans (mul_le_mul_of_nonneg_left e.depth hn.le)
  rw [scattering,div_le_div_iff₀ hp hn]
  exact (mul_le_mul_of_nonneg_right (hw.trans he) hn.le).trans_eq (by
    rw [mul_right_comm,Real.mul_self_sqrt hp.le,mul_comm])

theorem tuning.base_scale : 0 < O.scattering β :=
  div_pos (p.thick.trans_le e.depth) (sqrt_pos.mpr (p.base e))

theorem tuning.fast_scale : 0 < O.scattering γ :=
  div_pos (p.thick.trans_le e.depth) (sqrt_pos.mpr ((p.base e).trans_le (p.order e)))

theorem tuning.accelerate : O.scattering γ ≤ κ*O.scattering β := by
  have hb := p.base e
  have hg := hb.trans_le (p.order e)
  have hk := p.fraction
  have hh : √β ≤ κ*√γ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hb.le,Real.sq_sqrt hg.le]
    linarith only [mul_le_mul_of_nonneg_right p.faster hb.le,
      mul_le_mul_of_nonneg_left e.ratio (sq_nonneg κ)]
  rw [scattering,scattering,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (p.thick.trans_le e.depth).le]

end Fusion.Geometry.Optic
