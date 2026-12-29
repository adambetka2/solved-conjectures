module

public import Fusion.Geometry.PairedPower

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
variable {n : ℕ} {Y₀ Z₀ : Fin n → ℝ}

def offset (O : Optic) (j y : ℝ) := O.crest j-O.plate j y

def apex (O : Optic) (j : ℝ) := O.foot j (O.crest j)

theorem apex_inside (hj : j ∈ Icc O.lo O.hi) :
    O.apex j ∈ Icc (-2*O.H.R) (2*O.H.R) := (foot_trim hj _).1

theorem apex_zero (hj : j ∈ Icc O.lo O.hi) : O.offset j (O.apex j) = 0 := by
  rw [offset,apex,foot_exact hj (crest_cap hj),sub_self]

theorem inlet_step (hj : j ∈ Icc O.lo O.hi) (hu : u ∈ Icc O.lo O.hi) (h : j ≤ u)
    (hx : x ∈ Icc (-O.W) O.W) :
    O.inlet j x-O.inlet u x ∈ Icc 0 (O.H.R/3*(u-j)) := by
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  change u ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hu
  have hw : O.W ≤ O.H.R/128 := O.narrow
  have ht : (j+u+5*x/2)/4 ∈ Icc 0 (O.H.R/3) := by
    constructor <;> linarith only [O.H.span,hw,hx.1,hx.2,hj.1,hj.2,hu.1,hu.2]
  rw [show O.inlet j x-O.inlet u x = (j+u+5*x/2)/4*(u-j) by unfold inlet; ring]
  exact ⟨mul_nonneg ht.1 (sub_nonneg.mpr h),mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h)⟩

theorem crest_step (hj : j ∈ Icc O.lo O.hi) (hu : u ∈ Icc O.lo O.hi) (h : j ≤ u) :
    O.crest j-O.crest u ∈ Icc 0 (O.H.R/3*(u-j)) := by
  obtain ⟨x,hx,he⟩ := (O.crest_at j).1
  obtain ⟨y,hy,hg⟩ := (O.crest_at u).1
  have ha := (O.crest_at j).2 (mem_image_of_mem _ hy)
  have hb := (O.crest_at u).2 (mem_image_of_mem _ hx)
  constructor <;> linarith only [ha,hb,he,hg,(inlet_step hj hu h hx).2,(inlet_step hj hu h hy).1]

theorem plate_step_current (O : Optic) (j u y : ℝ) :
    O.plate j y-O.plate u y = (O.plateDiff j y+O.plateDiff u y)/4*(u-j) := by
  rw [plate_form,plate_form]
  unfold plateDiff
  ring

theorem offset_move (hj : j ∈ Icc O.lo O.hi) (hu : u ∈ Icc O.lo O.hi) (h : j ≤ u)
    (hy : y ∈ O.extent) :
    O.H.R/4*(u-j) ≤ O.offset u y-O.offset j y := by
  have hh := (crest_step hj hu h).2
  have ht := O.plate_step_current j u y
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  change u ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hu
  have hl : 3*O.H.R/4 ≤ (O.plateDiff j y+O.plateDiff u y)/4 := by
    unfold plateDiff
    linarith only [hj.1,hu.1,hy.2,O.H.span]
  unfold offset
  linarith only [hh,ht,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h),
    mul_nonneg O.H.span.le (sub_nonneg.mpr h)]

theorem apex_move (hj : j ∈ Icc O.lo O.hi) (hu : u ∈ Icc O.lo O.hi) (h : j ≤ u) :
    O.offset u (O.apex j) ∈ Icc 0 (3*O.H.R*(u-j)) := by
  have hy := apex_inside hj
  have hp := offset_move hj hu h (central_height hy)
  rw [apex_zero hj,sub_zero] at hp
  have hr := O.H.span
  refine ⟨le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr h)) hp,?_⟩
  have hh := (crest_step hj hu h).1
  have ht := O.plate_step_current j u (O.apex j)
  have he := apex_zero hj
  change j ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hj
  change u ∈ Icc (31*O.H.R/80) (41*O.H.R/80) at hu
  have hl : (O.plateDiff j (O.apex j)+O.plateDiff u (O.apex j))/4 ≤ 3*O.H.R := by
    unfold plateDiff
    linarith only [hj.2,hu.2,hy.1,O.H.span]
  unfold offset at he ⊢
  linarith only [hh,he,ht,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]

end Fusion.Geometry.Optic
