module

public import Fusion.Geometry.ArrayGrid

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

theorem position_range (hh : 1024*O.H.R*h ≤ O.w^2) : 2*h ≤ O.H.R := by
  linarith only [O.H.span,pose_budget hh,O.narrow_grade]

theorem apex_allowance (hj : j ∈ Icc O.lo O.hi) (hh : 1024*O.H.R*h ≤ O.w^2)
    (hz : |z-O.apex j| ≤ 2*h) : z ∈ O.extent := by
  have hp := apex_inside hj
  constructor <;> linarith only [hp.1,hp.2,(abs_le.mp hz).1,(abs_le.mp hz).2,position_range hh]

theorem array_hit (hn : 0 < n) (hr : 0 ≤ r) (ha : O.band r ⊆ Icc O.lo O.hi)
    (ht : 1024*O.H.R*r ≤ O.w^2) (hh : 0 ≤ h) (he : 1024*O.H.R*h ≤ O.w^2) :
    ∃ Y : Fin n → ℝ, O.installed Y ∧ ∀ j ∈ O.band r, ∃ i, ∀ Z, O.placement h Y Z →
      O.offset j (Z i) ∈ Icc 0 (O.w^2/64) ∧ O.gap j (Z i) ≤ 10*(O.H.R*(r/n+h)) := by
  obtain ⟨a,hs,hg⟩ := O.one_sided hn hr
  let Y := fun i => O.apex (a i)-h
  have hp := O.H.span
  refine ⟨Y,fun i => apex_allowance (ha (hs i)) he ?_,?_⟩
  · unfold Y
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hh]
    linarith
  intro j hj
  obtain ⟨i,hi⟩ := hg j hj
  refine ⟨i,?_⟩
  intro Z hz
  have hi' := abs_le.mp (hz.2 i)
  unfold Y at hi'
  have hu : Z i ≤ O.apex (a i) := by linarith only [hi'.2]
  have hl : O.apex (a i)-Z i ≤ 2*h := by linarith only [hi'.1]
  have hb := apex_move (ha (hs i)) (ha hj) (sub_nonneg.mp hi.1)
  have hc := plate_step (ha hj) (hz.1 i) (central_height (apex_inside (ha (hs i)))) hu
  have hk : r/n ≤ r := div_le_self hr (by exact_mod_cast hn)
  have hv : 0 ≤ r/n := by positivity
  have h₁ : 0 ≤ O.offset j (Z i) := by
    unfold offset at *
    linarith only [hb.1,hc.1,mul_nonneg hp.le (sub_nonneg.mpr hu)]
  have h₂ : O.offset j (Z i) ≤ 6*O.H.R*(r/n)+10*O.H.R*h := by
    unfold offset at *
    linarith only [hb.2,hc.2,mul_le_mul_of_nonneg_left hi.2 hp.le,mul_le_mul_of_nonneg_left hl hp.le]
  refine ⟨⟨h₁,?_⟩,?_⟩
  · linarith only [h₂,ht,he,mul_le_mul_of_nonneg_left hk hp.le]
  change |O.offset j (Z i)| ≤ _
  rw [abs_of_nonneg h₁]
  linarith only [h₂,mul_nonneg hp.le hv]

theorem gap_placement (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent)
    (hh : 0 ≤ h) (he : 1024*O.H.R*h ≤ O.w^2) :
    ∃ z ∈ O.extent, |z-y| ≤ h ∧ O.H.R*h ≤ O.gap j z := by
  let a := O.apex j
  have hh' : O.plate j a = O.crest j := foot_exact hj (crest_cap hj)
  have hp := O.H.span
  suffices ∃ z ∈ O.extent, |z-y| ≤ h ∧ h ≤ |a-z| by
    obtain ⟨z,hz,h₁,h₂⟩ := this
    have hu := plate_dist hj (central_height (apex_inside hj)) hz
    refine ⟨z,hz,h₁,?_⟩
    rw [gap,← hh',mul_comm]
    exact (le_div_iff₀ hp).mp (h₂.trans hu)
  rcases le_total h |a-y| with hu|hu
  · exact ⟨y,hy,by simpa using hh,hu⟩
  rw [abs_le] at hu
  rcases le_total a y with hl|hl
  · refine ⟨a+h,apex_allowance hj he ?_,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    · change |a+h-a| ≤ _
      rw [add_sub_cancel_left,abs_of_nonneg hh]
      linarith
    rw [← sub_sub,sub_self,zero_sub,abs_neg,abs_of_nonneg hh]
  refine ⟨a-h,apex_allowance hj he ?_,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · change |a-h-a| ≤ _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hh]
    linarith
  rw [sub_sub_cancel,abs_of_nonneg hh]

theorem array_gap (hn : 0 < n) (hr : 0 ≤ r) (ha : O.band r ⊆ Icc O.lo O.hi)
    (hh : 0 ≤ h) (he : 1024*O.H.R*h ≤ O.w^2) (hy : O.installed Y₀) :
    ∃ j ∈ O.band r, ∃ Z, O.placement h Y₀ Z ∧
      ∀ i, O.H.R*(r/n+h) ≤ 8*O.gap j (Z i) := by
  have hp := O.H.span
  rcases le_total h (r/n) with h'|h'
  · obtain ⟨j,hj,hg⟩ := uncovered hn hr ha hy
    refine ⟨j,hj,Y₀,⟨hy,fun i => by simpa using hh⟩,?_⟩
    intro i
    linarith only [hg i,mul_le_mul_of_nonneg_left h' hp.le]
  have hm : O.focus ∈ O.band r := ⟨sub_le_self _ hr,le_add_of_nonneg_right hr⟩
  choose Z hz h₁ h₂ using fun i => gap_placement O.focus_mem (hy i) hh he
  refine ⟨O.focus,hm,Z,⟨hz,h₁⟩,fun i => ?_⟩
  linarith only [h₂ i,mul_le_mul_of_nonneg_left h' hp.le,mul_nonneg hp.le hh]

end Fusion.Geometry.Optic
