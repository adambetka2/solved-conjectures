module

public import Fusion.Geometry.OffsetRamp
public import Fusion.Geometry.SampleCommand
public import Fusion.Geometry.PhaseInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

namespace Diagnostic

variable {Y : Type} {O : Diagnostic Y} {U t I J d ε : ℝ} {N : ℕ} {u q : ℕ → ℝ} {y : ℕ → Y}

theorem ramp_contact (t : ℝ) (hr : O.ramp U d N y q) (hε : 0 < ε)
    (hq : ∀ i, |q (i+1)-q i| ≤ ε) (hu : steps I J N u) :
    ∃ i ≤ N, |u i-q i-t| ≤ min O.error U + (O.clearance U t I J+ε) := by
  let L := min O.error U
  let D := O.clearance U t I J
  let B := L+(D+ε)
  have hc : I-U+|t| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have he : min I (J/2)-O.error ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hj : min I (J/2) ≤ L+D := by
    rcases le_total O.error U with hl|hl
    · rw [show L = O.error from min_eq_left hl]
      linarith
    rw [show L = U from min_eq_right hl]
    linarith [min_le_left I (J/2),abs_nonneg t]
  have hi {i : ℕ} (h : i < N) : u i-u (i+1) ≤ 2*(L+D) := by
    have h₁ := (abs_le.mp (hu.1 i h.le)).2
    have h₂ := (abs_le.mp (hu.1 (i+1) h)).1
    have h₃ := (abs_le.mp (hu.2 i h)).1
    have hs : (u i-u (i+1))/2 ≤ min I (J/2) := le_min (by linarith) (by linarith)
    linarith
  obtain ⟨_,h₀,hN,_⟩ := hr
  change q 0 = -U+L at h₀
  change q N = U-L at hN
  by_contra! h
  have far (i : ℕ) (h' : i ≤ N) : B < u i-q i-t := by
    induction i with
    | zero =>
      have hz := (abs_le.mp (hu.1 0 h')).1
      have hw : -(u 0-q 0-t) ≤ B := by unfold B; linarith [le_abs_self t]
      exact (lt_abs.mp (h 0 h')).resolve_right (not_lt.mpr hw)
    | succ i ih =>
      have hs := ih (le_trans (Nat.le_succ i) h')
      have ht := (abs_le.mp (hq i)).2
      have hw : -(u (i+1)-q (i+1)-t) ≤ B := by
        unfold B at hs ⊢
        linarith [hi (show i < N from h')]
      exact (lt_abs.mp (h _ h')).resolve_right (not_lt.mpr hw)
  have hh := far N le_rfl
  unfold B at hh
  linarith [(abs_le.mp (hu.1 N le_rfl)).2,neg_le_abs t]

theorem ramp_limit (t I J : ℝ) (he : O.exactOn U) (hU : 0 ≤ U) (hd : 0 < d) :
    O.obstruction U t I J d := by
  intro ε hε
  obtain ⟨N,y,q,hr,hq⟩ := fine_ramp he hU hd hε
  refine ⟨N,y,q,hr,?_⟩
  intro u hu
  obtain ⟨i,hi,hb⟩ := ramp_contact t hr hε hq hu
  let z := u i-q i-t
  have hL := le_min he.1 hU
  refine ⟨trim _ z,trim_range hL z,i,hi,?_⟩
  rw [shift,show u i-(q i+trim (min O.error U) z)-t = z-trim (min O.error U) z by unfold z; ring]
  exact trim_margin hL hb (by
    rw [sub_self,abs_zero]
    exact add_nonneg (le_max_left _ _) hε.le)

end Diagnostic

theorem current_steps : CurrentStepsTarget := by
  intro Y O U t I J d he hU hI hJ hd
  exact ⟨Diagnostic.at_steps t d he hI hJ,Diagnostic.ramp_limit t I J he hU hd⟩

end Fusion.Geometry
