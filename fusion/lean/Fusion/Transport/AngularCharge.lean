module

public import Fusion.Transport.AngularTable
public import Fusion.Transport.ProbeSequence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

open Probe Probe.Experiment

variable {B : FlightBox} {S : Cell} {E : Experiment} {F G : Flux S} {T : Table S}
    {k θ β e ω ω₀ u j p t c C m₀ s₀ L D I X w R : ℝ}

theorem length_pos (hh : bandwidth E S) : 0 < length E :=
  hh.1.trans_le (le_max_left _ _)

theorem mode_charge (hd : E.valid B) (hn : 0 < E.ε) (hp : |p| * E.h ≤ 1) :
    E.ε*max 1 (|p| *length E) ≤ E.ε+|p| *E.ρ := by
  have hr := hd.2.2.2.2.2.1
  have ht := abs_nonneg p
  rw [mul_max_of_nonneg _ _ hn.le,mul_one,length,mul_max_of_nonneg _ _ ht,mul_max_of_nonneg _ _ hn.le]
  refine max_le (le_add_of_nonneg_right (by positivity)) (max_le ?_ ?_)
  · exact (mul_le_of_le_one_right hn.le hp).trans (le_add_of_nonneg_right (by positivity))
  · have he : E.ε*(|p| *(E.ρ/E.ε)) = |p| * E.ρ := by field_simp
    rw [he]
    exact le_add_of_nonneg_left hn.le

theorem contrast_linear (hd : E.valid B) (hc : 1 ≤ C) (hx : 0 ≤ X)
    (hu : |u| ≤ (1/C^2)*E.β*X) (p j : ℝ) :
    C*contrast E.β p (0+j) (u+j) ≤ |p| *X := by
  have hc' : 0 < C := by linarith
  have ha := hd.fast
  rw [contrast,zero_add,add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hc'.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg p)) hc'.le).trans ?_
  calc
    _ = |p| *X*E.β/C := by field_simp
    _ ≤ _ := div_le_self (by positivity) hc

theorem contrast_root (hd : E.valid B) (hc : 1 ≤ C) (hn : 0 < E.ε) (hw : 0 < w)
    (hu : |u| ≤ (1/C^2)*E.β*(E.ε^2*w^2)) (p j : ℝ) :
    C*contrast E.β p (0+j) (u+j) ≤ E.ε*(w*√|p|) := by
  have hc' : 0 < C := by linarith
  have ha := hd.fast
  rw [contrast,zero_add,add_sub_cancel_right]
  have hx : 0 ≤ |p| * |u| / E.β := by positivity
  have hl : (min 1 (|p| * |u| / E.β))^2 ≤ |p| * |u| / E.β := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min zero_le_one hx)).trans
      (by rw [one_mul]; exact min_le_right _ _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (abs_nonneg p)]
  refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (abs_nonneg p))
    (sq_nonneg C)).trans_eq ?_
  field_simp


theorem scale_charge (hd : E.valid B) (hc : 1 ≤ C) (hn : 0 < E.ε) (hh : bandwidth E S)
    (hu : |u| ≤ (1/C^2)*E.β*(E.ε*length E)) (hp : |p| * E.h ≤ 1) (j : ℝ) :
    C*contrast E.β p (0+j) (u+j) ≤ E.ε+|p| *E.ρ := by
  have hl := length_pos hh
  refine (contrast_linear hd hc (by positivity) hu p j).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hn.le).trans (mode_charge hd hn hp)

theorem fold_charge (hd : E.valid B) (hc : 1 ≤ C) (hn : 0 < E.ε)
    (hh : bandwidth E S) (hw : 0 < S.w)
    (hu : |u| ≤ (1/C^2)*E.β*foldScale S.w (length E) E.ε)
    (hp : |p| * E.h ≤ 1) (j : ℝ) :
    C*contrast E.β p (0+j) (u+j) ≤ (E.ε+|p| *E.ρ)*max 1 (S.w*√|p|) := by
  have hβ := hd.fast
  have hl := length_pos hh
  have hx : 0 ≤ (1/C^2)*E.β := by positivity
  have hr := hd.2.2.2.2.2.1
  have ha : E.ε ≤ E.ε+|p| *E.ρ := le_add_of_nonneg_right (by positivity)
  rw [foldScale,mul_max_of_nonneg _ _ hx,mul_max_of_nonneg _ _ hx] at hu
  rcases le_max_iff.mp hu with h|h
  · exact (scale_charge hd hc hn hh h hp j).trans
      (le_mul_of_one_le_right (hn.le.trans ha) (le_max_left _ _))
  rcases le_max_iff.mp h with h|h
  · have hs : √(|p| *length E) ≤ max 1 (|p| *length E) := by
      have hy : 1 ≤ max 1 (|p| *length E) := le_max_left _ _
      exact Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hy,(le_max_right _ _).trans
        (le_self_pow₀ hy (by decide))⟩
    refine (contrast_linear hd hc (by positivity) h p j).trans ?_
    have he := (mul_le_mul_of_nonneg_left hs hn.le).trans (mode_charge hd hn hp)
    refine le_trans (le_of_eq ?_) (mul_le_mul he (le_max_right 1 (S.w*√|p|))
      (by positivity) (hn.le.trans ha))
    rw [Real.sqrt_mul (abs_nonneg p)]
    linear_combination -E.ε * S.w * √(length E) * Real.sq_sqrt (abs_nonneg p)
  · exact (contrast_root hd hc hn hw h p j).trans
      (mul_le_mul ha (le_max_right _ _) (by positivity) (hn.le.trans ha))

theorem straight_charge (hd : E.valid B) (hc : 1 ≤ C) (hn : 0 < E.ε)
    (hh : bandwidth E S) (hw : 0 < S.w)
    (hu : |u| ≤ (1/C^2)*E.β*straightScale S.w (length E) E.ε)
    (hp : |p| * E.h ≤ 1) (j : ℝ) :
    C*contrast E.β p (0+j) (u+j) ≤ (E.ε+|p| *E.ρ)*max 1 (S.w*|p|) := by
  have hβ := hd.fast
  have hx : 0 ≤ (1/C^2)*E.β := by positivity
  have hr := hd.2.2.2.2.2.1
  have ha : E.ε ≤ E.ε+|p| *E.ρ := le_add_of_nonneg_right (by positivity)
  rw [straightScale,mul_max_of_nonneg _ _ hn.le,mul_max_of_nonneg _ _ hx] at hu
  rcases le_max_iff.mp hu with h|h
  · exact (scale_charge hd hc hn hh h hp j).trans
      (le_mul_of_one_le_right (hn.le.trans ha) (le_max_left _ _))
  · refine (contrast_linear hd hc (by positivity) h p j).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul ha (le_max_right 1 (S.w*|p|)) (by positivity) (hn.le.trans ha))


theorem bandwidth.modes (hh : bandwidth E S) (hd : E.valid B)
    (hu : |u| ≤ E.Ω) (hj : |j| ≤ E.Ω) (hp : |p| * E.h ≤ 1) :
    S.a^2*p^2 ≤ 1*E.β ∧ (p*(u+j))^2 ≤ 1*E.β^3 := by
  have ha := hd.fast
  have hx : |p| *S.a ≤ √E.β := calc
    _ ≤ |p| *(E.h*√E.β) := mul_le_mul_of_nonneg_left hh.2.1 (abs_nonneg _)
    _ ≤ √E.β := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hp
  have hy : |p*(u+j)| ≤ E.β*√E.β := calc
    _ ≤ |p| *(2*E.Ω) := by
      rw [abs_mul,two_mul]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hu hj)) (abs_nonneg _)
    _ ≤ |p| *(E.h*E.β*√E.β) := mul_le_mul_of_nonneg_left hh.2.2 (abs_nonneg _)
    _ ≤ E.β*√E.β := by rw [mul_assoc,← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hp
  constructor
  · have := S.layer
    have h := pow_le_pow_left₀ (by positivity) hx 2
    rwa [mul_pow,sq_abs,mul_comm,Real.sq_sqrt ha.le,← one_mul E.β] at h
  · have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs,mul_pow E.β,Real.sq_sqrt ha.le] at h
    exact h.trans_eq (by ring)

theorem charged_tolerance {A Y : ℝ} (hd : E.valid B)
    (hn : 2*A+1 ≤ E.β*E.ε) (hd₁ : 1 ≤ D)
    (hc : (2*A+1)*contrast E.β p (0+j) (u+j) ≤ (E.ε+|p| *E.ρ)*D)
    (hy : Y ≤ A*(1/E.β+contrast E.β p (0+j) (u+j)*(1/D))) :
    Y ≤ E.ε+|p| *E.ρ := by
  have hβ := hd.fast
  have hr := hd.2.2.2.2.2.1
  have hh : 0 ≤ contrast E.β p (0+j) (u+j) := by unfold contrast; positivity
  have hb : 2*A / E.β ≤ E.ε := (div_le_iff₀ hβ).mpr (by linarith)
  have hc' : 2*A*contrast E.β p (0+j) (u+j)/D ≤ E.ε+|p| *E.ρ :=
    (div_le_iff₀ (zero_lt_one.trans_le hd₁)).mpr (by linarith only [hc,hh])
  simp only [div_eq_mul_inv] at hb hc' hy
  linarith only [hb,hc',hy,mul_nonneg (abs_nonneg p) hr]

end Angular

end Fusion.Transport
