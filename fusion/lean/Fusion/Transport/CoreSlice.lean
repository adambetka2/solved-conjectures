module

public import Fusion.Transport.SourceEnvelope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry

variable {S : Cell} {t d k h K : ℝ}

def inCore (S : Cell) (k t d x : ℝ) : Prop :=
  |x-S.d| ≤ S.w+S.b ∧ |sampleLabel S k x-t| ≤ 8*d

theorem core_span {x y : ℝ} (hx : inCore S k t d x) (hy : inCore S k t d y) :
    |sampleLabel S k x-sampleLabel S k y| ≤ 16*d :=
  (abs_sub_le _ t _).trans (by rw [abs_sub_comm t]; linarith only [hx.2,hy.2])

theorem core_center {P : ℝ → Prop} (hu : ∀ x y, x < y → P x → P y → y-x ≤ K) :
    ∃ z, ∀ x, P x → |x-z| ≤ K ∨ x = z := by
  by_cases he : ∃ z, P z
  · obtain ⟨z,hz⟩ := he
    refine ⟨z,fun x hx => ?_⟩
    rcases lt_trichotomy x z with hh | hh | hh
    · left; rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hh)]; exact hu x z hh hx hz
    · exact Or.inr hh
    · left; rw [abs_of_pos (sub_pos.mpr hh)]; exact hu z x hh hz hx
  · exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩

def slab (S : Cell) (K z x : ℝ) : ℝ := lowLabel (K*S.Q) ((x-z)*S.Q)

theorem slab_continuous (S : Cell) (K z : ℝ) : Continuous (slab S K z) :=
  (lowLabel_cont _).comp ((continuous_id.sub continuous_const).mul continuous_const)

theorem slab_mass (z : ℝ) (hp : 0 < K) (hh : 0 < h) (hw : labelWidth S h (2*K)) :
    S.incident (slab S K z) ≤ h := by
  rcases le_total h 1 with hm | hm
  · exact Source.slice_mass S z (mul_pos hp S.depth) ⟨hh,hm⟩ (by positivity) hw (by linarith)
  have he := S.incident_compare (slab_continuous S K z) (continuous_const (y := 1)) fun _ _ =>
    (lowLabel_range _ _).2
  rw [Cell.incident_const] at he
  exact he.trans hm

theorem slab_one {z x : ℝ} (S : Cell) (hp : 0 < K) (hx : |x-z| ≤ K ∨ x = z) :
    slab S K z x = 1 := by
  apply lowLabel_full (mul_pos hp S.depth)
  rw [abs_mul,abs_of_pos S.depth]
  exact mul_le_mul_of_nonneg_right (hx.elim id fun e => by simpa [e] using hp.le) S.depth.le

theorem core_out {x : ℝ} (hd : 0 < d) (hx : |x-S.d| ≤ S.w+S.b) (he : ¬inCore S k t d x) :
    lowLabel (4*d) (sampleLabel S k x-t) = 0 := by
  have hh : ¬|sampleLabel S k x-t| ≤ 8*d := fun h => he ⟨hx,h⟩
  exact lowLabel_zero (by positivity) (by linarith)

theorem core_single (hd : 0 < d) (hp : 0 < K) (hh : 0 < h) (hw : labelWidth S h (2*K))
    (hu : ∀ x y, x < y → inCore S k t d x → inCore S k t d y → y-x ≤ K) :
    coreMass S k t d ≤ h := by
  obtain ⟨z,hz⟩ := core_center hu
  refine le_trans (S.incident_compare (core_continuous S k t d) (slab_continuous S K z) ?_)
    (slab_mass z hp hh hw)
  intro x hx
  by_cases he : inCore S k t d x
  · rw [slab_one S hp (hz x he)]
    exact (lowLabel_range _ _).2
  · rw [core_out hd hx he]
    exact (lowLabel_range _ _).1

theorem core_double {P : ℝ → Prop} (hd : 0 < d) (hp : 0 < K) (hh : 0 < h)
    (hw : labelWidth S h (2*K))
    (hu : ∀ x y, x < y → inCore S k t d x → inCore S k t d y → (P x ↔ P y) → y-x ≤ K) :
    coreMass S k t d ≤ 2*h := by
  obtain ⟨u,hn⟩ := core_center (P := fun x => inCore S k t d x ∧ P x) (K := K)
    fun x y hxy hx hy => hu x y hxy hx.1 hy.1 ⟨fun _ => hy.2,fun _ => hx.2⟩
  obtain ⟨v,hv⟩ := core_center (P := fun x => inCore S k t d x ∧ ¬P x) (K := K)
    fun x y hxy hx hy => hu x y hxy hx.1 hy.1 ⟨fun h => (hx.2 h).elim,fun h => (hy.2 h).elim⟩
  have he := slab_continuous S K u
  have hf := slab_continuous S K v
  rw [two_mul]
  refine le_trans ?_ (add_le_add (slab_mass u hp hh hw) (slab_mass v hp hh hw))
  rw [← S.incident_add he hf]
  refine S.incident_compare (core_continuous S k t d) (he.add hf) fun x hx => ?_
  have h₁ : 0 ≤ slab S K u x := (lowLabel_range _ _).1
  have h₂ : 0 ≤ slab S K v x := (lowLabel_range _ _).1
  by_cases hb : inCore S k t d x
  · refine (lowLabel_range _ _).2.trans ?_
    by_cases h : P x
    · rw [slab_one S hp (hn x ⟨hb,h⟩)]; exact le_add_of_nonneg_right h₂
    · rw [slab_one S hp (hv x ⟨hb,h⟩)]; exact le_add_of_nonneg_left h₁
  · rw [core_out hd hx hb]
    exact add_nonneg h₁ h₂

end Island

end Fusion.Transport
