module

public import Fusion.Transport.ShearBand
public import Fusion.Transport.ShearSlab

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set

theorem shear_bounds : ShearTarget := by
  intro R Q Θ ν l hr hq hΘ hν hl
  obtain ⟨s,C,hs,hc,law⟩ := shear_transfer R Q Θ ν l hr hq hΘ hν hl
  have ht : ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q →
      F.shelteredFlow k θ Θ ν l ζ v → shadow F k ζ s C := by
    rintro S F k θ ζ v rfl rfl h
    exact law S F k θ ζ v rfl rfl h
  refine ⟨s,resolutionCost C s,hs,resolution_pos _ _,shadow.upper hc hs ht,?_⟩
  intro q hq₀
  refine ⟨⟨focusCost C s q 1,focus_pos _ _ _ _,?_⟩,?_⟩
  · rintro S F k θ ζ v rfl rfl h hm hu hq' H hp hH hh r z hz y M
    have h₀ := ht S F k θ ζ v rfl rfl h
    have hj : 0 < r := sqrt_pos_of_pos (mul_pos S.span hp)
    constructor
    · intro a ha ha' hw
      have hx : |z-S.d| ≤ S.w+S.b := by
        rcases hw with ⟨hd,_⟩|⟨_,_,hd,_⟩
        · linarith only [hd,S.width,S.thickness]
        rw [hd,sub_self,abs_zero]
        exact add_nonneg S.thickness S.width.le
      have he := h₀.slab_bound h.valid h.cross.1 hc hs.1 zero_lt_one hm hu hq₀ hq' hp hH hh
        hz hx ha (width_cover hw)
      have hi := mul_le_mul_of_nonneg_left (slab_floor hj ha ha' hw) hs.1.le
      refine le_trans ?_ he
      change s*a/8 ≤ 2*s*S.incident (slab S (r/4) z)-s*1*a/32
      linarith only [hi,mul_pos hs.1 ha]
    · intro hw hP hw' hx
      have he := h₀.tail_bound h.valid h.cross.1 hc hs.1 zero_lt_one le_rfl hm hu hq₀ hq'
        hp hH hh hz hw hw' (fun t _ => by rw [hP,pow_zero,mul_one]; exact hx)
      rw [mul_one] at he
      exact he
  intro δ p hδ hδ'
  let τ := δ/(2*((p:ℝ)+1))
  obtain ⟨hτ,hτ',he⟩ := rigid_tail p hδ hδ'
  refine ⟨focusCost C s q τ,focus_pos _ _ _ _,?_⟩
  rintro S F k θ ζ v rfl rfl hP h hm hu hq' hw H hp hH hh r hw' z hx hz
  have h₀ := ht S F k θ ζ v rfl rfl h
  have hw₀ := hw'.trans (mul_le_of_le_one_left S.thickness hδ')
  rw [show s*(δ/(64*(p+1))) = s*τ/32 by unfold τ; field_simp; ring]
  refine h₀.tail_bound h.valid h.cross.1 hc hs.1 hτ hτ' hm hu hq₀ hq' hp hH hh hz hw hw₀ ?_
  intro t h'
  rw [hP]
  linarith only [hx,mul_le_mul_of_nonneg_left (he t h') S.width.le,mul_le_mul_of_nonneg_left hw hδ.le]

end Fusion.Transport
