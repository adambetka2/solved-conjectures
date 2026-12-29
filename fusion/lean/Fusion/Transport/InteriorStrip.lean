module

public import Fusion.Transport.SourceTail

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set

variable {S : Cell} {F : Flux S} {k θ Θ ρ τ σ z t H q s δ : ℝ}

theorem Flux.tail_lower (ha : Island.admissible S k θ) (ht : θ ≤ Θ) (hF : F.curvedSteady k θ)
    (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ S.m*q^2)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q) (hρ : 0 < ρ) (hs : 0 < s)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hw : S.b ≤ S.w) (hw' : √(S.R*H) ≤ S.w)
    (hc : focusScale S.R S.Q Θ ρ (s*τ/4) q*S.a ≤ H)
    (hz : ∀ t ∈ Icc (1-τ) 1, |z-S.d| ≤ S.w+S.b*t^S.p)
    (hf : nearFocus S k θ σ ρ s z (√(S.R*H))) :
    let y := σ*sampleLabel S k z/S.R
    s*τ/32*(√(S.R*H)/S.w) ≤ F.openBand σ (y-H) (y+H) := by
  let t := sampleLabel S k z
  let r := √(S.R*H)
  have hn := ha.2.2.1.trans ht
  have hv := heat_pos S.span S.depth hn
  have hd : blur S.R S.Q Θ*S.a ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) S.layer.le).trans hc
  have hr := sqrt_pos_of_pos (mul_pos S.span hp)
  have hw₀ := S.width.trans_le hw
  have hh : coversWidth S r (r/S.w) := Or.inl (by rw [mul_div_cancel₀ _ hw₀.ne'])
  have hi := fold_envelope ha.1 hm hu hq hq' t (mul_pos S.span hp) (div_pos hr hw₀) hh
  have he := (spot_budget ha ht hF hρ hb hp hH hd t).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hv.le)
      (mul_nonneg (spot_nonneg _ _ _ hρ) (sq_nonneg _))).trans
        (focus_charge hn hρ (by positivity) hq hp hc (div_pos hr hw₀)))
  have hl := (mul_le_mul_of_nonneg_left (tail_floor hw hr hw' hτ hτ' hz) hs.le).trans
    (spot_slab ha hm hu hρ hb hp hs hf)
  unfold t at he
  refine le_trans ?_ (spot_out ha hF hρ hb hp (sampleLabel S k z))
  linarith only [hl,(abs_le.mp he).1]

theorem constant_strip : ConstantStripTarget := by
  intro R Q Θ ρ s q hr hq hn hρ _ hs _ hv
  refine ⟨focusScale R Q Θ ρ (s*1/4) q,(blur_pos hr hq hn).trans_le (le_max_left _ _),?_⟩
  rintro S F k θ rfl rfl he ha ht hF hm hu hv' hw σ hb H hp hH hc r hw' z hz hf
  simpa only [mul_one] using F.tail_lower ha ht hF hm hu hv hv' hb hp hH hρ hs zero_lt_one
    le_rfl hw hw' hc (fun t _ => by rw [he,pow_zero,mul_one]; exact hz) hf

theorem Island.rigid_tail (p : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let τ := δ/(2*((p:ℝ)+1))
    0 < τ ∧ τ ≤ 1 ∧ ∀ t ∈ Icc (1-τ) 1, 1-t^p ≤ δ := by
  have hn : 0 ≤ (p:ℝ) := by positivity
  have ht : δ/(2*((p:ℝ)+1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨by positivity,ht,?_⟩
  intro t hh
  have hp := one_add_mul_le_pow (show -2 ≤ t-1 by linarith [hh.1]) p
  rw [show 1+(t-1) = t by ring] at hp
  have hd : (p:ℝ)*(δ/(2*(p+1))) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hn hδ.le,hδ]
  linarith only [hp,hd,mul_le_mul_of_nonneg_left hh.1 hn]

theorem interior_strip : InteriorStripTarget := by
  intro R Q Θ ρ s q δ p hr hq hn hρ _ hs _ hv hδ hδ'
  let τ := δ/(2*((p:ℝ)+1))
  obtain ⟨hτ,hτ',he⟩ := rigid_tail p hδ hδ'
  refine ⟨focusScale R Q Θ ρ (s*τ/4) q,(blur_pos hr hq hn).trans_le (le_max_left _ _),?_⟩
  rintro S F k θ rfl rfl hP ha ht hF hm hu hv' hw σ hb H hp hH hc r hw' z hz hf
  have hw₀ := hw'.trans (mul_le_of_le_one_left S.thickness hδ')
  rw [show s*(δ/(64*(p+1))) = s*τ/32 by unfold τ; field_simp; norm_num]
  refine F.tail_lower ha ht hF hm hu hv hv' hb hp hH hρ hs hτ hτ' hw hw₀ hc ?_ hf
  intro t h
  rw [hP]
  linarith only [hz,mul_le_mul_of_nonneg_left (he t h) S.width.le,mul_le_mul_of_nonneg_left hw hδ.le]

end Fusion.Transport
