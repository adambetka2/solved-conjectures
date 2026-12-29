module

public import Fusion.Transport.TransverseStrip
public import Fusion.Transport.SpotCost
public import Fusion.Transport.SpotFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ t H q s h z : ℝ}

theorem Island.width_cover {r : ℝ} (hw : focusedWidth S z r h) : coversWidth S r h := by
  rcases hw with ⟨_,he⟩ | ⟨_,hp,_,he⟩
  · exact Or.inl he.ge
  · exact Or.inr ⟨hp,he.ge⟩

theorem Flux.fold_upper (ha : Island.admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ S.m*q^2)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q) (hc : blur S.R S.Q Θ*S.a ≤ H)
    (hh : 0 < h) (hw : coversWidth S (√(S.R*H)) h) (y : ℝ) :
    F.closedBand σ (y-H) (y+H) ≤ 256*q*h := by
  refine (F.closed_focus ha ht hs hb hp hH hc y).trans ?_
  refine (mul_le_mul_of_nonneg_left (fold_envelope ha.1 hm hu hq hq' _ (mul_pos S.span hp) hh hw)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact le_of_eq (by ring)

theorem Flux.fold_lower (ha : Island.admissible S k θ) (ht : θ ≤ Θ) (hF : F.curvedSteady k θ)
    (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q) (hq' : 1 ≤ S.m*q^2)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q) (hρ : 0 < ρ) (hs : 0 < s)
    (hc : focusScale S.R S.Q Θ ρ s q*S.a ≤ H) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : focusedWidth S z (√(S.R*H)) h) (hf : nearFocus S k θ σ ρ s z (√(S.R*H))) :
    let y := σ*sampleLabel S k z/S.R
    s*h/8 ≤ F.openBand σ (y-H) (y+H) := by
  let t := sampleLabel S k z
  have hn := ha.2.2.1.trans ht
  have hv := heat_pos S.span S.depth hn
  have hd : blur S.R S.Q Θ*S.a ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) S.layer.le).trans hc
  have hi := fold_envelope ha.1 hm hu hq hq' t (mul_pos S.span hp) hh (width_cover hw)
  have he := (spot_budget ha ht hF hρ hb hp hH hd t).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hv.le)
      (mul_nonneg (spot_nonneg _ _ _ hρ) (sq_nonneg _))).trans (focus_charge hn hρ hs hq hp hc hh))
  have hl := spot_floor ha hm hu hρ hb hp hs hh hh' hw hf
  unfold t at he
  refine le_trans ?_ (spot_out ha hF hρ hb hp (sampleLabel S k z))
  linarith only [hl,(abs_le.mp he).1]

theorem hot_strip : ResolutionTarget := by
  intro R Q Θ ρ s q hr hq hn hρ _ hs _ hv
  refine ⟨focusScale R Q Θ ρ s q,(blur_pos hr hq hn).trans_le (le_max_left _ _),?_⟩
  rintro S F k θ rfl rfl ha ht hF hm hu hv' σ hb H hp hH hc h hh
  have hd := (mul_le_mul_of_nonneg_right (le_max_left _ _) S.layer.le).trans hc
  exact ⟨fun hw => F.fold_upper ha ht hF hm hu hv hv' hb hp hH hd hh hw,
    fun hh' _ hw hf => F.fold_lower ha ht hF hm hu hv hv' hb hp hH hρ hs hc hh hh' hw hf⟩

end Fusion.Transport
