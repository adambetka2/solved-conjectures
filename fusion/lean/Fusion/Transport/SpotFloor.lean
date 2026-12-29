module

public import Fusion.Transport.SpotWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry CellTest Gate

variable {S : Cell} {k θ σ ρ s H z x t h A : ℝ}

theorem cutoff_full (ha : 0 < A) (hρ : 0 < ρ) (hl : 2*ρ ≤ |t|) (hu : |t|+2*ρ ≤ A) :
    Gate.cutoff A ρ t = 1 := by
  have he := cutoff_charge ha hρ (by linarith : |t| ≤ A)
  rw [lowLabel_zero hρ hl,lowLabel_zero hρ
    (by linarith [le_abs_self (A-|t|)] : 2*ρ ≤ |(A-|t|)|)] at he
  linarith only [he,(cutoff_range A ρ t).2]

theorem root_span (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hp : 0 < H)
    (ht : |deriv (sampleLabel S k) z| ≤ √(S.R*H)/2) (hx : |x-z| ≤ √(S.R*H)/2) :
    |sampleLabel S k x-sampleLabel S k z| ≤ S.R*H/2 := by
  have hh := mul_le_mul ht hx (abs_nonneg _) (by positivity)
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [← abs_mul,abs_le,div_mul_div_comm,← sq,sq_sqrt (mul_pos S.span hp).le] at hh
  rw [sq_abs,div_pow,sq_sqrt (mul_pos S.span hp).le] at he
  obtain ⟨hl,hr⟩ := label_quadratic hk hm hu z x
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,he,hl,hr,mul_nonneg hm.le (sq_nonneg (x-z)),sq_nonneg (x-z)]

theorem hot_sample (ha : admissible S k θ) (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1)
    (t H x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
    hot S k θ ρ σ t H (bentX k x (S.sourceY x),bentY k x (S.sourceY x)) =
      Gate.cutoff (S.R*S.Q) ρ (sampleLabel S k x) * sampleShare S k θ σ x *
        spot S.R σ t H (sampleLabel S k x) := by
  obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
  rw [hot,marked,test_value ha hρ (branch_sign hb) hl hr]
  rfl

theorem spot_slab (ha : admissible S k θ) (hm : 0 < S.m) (hu : S.m ≤ 1) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hs : 0 < s)
    (hf : nearFocus S k θ σ ρ s z (√(S.R*H))) :
    s*S.incident (slab S (√(S.R*H)/4) z) ≤
      bentInput S k (fun x y => hot S k θ ρ σ (sampleLabel S k z) H (x,y)) := by
  refine slab_compare hs (sqrt_pos_of_pos (mul_pos S.span hp))
    ((hot_smooth S k θ hρ σ (sampleLabel S k z) H).continuous.comp (S.bent_continuous k)) ?_ ?_
  · intro x hx
    dsimp only [Function.comp_apply]
    rw [hot_sample ha hρ hb _ _ _ hx]
    exact mul_nonneg (mul_nonneg (cutoff_range _ _ _).1 (S.curved_at ha _ (branch_sign hb) x hx).1)
      (spot_range _ _ _ _ _).1
  · intro x hx hx'
    obtain ⟨hl,hr,he⟩ := hf.2 x hx hx'
    dsimp only [Function.comp_apply]
    rw [hot_sample ha hρ hb _ _ _ hx,cutoff_full (mul_pos S.span S.depth) hρ hl hr,
      spot_full S.span hb hp (root_span ha.1 hm hu hp hf.1 hx'),one_mul,mul_one]
    exact he

theorem spot_floor (ha : admissible S k θ) (hm : 0 < S.m) (hu : S.m ≤ 1) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hs : 0 < s) (hh : 0 < h) (hh' : h ≤ 1)
    (hw : focusedWidth S z (√(S.R*H)) h) (hf : nearFocus S k θ σ ρ s z (√(S.R*H))) :
    s*h/4 ≤ bentInput S k (fun x y => hot S k θ ρ σ (sampleLabel S k z) H (x,y)) := by
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (slab_floor (sqrt_pos_of_pos (mul_pos S.span hp)) hh hh' hw)
    hs.le).trans (spot_slab ha hm hu hρ hb hp hs hf)

end Island

end Fusion.Transport
