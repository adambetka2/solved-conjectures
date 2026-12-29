module

public import Fusion.Geometry.WindowForce
public import Fusion.Geometry.CaptureBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

def cuts (c : Cell) : Margins := ⟨c.R/16,c.R/6,c.R/4,9*c.R/16,16,28⟩

theorem cuts_valid (c : Cell) : (cuts c).valid := by
  have hh := c.span
  refine ⟨?_,?_,?_,?_,by norm_num [cuts],by norm_num [cuts],(by decide : Even 28)⟩ <;> simp only [cuts] <;> linarith

theorem cuts_feed (ht : eligible T) (β u : ℝ) :
    (cuts T.c).fed T.c (field β u) T.E.B.k := by
  intro x hx
  have hy := (ht.2.1.2.2.2.2 x hx).2
  simp only [field,cuts,axes,ite_true]
  exact ⟨ht.2.2 _ hx,hy⟩

theorem cuts_ready (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (hu : |u| ≤ 1) : (cuts c).ready c (field β u) k θ := by
  have hp := c.span
  have hs := shear_small ha hr
  have hh := layer_small hr
  have hf := force_small ha hr hu β
  have hB := floor_large ha hr hβ u
  have h₁ : 17*c.a^2/(c.R/16)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,sq_nonneg c.R]
  have h₂ : 27*c.a^2/(c.R/4)^2 ≤ 1/20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,sq_nonneg c.R]
  have h₃ : Margins.force c (field β u) k c.R/(c.R/16) ≤ 17 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hf,hp]
  have h₄ : Margins.force c (field β u) k c.R/(c.R/4) ≤ 5 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hf,hp]
  have hx : sideWidth c (field β u).e = c.R := by simp [sideWidth,field,hr.1]
  have hy : reach c (field β u).e = c.R := by simp [reach,field]
  norm_num [Margins.ready,cuts,hx,hy]
  constructor <;> linarith only [hB,hβ.1,hs,h₁,h₂,h₃,h₄]

theorem cuts_back (c : Cell) : (cuts c).back ≤ 1/2000000 := by
  have hp := c.span
  have he : c.R/16/(c.R/6) = 3/8 := by field_simp; norm_num
  norm_num [Margins.back,cuts,he]

theorem cuts_side (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hu : |u| ≤ 1) (β : ℝ) (hT : F.weighted ≤ c.R^2) :
    (cuts c).side c (field β u) k F.weighted ≤ 1/2000000 := by
  have hp := c.span
  have hv := force_small ha hr hu β
  have h₁ : Margins.force c (field β u) k c.R*(c.R/4)+27*c.a^2 ≤ c.R^2 := by
    linarith only [mul_le_mul_of_nonneg_right hv hp.le,layer_small hr,sq_nonneg c.R]
  have hx : sideWidth c (field β u).e = c.R := by simp [sideWidth,field,hr.1]
  have hy : reach c (field β u).e = c.R := by simp [reach,field]
  have hz : 9*c.R/16/c.R = 9/16 := by field_simp
  have hn : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  norm_num only [Margins.side,cuts,hx,hy,hz,Nat.cast_ofNat,Nat.reduceSub,
    show (28:ℝ)-1=27 by norm_num]
  have ht := mul_le_mul h₁ hT hn (sq_nonneg _)
  rw [mul_assoc (28/c.R^28*(c.R/4)^24)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity))).trans ?_
  have he : 28/c.R^28*(c.R/4)^24*(c.R^2*c.R^2) = 28/4^24 := by field_simp
  rw [he]
  norm_num

end Fusion.Geometry.Deployment
