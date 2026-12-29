module

public import Fusion.Transport.InteriorHeat

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a ν ρ B M δ : ℝ} {v : Flow S}

def stretch (a e : ℝ) : Test := axial e (fun x => 10*root a x) (fun y => -1*root a y)

theorem stretch_smooth (ha : 0 < a) (e : ℝ) : ContDiff ℝ 2 (stretch a e) :=
  axial_smooth _ (contDiff_const.mul (root_smooth ha)) (contDiff_const.mul (root_smooth ha))

theorem stretch_bound (ha : 0 < a) (hk : a ≤ K) (e : ℝ)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    |stretch a e (x,y)| ≤ 11*(K+R+Q) := by
  have hh : root a x ≤ K+R+Q := by linarith only [(root_le ha x).2.2,hk,hx,hy,abs_nonneg y]
  have hu : root a y ≤ K+R+Q := by linarith only [(root_le ha y).2.2,hk,hx,hy,abs_nonneg x]
  have hl := root_pos ha x
  have hv := root_pos ha y
  unfold stretch axial
  split <;> rw [abs_le] <;> constructor <;> linarith only [hh,hu,hl,hv]

theorem stretch_form (S : Cell) (k θ β ω : ℝ) (he : |e| = 1) (z : Rect S) :
    ∃ x y : ℝ, inBox S x y ∧ x^2+y^2 = z.1.val^2+z.2.val^2 ∧
      moving k θ (swirl S k θ e β ω) (stretch S.a e) z =
      10*axisRate k θ S.a e β ω (root S.a) x y-axisRate k θ S.a e (-β) ω (root S.a) y x := by
  obtain ⟨x,y,h,hx,hy⟩ := axial_lower k θ β ω he
    (f := fun x => 10*root S.a x) (contDiff_const.mul (root_smooth S.layer))
    (g := fun y => -1*root S.a y) (contDiff_const.mul (root_smooth S.layer)) z
  refine ⟨x,y,h,hx,?_⟩
  rw [stretch,hy,axis_scale _ _ _ _ _ _ (root_smooth S.layer),
    axis_scale _ _ _ _ _ _ (root_smooth S.layer)]
  ring

theorem stretch_growth (ha : admissible S k θ) (ht : θ ≤ Θ)
    (he : |e| = 1) (ho : |ω| ≤ 1/100) (hc : k^2*S.a^2 ≤ 1/100)
    (hb : 3/2 ≤ β) (z : Rect S) (hs : z.1.val^2+z.2.val^2 ≤ centralSize S.R S.Q Θ) :
    1/(10*(1+S.R+S.Q))*(z.1.val^2+z.2.val^2) ≤
      moving k θ (swirl S k θ e β ω) (stretch S.a e) z := by
  obtain ⟨x,y,h,hz,hw⟩ := stretch_form S k θ β ω he z
  have hl := (root_gradient ha ht h he ho hc hb (hz.le.trans hs)).1
  have hu := (root_gradient ha ht h.flip he ho hc hb
    ((add_comm _ _).le.trans (hz.le.trans hs))).2
  have hm := h.extent.1
  have hr := S.span
  have hq := S.depth
  rw [← hz,hw]
  refine le_trans (b := (|x|+|y|)/10) ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hm (add_nonneg (abs_nonneg x) (abs_nonneg y))
    linarith only [hh,sq_abs x,sq_abs y,abs_nonneg x,abs_nonneg y,
      mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  linarith only [hl,hu,(root_le S.layer x).1,(root_le S.layer x).2.1,(root_le S.layer y).2.1,
    abs_nonneg x,abs_nonneg y,S.layer]

theorem stretch_heat (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hl : β ≤ ν)
    (ho : |ω| ≤ 1/100) (hc : k^2*S.a^2 ≤ 1/100) (hb : 3/2 ≤ β)
    (hv : 11*(K+S.R+S.Q) ≤ B)
    (hm : 11*(K+(ν*(S.R+S.Q)+velocityCap S.R S.Q Ω K)) ≤ M)
    (hp : ρ ≤ centralSize S.R S.Q Θ) :
    withinHeat S k θ (swirl S k θ e β ω) ρ (1/(10*(1+S.R+S.Q))) B M := by
  refine ⟨stretch S.a e,stretch_smooth S.layer e,
    fun _ _ hx hy => (stretch_bound S.layer hk e hx hy).trans hv,?_,
    fun z hz => stretch_growth ha ht hf.1 ho hc hb z (hz.trans hp)⟩
  intro z
  obtain ⟨x,y,h,_,hw⟩ := stretch_form S k θ β ω hf.1 z
  have hn := abs_of_nonneg hf.2.1
  have h₁ := abs_le.mp (root_abs h ha hk hf.1 hf.2.2.1 (hn.le.trans hl))
  have h₂ := abs_le.mp (root_abs h.flip ha hk hf.1 hf.2.2.1
    ((abs_neg β).le.trans (hn.le.trans hl)))
  rw [hw]
  linarith only [h₁.1,h₂.2,hm]

end Island

end Fusion.Transport
