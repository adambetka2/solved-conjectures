module

public import Fusion.Geometry.FlightWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

theorem input_congr (hb : B.contains c k θ) {f g : ℝ → ℝ → ℝ}
    (h : ∀ x y, B.l ≤ x → x+B.l ≤ B.R → B.l ≤ y → y+B.l ≤ B.Q → f x y = g x y) :
    bentInput c k f = bentInput c k g := by
  obtain ⟨hr,hq,_,_,_,hp⟩ := hb
  have he (x : ℝ) (hx : |x-c.d| ≤ c.w+c.b) :
      f (bentX k x (c.sourceY x)) (bentY k x (c.sourceY x)) =
        g (bentX k x (c.sourceY x)) (bentY k x (c.sourceY x)) := by
    obtain ⟨ha,hb,hc,hd⟩ := hp x hx
    exact h _ _ ha (hb.trans_eq hr) hc (hd.trans_eq hq)
  have hc (z : ℝ) (hz : |z-c.d| ≤ c.w) :
      Cell.fan c.p c.b (fun x => f (bentX k x (c.sourceY x)) (bentY k x (c.sourceY x))) z =
      Cell.fan c.p c.b (fun x => g (bentX k x (c.sourceY x)) (bentY k x (c.sourceY x))) z := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hu := mul_nonneg c.width.le (pow_nonneg ht.1 c.p)
    have hv := mul_le_of_le_one_right c.width.le (pow_le_one₀ ht.1 ht.2 (n := c.p))
    have hx : |z+c.b*t^c.p-c.d| ≤ c.w+c.b := by rw [abs_le]; constructor <;> linarith [abs_le.mp hz]
    have hy : |z-c.b*t^c.p-c.d| ≤ c.w+c.b := by rw [abs_le]; constructor <;> linarith [abs_le.mp hz]
    simp only [Cell.litPair,he _ hx,he _ hy]
  unfold bentInput Cell.incident spread
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h₁ := mul_nonneg c.thickness ht.1
  have h₂ := mul_le_of_le_one_right c.thickness ht.2
  exact congrArg₂ (fun x y : ℝ => (x+y)/2)
    (hc (c.d+c.w*t) (by rw [abs_le]; constructor <;> linarith))
    (hc (c.d-c.w*t) (by rw [abs_le]; constructor <;> linarith))

theorem input_path (hb : B.contains c k θ) (u : Test) :
    bentInput c k (fun x y => primitive B u (x,y)) = action c k u := by
  unfold action
  rw [hb.1]
  refine input_congr hb ?_
  intro x y hx _ hy hy'
  have := B.pad
  exact primitive_path (by rw [abs_le]; constructor <;> linarith)
    (by nlinarith [mul_le_mul hx hy this.le (this.le.trans hx)]) u

end Fusion.Geometry.Flight
