module

public import Fusion.Geometry.PlateCapture

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

def gradient (k θ x y : ℝ) : ℝ :=
  k^2*strength k θ x y + 2*θ*(alongRate k θ x y)^2

theorem gradient_change (k θ x y : ℝ) :
    change k θ x y = -gradient k θ x y * (x^2-y^2) := by
  unfold change gradient alongRate
  ring

theorem gradient_limit (ha : admissible c k θ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    0 ≤ gradient k θ x y ∧ gradient k θ x y*(x^2+y^2) ≤ shearCap c k θ := by
  have ht := ha.2.2.1
  obtain ⟨hh,hp,_,hr⟩ := metric_range ha.1.le ha.2.1 ht hx hy
  have hs : 0 < strength k θ x y := one_div_pos.mpr hp
  have hu := (height_range ha.1.le ha.2.1 hx hy).2
  have hb : alongRate k θ x y ≤ 1 :=
    (mul_le_of_le_one_left hs.le hu).trans hr
  have hb' : 0 ≤ alongRate k θ x y := mul_nonneg hh.le hs.le
  have hd : x^2+y^2 ≤ c.diameterSq := radius_span hx hy
  have h₁ := mul_le_of_le_one_right (sq_nonneg k) hr
  have h₂ : alongRate k θ x y ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hb' hb 2
  have h₃ : 2*θ*alongRate k θ x y^2*(x^2+y^2) ≤ 1/2 := by
    have hn : heightSq k x y^2*(x^2+y^2) ≤ Geometry.normSq k x y :=
      (mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_left hh.le hu)
        (by positivity)).trans (norm_range k x y).1
    unfold alongRate strength
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hn ht,sq_nonneg (1-θ*Geometry.normSq k x y)]
  unfold gradient shearCap
  refine ⟨by positivity,le_min ?_ ?_⟩
  · exact mul_le_mul (add_le_add h₁ (mul_le_of_le_one_right (by positivity) h₂)) hd
      (by positivity) (by positivity)
  rw [add_mul]
  exact add_le_add (mul_le_mul h₁ hd (by positivity) (sq_nonneg k)) h₃

theorem axis_shear (ha : admissible c k θ) (h : inBox c x y) :
    |change k θ x y| ≤ shearCap c k θ := by
  have h₀ (x y : ℝ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
      |change k θ x y| ≤ shearCap c k θ := by
    obtain ⟨hl,hu⟩ := gradient_limit ha hx hy
    rw [gradient_change,abs_mul,abs_neg,abs_of_nonneg hl]
    refine (mul_le_mul_of_nonneg_left ?_ hl).trans hu
    exact abs_le.mpr ⟨by linarith only [sq_nonneg x],by linarith only [sq_nonneg y]⟩
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact h₀ _ _ hx hy
  rw [(axis_flip k θ y x).2.2,abs_neg]
  exact h₀ _ _ hy hx

theorem stream_sharp (ha : admissible c k θ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    |streamRate c k θ x y / 2| ≤ max 2 (k^2*c.a^2+shearCap c k θ)*(x^2+y^2) := by
  obtain ⟨hl,hu⟩ := gradient_limit ha hx hy
  obtain ⟨hb,hg,hi,_⟩ := axis_regular ha le_rfl hx hy
  have hn := (gain_floor_pos _ _ ha.2.2.1).le.trans hb
  have hp := hg.trans hi
  have h₁ : |2*alongRate k θ x y-k^2*c.a^2-gradient k θ x y*(x^2+y^2)| ≤
      max 2 (k^2*c.a^2+shearCap c k θ) := by
    refine abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans ?_,le_trans ?_ (le_max_left _ _)⟩
    · linarith only [hn,hu]
    linarith only [hp,show 0 ≤ k^2*c.a^2 by positivity,
      mul_nonneg hl (by positivity : 0 ≤ x^2+y^2)]
  have h₂ : |x^2-y^2| ≤ x^2+y^2 := by
    exact abs_le.mpr ⟨by linarith only [sq_nonneg x],by linarith only [sq_nonneg y]⟩
  have he : streamRate c k θ x y / 2 =
      (2*alongRate k θ x y-k^2*c.a^2-gradient k θ x y*(x^2+y^2))*(x^2-y^2) := by
    rw [streamRate,gradient_change,alongRate]
    ring
  rw [he,abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

end Fusion.Geometry.Flight
