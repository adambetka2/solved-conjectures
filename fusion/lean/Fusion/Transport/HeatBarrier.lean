module

public import Fusion.Transport.HeatKernel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ x y : ℝ}

theorem size_pos (S : Cell) : 0 < S.diameterSq :=
  add_pos (sq_pos_of_pos S.span) (sq_pos_of_pos S.depth)

theorem size_small (ha : admissible S k θ) : k^2*S.diameterSq ≤ 1/4 :=
  (mul_le_mul_of_nonneg_left (show S.diameterSq ≤ (S.R+S.Q)^2 by
    unfold Cell.diameterSq; linarith [mul_pos S.span S.depth]) (sq_nonneg k)).trans
      (curvature_small ha.1.le ha.2.1 S.span S.depth).2

def barrier (S : Cell) (k : ℝ) : Test := fun z => 2*S.diameterSq-potential k z

theorem barrier_smooth (S : Cell) (k : ℝ) : ContDiff ℝ 2 (barrier S k) :=
  contDiff_const.sub (potential_smooth k)

theorem barrier_value (ha : admissible S k θ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    0 ≤ barrier S k (x,y) ∧ barrier S k (x,y) ≤ 2*S.diameterSq := by
  have hp := size_pos S
  have hh : potential k (x,y) ≤ S.diameterSq + k^2*S.diameterSq^2 := radius_cap k hx hy
  have he : 0 ≤ potential k (x,y) := by unfold potential radius; positivity
  unfold barrier
  exact ⟨by linarith only [hh,hp,mul_le_mul_of_nonneg_right (size_small ha) hp.le],sub_le_self _ he⟩

theorem barrier_floor (ha : admissible S k θ) (z : Rect S) :
    generator k θ (barrier S k) z ≤ -(3/S.factor θ^2)*(z.1.val^2+z.2.val^2) := by
  have he : barrier S k = (fun _ => 2*S.diameterSq) + (-1:ℝ) • (potential k) := by
    ext x; simp [barrier,sub_eq_add_neg]
  rw [he,generator_add k θ contDiff_const (cmp_scale (potential_smooth k) (-1)),
    generator_const,generator_scale k θ (potential_smooth k)]
  linarith only [generator_radius ha z,sq_nonneg S.a]

theorem barrier_deriv (S : Cell) (k x y i : ℝ) :
    deriv (diagonal x y i (barrier S k)) 0 = -((1+2*k^2*(x^2+y^2))*(2*(x+i*y))) := by
  have he : diagonal x y i (barrier S k) = fun t => 2*S.diameterSq-diagonal x y i (potential k) t := rfl
  rw [he,deriv_const_sub,(diagonal_radius k x y i).1]

theorem constant_slope (ha : admissible S k θ) (x y : ℝ) :
    |slopeCost k (fun _ => 1) x y| * S.diameterSq ≤ x^2+y^2 := by
  have hs : slopeCost k (fun _ => 1) x y = -(2*k^2*(x+y)^2) := by
    have hd (i : ℝ) : diagonal x y i (fun _ => 1) = fun _ => 1 := rfl
    simp [slopeCost,hd]
  rw [hs,abs_neg,abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (size_small ha) (sq_nonneg (x+y)),sq_nonneg (x-y)]

theorem barrier_slope (ha : admissible S k θ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    |slopeCost k (barrier S k) x y| ≤ 8*(x^2+y^2) := by
  have hr : x^2+y^2 ≤ S.diameterSq := radius_span hx hy
  have hw : 2*(1+2*k^2*(x^2+y^2)) ≤ 3 := by
    linarith only [size_small ha,mul_le_mul_of_nonneg_left hr (sq_nonneg k)]
  have he := height_range ha.1.le ha.2.1 hx hy
  have hh : 0 < heightSq k x y := by linarith only [he.1]
  obtain ⟨hl,hu⟩ := barrier_value ha hx hy
  have hd : 2*k^2*(x+y)^2*barrier S k (x,y) ≤ 2*(x^2+y^2) := by
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*k^2*(x+y)^2),
      mul_le_mul_of_nonneg_right (size_small ha) (sq_nonneg (x+y)),sq_nonneg (x-y)]
  have h₁ := mul_le_mul_of_nonneg_right hw (sq_nonneg (x-y))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (by positivity : 0 ≤ 2*(1+2*k^2*(x^2+y^2))) he.2 |>.trans hw) (sq_nonneg (x+y))
  have hp : 0 ≤ 2*(1+2*k^2*(x^2+y^2))*(x-y)^2 := by positivity
  have hq : 0 ≤ 2*(1+2*k^2*(x^2+y^2))*heightSq k x y*(x+y)^2 := by positivity
  have hn : 0 ≤ 2*k^2*(x+y)^2*barrier S k (x,y) := by positivity
  rw [slopeCost,barrier_deriv,barrier_deriv,abs_le]
  constructor <;> linarith only [h₁,h₂,hp,hq,hn,hd,sq_nonneg x,sq_nonneg y]

end Island

end Fusion.Transport
