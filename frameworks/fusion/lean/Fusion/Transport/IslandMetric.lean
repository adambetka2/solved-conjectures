module

public import Fusion.Transport.Island

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry

variable {R Q θ k x y : ℝ}

theorem square_charge (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    k^2*(x+y)^2 ≤ curvature k R Q ∧ curvature k R Q ≤ 1/4 := by
  have hh := (abs_add_le x y).trans (add_le_add hx hy)
  have he : 0 ≤ R+Q := (abs_nonneg _).trans hh
  have hp := pow_le_pow_left₀ (mul_nonneg hk he) hc 2
  rw [mul_pow] at hp
  exact ⟨mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hh.trans (le_abs_self _))) (sq_nonneg _),
    by unfold curvature; linarith⟩

theorem curvature_small (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hr : 0 < R) (hq : 0 < Q) :
    0 ≤ curvature k R Q ∧ curvature k R Q ≤ 1/4 :=
  ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _), (square_charge hk hc
    (show |(0:ℝ)| ≤ R by simpa using hr.le) (show |(0:ℝ)| ≤ Q by simpa using hq.le)).2⟩

theorem height_range (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    3/4 ≤ heightSq k x y ∧ heightSq k x y ≤ 1 := by
  have he := square_charge hk hc hx hy
  exact ⟨by unfold heightSq; linarith only [he.1,he.2], sub_le_self _ (by positivity)⟩

theorem norm_range (k x y : ℝ) :
    heightSq k x y * (x^2+y^2) ≤ Geometry.normSq k x y ∧
    Geometry.normSq k x y ≤ x^2+y^2 := by
  unfold heightSq Geometry.normSq
  exact ⟨by linarith only [show 0 ≤ k^2*(x+y)^2*(x-y)^2 by positivity],
    sub_le_self _ (by positivity)⟩

theorem norm_nonnegative (hh : 0 < heightSq k x y) : 0 ≤ Geometry.normSq k x y :=
  (mul_nonneg hh.le (add_nonneg (sq_nonneg x) (sq_nonneg y))).trans (norm_range k x y).1

theorem metric_range (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    0 < heightSq k x y ∧ 0 < 1+θ*Geometry.normSq k x y ∧
    1/(1+θ*(R^2+Q^2)) ≤ strength k θ x y ∧ strength k θ x y ≤ 1 := by
  have hh : 0 < heightSq k x y := lt_of_lt_of_le (by norm_num) (height_range hk hc hx hy).1
  have hu := norm_nonnegative hh
  have he := (norm_range k x y).2.trans (add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _)))
    (sq_le_sq.mpr (hy.trans (le_abs_self _))))
  have hd : 0 < 1+θ*Geometry.normSq k x y := by positivity
  exact ⟨hh,hd,one_div_le_one_div_of_le hd (add_le_add_right
    (mul_le_mul_of_nonneg_left he hθ) _), (div_le_one hd).mpr (by linarith [mul_nonneg hθ hu])⟩

theorem line_range (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    √(1-curvature k R Q)*(1+θ*(x^2+y^2)) ≤ lineWeight k θ x y ∧
    lineWeight k θ x y ≤ (1+θ*(x^2+y^2))/√(1-curvature k R Q) := by
  have he := square_charge hk hc hx hy
  have hp := (metric_range hk hc hθ hx hy).1
  have hv := (height_range hk hc hx hy).2
  have h₀ : 0 < 1-curvature k R Q := by linarith only [he.2]
  have hl : 1-curvature k R Q ≤ heightSq k x y := by unfold heightSq; linarith only [he.1]
  have hs := sqrt_le_sqrt hl
  obtain ⟨hu,hw⟩ := norm_range k x y
  unfold lineWeight
  constructor
  · refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+θ*(x^2+y^2))).trans ?_
    rw [le_div_iff₀ (by positivity),mul_right_comm, ← sq, sq_sqrt hp.le]
    linarith only [hv,mul_le_mul_of_nonneg_left hu hθ]
  · exact (div_le_div_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left hw hθ) _) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (sqrt_pos_of_pos h₀) hs)

theorem weight_cont (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2) {f g : ℝ → ℝ} {D : Set ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t ∈ D, |f t| ≤ R ∧ |g t| ≤ Q) (θ : ℝ) :
    ContinuousOn (fun t => lineWeight k θ (f t) (g t)) D := by
  unfold lineWeight
  refine ContinuousOn.div ?_ ?_ ?_
  · unfold Geometry.normSq
    fun_prop
  · unfold heightSq
    fun_prop
  · intro t ht
    exact (sqrt_pos_of_pos (lt_of_lt_of_le (by norm_num)
      (height_range hk hc (h t ht).1 (h t ht).2).1)).ne'

end Island

end Fusion.Transport
