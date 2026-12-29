module

public import Fusion.Transport.ShearGrowth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry Gate

def outletUnit (n : ℕ) (R Q : ℝ) : ℝ := 1/(1+moment n (R,Q)*(R^2+Q^2))

def rightWeight (n : ℕ) (R Q ρ : ℝ) : Test := outletUnit n R Q • rightTest n Q ρ

def wallWeight (n : ℕ) (R Q : ℝ) : Test := outletUnit n R Q • wallTest n R

def fractionFloor (n : ℕ) (R Q l : ℝ) : ℝ :=
  min (1/4) (outletUnit n R Q * power n l * l^2/2)

def gapRadius (l : ℝ) : ℝ := l^2/2

variable {S : Cell} {n : ℕ} {R Q k θ Θ ν ρ l x y : ℝ} {v : Flow S}

theorem outlet_pos (n : ℕ) (R Q : ℝ) : 0 < outletUnit n R Q :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (moment_nonneg _ _) (by positivity)))

theorem fraction_range (n : ℕ) (R Q : ℝ) (hl : 0 < l) :
    fractionFloor n R Q l ∈ Set.Ioc 0 (1/4) := by
  have he := outlet_pos n R Q
  unfold fractionFloor power
  exact ⟨by positivity,min_le_left _ _⟩

theorem gap_pos (hl : 0 < l) : 0 < gapRadius l := by unfold gapRadius; positivity

theorem right_regular (n : ℕ) (R Q ρ : ℝ) : ContDiff ℝ 2 (rightWeight n R Q ρ) :=
  contDiff_const.smul (right_smooth _ _ _)

theorem wall_regular (n : ℕ) (R Q : ℝ) : ContDiff ℝ 2 (wallWeight n R Q) :=
  contDiff_const.smul (wall_smooth _ _)

theorem outlet_bound (n : ℕ) (ρ : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    rightWeight n R Q ρ (x,y) ∈ Set.Icc (0:ℝ) 1 ∧ wallWeight n R Q (x,y) ∈ Set.Icc (0:ℝ) 1 := by
  have hn := outlet_pos n R Q
  have hr := power_nonneg n x
  have hq := power_nonneg n y
  have hu := moment_cap n hx hy
  have he := step_range (2*Q*x/ρ)
  have hc : 0 ≤ facePower n Q ρ x := mul_nonneg hr he.1
  have hd : facePower n Q ρ x ≤ moment n (R,Q) :=
    ((mul_le_of_le_one_right hr he.2).trans (le_add_of_nonneg_right hq)).trans hu
  have hx' : 0 ≤ gapSq R x := sub_nonneg.mpr (sq_le_sq.mpr (hx.trans (le_abs_self _)))
  have hy' : 0 ≤ gapSq Q y := sub_nonneg.mpr (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  have h (z : ℝ) (hz : z ≤ moment n (R,Q)*(R^2+Q^2)) : outletUnit n R Q*z ≤ 1 := by
    have hh := moment_nonneg n (R,Q)
    rw [outletUnit,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hz.trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨⟨mul_nonneg hn.le (mul_nonneg hc hy'),h _
    (mul_le_mul hd (by unfold gapSq; linarith only [sq_nonneg y,sq_nonneg R])
       hy' (moment_nonneg _ _))⟩,⟨mul_nonneg hn.le (mul_nonneg hx' hq),h _ (by
      change gapSq R x*power n y ≤ _
      rw [mul_comm]
      exact mul_le_mul ((le_add_of_nonneg_left hr).trans hu)
        (by unfold gapSq; linarith only [sq_nonneg x,sq_nonneg Q]) hx' (moment_nonneg _ _))⟩⟩

theorem pad_product (hl : 0 < l) (hx : l ≤ x) (hy : l ≤ y) :
    2*gapRadius l ≤ x*y := by
  rw [gapRadius,show 2*(l^2/2) = l*l by ring]
  exact mul_le_mul hx hy hl.le (hl.le.trans hx)

theorem pad_square (hl : 0 < l) (hx : l ≤ x) (hx' : x+l ≤ R) : l^2 ≤ gapSq R x := by
  have he := pow_le_pow_left₀ (add_nonneg (hl.le.trans hx) hl.le) hx' 2
  unfold gapSq
  linarith only [he,sq_nonneg x,mul_nonneg (hl.le.trans hx) hl.le]

theorem outlet_floor (n : ℕ) (hl : 0 < l) (hx : l ≤ x) (hx' : x+l ≤ R)
    (hy : l ≤ y) (hy' : y+l ≤ Q) :
    2*fractionFloor n R Q l ≤ rightWeight n R Q (gapRadius l) (x,y) ∧
    2*fractionFloor n R Q l ≤ wallWeight n R Q (x,y) := by
  have hn := outlet_pos n R Q
  have h := min_le_right (1/4 : ℝ) (outletUnit n R Q * power n l * l^2/2)
  have he : 2*fractionFloor n R Q l ≤ outletUnit n R Q * (power n l*l^2) := by
    unfold fractionFloor
    linarith only [h]
  have hv := (pad_product hl hx hy).trans (mul_le_mul_of_nonneg_left
    (show y ≤ Q by linarith only [hy',hl]) (hl.le.trans hx))
  have hg := gap_pos hl
  have hf := (face_power_full n hg (by linarith only [hv,hg] : gapRadius l ≤ x*Q)).eq_of_nhds
  have hr : power n l ≤ power n x := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hl.le hx 2) _
  have hq : power n l ≤ power n y := pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hl.le hy 2) _
  simp only [rightWeight,wallWeight,Pi.smul_apply,smul_eq_mul,rightTest,wallTest,tensor,hf]
  exact ⟨he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hr (pad_square hl hy hy') (sq_nonneg _) (power_nonneg n x)) hn.le),
    he.trans (mul_le_mul_of_nonneg_left (by
      rw [mul_comm (gapSq R x)]
      exact mul_le_mul hq (pad_square hl hx hx') (sq_nonneg _) (power_nonneg n y)) hn.le)⟩

theorem slip_scale {u : Test} (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (c : ℝ) (z : Rect S) : slip k θ v (c • u) z = c*slip k θ v u z := by
  have he (i : ℝ) : deriv (diagonal z.1 z.2 i (c • u)) 0 =
      c * deriv (diagonal z.1 z.2 i u) 0 :=
    deriv_const_mul c ((diagonal_smooth hu _ _ _).differentiable (by decide) _)
  have he' : deriv (orbit z.1 z.2 (c • u)) = fun t => c*deriv (orbit z.1 z.2 u) t :=
    funext fun _ => deriv_const_mul c ((orbit_smooth hu _ _).differentiable (by decide) _)
  simp only [slip,parallel,advection,he,he',deriv_const_mul c
    ((deriv_smooth (orbit_smooth hu _ _)).differentiable one_ne_zero 0)]
  ring

theorem weight_growth (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hρ : 0 < ρ) (hn : dominates n S.R S.Q Θ ν ρ) (z : Rect S)
    (he : ρ ≤ z.1.val*z.2.val) :
    0 ≤ slip k θ v (rightWeight n S.R S.Q ρ) z ∧
    0 ≤ slip k θ v (wallWeight n S.R S.Q) z := by
  obtain ⟨hx,hy⟩ := outlet_growth ha ht hv hρ hn z he
  rw [rightWeight,wallWeight,slip_scale k θ v (right_smooth _ _ _),
    slip_scale k θ v (wall_smooth _ _)]
  exact ⟨mul_nonneg (outlet_pos _ _ _).le hx,mul_nonneg (outlet_pos _ _ _).le hy⟩

def roof (n : ℕ) (R Q : ℝ) : Test := (fun _ => moment n (R,Q)) + (-1 : ℝ) • moment n

theorem roof_smooth (n : ℕ) (R Q : ℝ) : ContDiff ℝ 2 (roof n R Q) :=
  contDiff_const.add (contDiff_const.smul (moment_smooth _))

theorem roof_range (n : ℕ) (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    0 ≤ roof n R Q (x,y) ∧ roof n R Q (x,y) ≤ moment n (R,Q) := by
  simp only [roof,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> linarith only [moment_cap n hx hy,moment_nonneg n (x,y)]

theorem roof_decay (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hn : dominates n S.R S.Q Θ ν ρ) (z : Rect S) :
    moving k θ v (roof n S.R S.Q) z ≤ -moment n (z.1,z.2) := by
  have hm : ContDiff ℝ 2 ((-1:ℝ) • moment n) := contDiff_const.smul (moment_smooth n)
  rw [roof,moving_add k θ v contDiff_const hm,
    moving_scale k θ v (moment_smooth n),moving_const]
  linarith only [moment_dominates ha ht hv hn z]

end Island

end Fusion.Transport
