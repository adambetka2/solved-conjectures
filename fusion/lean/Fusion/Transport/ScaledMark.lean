module

public import Fusion.Transport.FlatWeight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Filter Topology

structure Scaled (f : ℝ → ℝ) (x H U : ℝ) : Prop where
  nonneg : 0 ≤ f x
  value : f x ≤ U
  first : |deriv f x| *H ≤ U
  second : |deriv (deriv f) x| *H^2 ≤ U

variable {R Q ρ t x d H U V : ℝ} {f g : ℝ → ℝ}

theorem Scaled.weaken (hf : Scaled f x H U) (h : U ≤ V) : Scaled f x H V :=
  ⟨hf.nonneg,hf.value.trans h,hf.first.trans h,hf.second.trans h⟩

theorem Scaled.product (hH : 0 < H) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hu : Scaled f x H U) (hv : Scaled g x H V) :
    Scaled (fun y => f y*g y) x H (4*U*V) := by
  have he := product_rates hf hg x
  have hp := hu.nonneg.trans hu.value
  have hq := hv.nonneg.trans hv.value
  have hh := mul_nonneg hp hq
  have h₀ := mul_le_mul hu.value hv.value hv.nonneg hp
  have h₁ := mul_le_mul hu.first hv.value hv.nonneg hp
  have h₂ := mul_le_mul hu.value hv.first (by positivity) hp
  have h₃ := mul_le_mul hu.second hv.value hv.nonneg hp
  have h₄ := mul_le_mul hu.first hv.first (by positivity) hp
  have h₅ := mul_le_mul hu.value hv.second (by positivity) hp
  refine ⟨mul_nonneg hu.nonneg hv.nonneg,by linarith only [h₀,hh],?_,?_⟩
  · rw [he.1]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hH.le).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hv.nonneg,abs_of_nonneg hu.nonneg]
    linarith only [h₁,h₂,hh]
  · rw [he.2]
    refine (mul_le_mul_of_nonneg_right
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
    simp only [abs_mul,abs_of_nonneg hv.nonneg,abs_of_nonneg hu.nonneg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h₃,h₄,h₅]

def shutterCost (Q ρ : ℝ) : ℝ := 1+2/ρ*(2*Q)+15/ρ^2*(2*Q)^2

def windowCost (R : ℝ) : ℝ := 2+16/R+304/R^2

def broadCost (R Q ρ : ℝ) : ℝ :=
  let B := flattenedCost (R*Q) ρ
  1+B/R+6*B^2/R^2+(B*(2*Q))/R

theorem scaled_shutter (hq : 0 < Q) (hρ : 0 < ρ) (hp : 0 < H) (hH : H ≤ 2*Q) (x : ℝ) :
    Scaled (shutter ρ) x H (shutterCost Q ρ) := by
  obtain ⟨h₁,h₂⟩ := shutter_rates hρ x
  obtain ⟨hz,hu⟩ := shutter_range ρ x
  unfold shutterCost
  refine ⟨hz,hu.trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))),?_,?_⟩
  · exact (mul_le_mul h₁ hH hp.le (by positivity)).trans ((le_add_of_nonneg_left
      zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  exact (mul_le_mul h₂ (pow_le_pow_left₀ hp.le hH 2) (sq_nonneg _) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))

theorem scaled_kernel (hr : 0 < R) (hp : 0 < H) (t x : ℝ) :
    Scaled (kernel t (R*H)) x H (windowCost R*kernel t (R*H) x) := by
  obtain ⟨h₁,h₂⟩ := kernel_rates (mul_pos hr hp) t x
  have hv := kernel_pos t (R*H) x
  have hl : 1 ≤ windowCost R := by
    unfold windowCost
    linarith only [show 0 ≤ 16/R by positivity,show 0 ≤ 304/R^2 by positivity]
  refine ⟨hv.le,le_mul_of_one_le_left hv.le hl,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans ?_
    rw [show kernel t (R*H) x/(R*H)*H = (1/R)*kernel t (R*H) x by field_simp]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 16) hr.le).trans
      ((le_add_of_nonneg_left (by norm_num)).trans (le_add_of_nonneg_right (by positivity)))) hv.le
  refine (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans ?_
  rw [show 6*kernel t (R*H) x/(R*H)^2*H^2 = (6/R^2)*kernel t (R*H) x by field_simp]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (by norm_num : (6:ℝ) ≤ 304) (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))) hv.le

theorem scaled_spot (hr : 0 < R) (hp : 0 < H) (t x : ℝ) :
    Scaled (spot R 1 t H) x H (windowCost R*kernel t (R*H) x) := by
  have hz : 0 ≤ windowCost R := by unfold windowCost; positivity
  rcases le_or_gt |x-t| (R*H) with hx|hx
  · have hh := kernel_half (mul_pos hr hp) hx
    have hu := spot_range R 1 t H x
    have hd := label_rates hr (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
      (by positivity : 0 < H/2) (1*t/R-H) (1*t/R+H) x
    have he := mul_le_mul_of_nonneg_left hh hz
    unfold windowCost at he
    have ha : 0 ≤ 16/R := by positivity
    have hb : 0 ≤ 304/R^2 := by positivity
    refine ⟨hu.1,hu.2.trans (by unfold windowCost; linarith only [he,ha,hb]),?_,?_⟩
    · refine (mul_le_mul_of_nonneg_right hd.1 hp.le).trans ?_
      rw [show 4*(1/(R*(H/2)))*H = 16/R/2 by field_simp; ring]
      unfold windowCost
      linarith only [he,ha,hb]
    refine (mul_le_mul_of_nonneg_right hd.2 (sq_nonneg _)).trans ?_
    rw [show 38*(1/(R*(H/2)))^2*H^2 = 304/R^2/2 by field_simp; ring]
    unfold windowCost
    linarith only [he,ha,hb]
  have he := spot_quiet hr (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) hp hx
  have hh := mul_nonneg hz (kernel_pos t (R*H) x).le
  constructor <;> simp [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq,hh]

end Island

end Fusion.Transport
