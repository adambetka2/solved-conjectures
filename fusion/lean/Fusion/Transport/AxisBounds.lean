module

public import Fusion.Transport.AxisRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {k θ β e ω Ω Θ K l x y R Q a : ℝ} {f g : ℝ → ℝ}

theorem axis_regular (ha : admissible S k θ) (ht : θ ≤ Θ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    gainFloor S.R S.Q Θ ≤ alongRate k θ x y ∧
    alongRate k θ x y ≤ gain k θ x y ∧ gain k θ x y ≤ 1 ∧ |change k θ x y| ≤ 5 := by
  let z : Rect S := (⟨x,abs_le.mp hx⟩,⟨y,abs_le.mp hy⟩)
  obtain ⟨hl,hu⟩ := shear_rate ha ht z
  have hh := (height_range ha.1.le ha.2.1 hx hy).2
  obtain ⟨hp,hq,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hv : heightSq k x y ≤ √(heightSq k x y) :=
    (le_sqrt hp.le hp.le).mpr (by rw [sq]; exact mul_le_of_le_one_left hp.le hh)
  exact ⟨hl,mul_le_mul_of_nonneg_right hv (one_div_pos.mpr hq).le,(gain_range ha z).2,hu⟩

theorem inBox.regular (h : inBox S x y) (ha : admissible S k θ) (ht : θ ≤ Θ) :
    gainFloor S.R S.Q Θ ≤ alongRate k θ x y ∧
    alongRate k θ x y ≤ gain k θ x y ∧ gain k θ x y ≤ 1 ∧ |change k θ x y| ≤ 5 := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact axis_regular ha ht hx hy
  obtain ⟨hu,hv,hw⟩ := axis_flip k θ y x
  rw [hu,hv,hw,abs_neg]
  exact axis_regular ha ht hy hx

theorem inBox.noise (h : inBox S x y) (ha : admissible S k θ) :
    3/4*S.a^2 ≤ axisNoise k θ S.a x y ∧ axisNoise k θ S.a x y ≤ S.a^2+x^2 := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le x y).trans h.extent.1) 2
  rw [sq_abs] at hu
  have hh := (mul_le_mul_of_nonneg_left hu (sq_nonneg k)).trans
    (curvature_small ha.1.le ha.2.1 S.span S.depth).2
  obtain ⟨hr,hs,ht,_⟩ := h.regular ha le_rfl
  have hn := (gain_floor_pos _ _ ha.2.2.1).le.trans hr
  unfold axisNoise
  constructor
  · linarith only [mul_nonneg hn (sq_nonneg x),mul_le_mul_of_nonneg_left hh (sq_nonneg S.a),
      sq_nonneg S.a]
  · linarith only [mul_le_mul_of_nonneg_right (hs.trans ht) (sq_nonneg x),
      show 0 ≤ S.a^2*k^2*(x+y)^2 by positivity]

theorem inBox.cap (h : inBox S x y) (ha : admissible S k θ) (hk : S.a ≤ K) :
    0 ≤ axisNoise k θ S.a x y ∧ axisNoise k θ S.a x y ≤ diffusionCap S.R S.Q K := by
  have hu := h.extent.2
  unfold Cell.diameterSq at hu
  exact ⟨(by positivity : 0 ≤ 3/4*S.a^2).trans (h.noise ha).1,(h.noise ha).2.trans
    (by unfold diffusionCap; linarith only [hu,sq_nonneg y,pow_le_pow_left₀ S.layer.le hk 2])⟩

theorem inBox.residual (h : inBox S x y) (ha : admissible S k θ) (hk : S.a ≤ K)
    (he : |e| = 1) (ho : |ω| ≤ Ω) :
    |axisResidual k θ S.a e ω x y| ≤ velocityCap S.R S.Q Ω K := by
  obtain ⟨hr,hs,ht,hc⟩ := h.regular ha le_rfl
  have hn := (gain_floor_pos _ _ ha.2.2.1).le.trans hr
  have hv := hn.trans hs
  have hm := h.extent.1
  have hx : |x| ≤ S.R+S.Q := (le_add_of_nonneg_right (abs_nonneg _)).trans hm
  have hy : |y| ≤ S.R+S.Q := (le_add_of_nonneg_left (abs_nonneg _)).trans hm
  have h₁ : |alongRate k θ x y+change k θ x y| ≤ 6 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hn]
    linarith only [hs,ht,hc]
  have h₂ : |e*ω*gain k θ x y| ≤ Ω := by
    rw [abs_mul,abs_mul,he,one_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans ho
  have h₃ : |S.a^2*k^2*(x+y)| ≤ K^2*(S.R+S.Q)/(S.R^2+S.Q^2) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ S.a^2*k^2)]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans hm) (by positivity : 0 ≤ S.a^2*k^2)).trans ?_
    change _ ≤ K^2*(S.R+S.Q)/S.diameterSq
    rw [le_div_iff₀ (size_pos S)]
    have hh : S.a^2*k^2*S.diameterSq ≤ K^2 := by
      linarith only [mul_le_mul_of_nonneg_left (size_small ha) (sq_nonneg S.a),
        sq_nonneg S.a,pow_le_pow_left₀ S.layer.le hk 2]
    linarith only [mul_le_mul_of_nonneg_right hh (add_pos S.span S.depth).le]
  unfold axisResidual
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
  rw [abs_mul,abs_mul,velocityCap,add_mul (6:ℝ)]
  exact add_le_add (add_le_add (mul_le_mul h₁ hx (abs_nonneg _) (by norm_num))
    (mul_le_mul h₂ hy (abs_nonneg _) ((abs_nonneg _).trans ho))) le_rfl

theorem inBox.speed (h : inBox S x y) (ha : admissible S k θ) (hk : S.a ≤ K)
    (he : |e| = 1) (ho : |ω| ≤ Ω) {A : ℝ} (hb : |β| ≤ A) :
    |axisSpeed k θ S.a e β ω x y| ≤ A*(S.R+S.Q)+velocityCap S.R S.Q Ω K := by
  obtain ⟨hr,hs,ht,_⟩ := h.regular ha le_rfl
  have hv := ((gain_floor_pos _ _ ha.2.2.1).le.trans hr).trans hs
  have hm := (le_add_of_nonneg_right (abs_nonneg y)).trans h.extent.1
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.residual ha hk he ho))
  rw [abs_mul,abs_mul,abs_of_nonneg hv]
  exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) ht).trans hb) hm
    (abs_nonneg _) ((abs_nonneg _).trans hb)

end Island

end Fusion.Transport
