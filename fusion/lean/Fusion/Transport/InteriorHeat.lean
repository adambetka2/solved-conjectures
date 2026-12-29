module

public import Fusion.Transport.HeatWitness

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l x y R Q a ν ρ B M δ : ℝ} {v : Flow S}

theorem limited.increase (hv : limited v ν) (hh : ν ≤ B) : limited v B :=
  ⟨hv.1.trans hh,fun z => (hv.2 z).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hv.1 hh 2) (by positivity))⟩

theorem raw_radius (ha : admissible S k θ) (hv : limited v ν) (z : Rect S) :
    3*S.a^2+(4*alongRate k θ z.1 z.2-2*|change k θ z.1 z.2|-2*ν)*(z.1.val^2+z.2.val^2) ≤
      moving k θ v (moment 0) z := by
  have hh := square_charge ha.1.le ha.2.1 (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have he : 3/2 ≤ momentSide 0 k z.1 z.2 := by
    norm_num [momentSide,sideFactor,exponent]
    linarith only [hh.1,hh.2]
  have h₁ := mul_le_mul_of_nonneg_right (neg_le_abs (change k θ z.1 z.2)) (sq_nonneg z.1.val)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (change k θ z.1 z.2)) (sq_nonneg z.2.val)
  have h₃ := (abs_le.mp (flow_pair hv.1 (hv.2 z))).1
  rw [moment_run]
  simp only [exponent,momentRate,power,alongRate,Nat.cast_zero,zero_add,mul_zero,pow_zero,pow_one]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left he (sq_nonneg S.a)]

theorem radius_global (ha : admissible S k θ) (hv : limited v ν) (z : Rect S) :
    3*S.a^2-(10+2*ν)*(z.1.val^2+z.2.val^2) ≤ moving k θ v (moment 0) z := by
  have hh := shear_rate ha le_rfl z
  have hc : 0 ≤ alongRate k θ z.1 z.2 :=
    (gain_floor_pos _ _ ha.2.2.1).le.trans hh.1
  have h₁ : -(10+2*ν) ≤ 4*alongRate k θ z.1 z.2-2*|change k θ z.1 z.2|-2*ν :=
    by linarith only [hc,hh.2]
  rw [sub_eq_add_neg,← neg_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ (by positivity))).trans (raw_radius ha hv z)

theorem basic_heat (ha : admissible S k θ) (hv : limited v ν)
    (hb : S.diameterSq ≤ B) (hm : (10+2*ν)*S.diameterSq ≤ M)
    (h : ∀ z : Rect S, z.1.val^2+z.2.val^2 ≤ ρ →
      δ*(z.1.val^2+z.2.val^2) ≤ moving k θ v (moment 0) z) :
    withinHeat S k θ v ρ δ B M := by
  refine ⟨moment 0,moment_smooth 0,?_,?_,h⟩
  · intro x y hx hy
    rw [abs_of_nonneg (moment_nonneg _ _)]
    simpa only [moment,power,zero_add,pow_one] using (radius_span hx hy).trans hb
  intro z
  have hn := hv.1
  have hh := (mul_le_mul_of_nonneg_left
    (radius_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property))
    (by positivity : 0 ≤ 10+2*ν)).trans hm
  exact (by linarith only [hh,sq_nonneg S.a] : -M ≤
    3*S.a^2-(10+2*ν)*(z.1.val^2+z.2.val^2)).trans (radius_global ha hv z)

theorem core_heat (ha : admissible S k θ) (ht : θ ≤ Θ) (hv : limited v ν)
    (hb : S.diameterSq ≤ B) (hm : (10+2*ν)*S.diameterSq ≤ M) (hd : δ ≤ 1/2)
    (hp : ρ ≤ centralSize S.R S.Q Θ)
    (he : (12+2*ν)*ρ ≤ 3*S.a^2 ∨ limited v (151/100)) :
    withinHeat S k θ v ρ δ B M := by
  refine basic_heat ha hv hb hm ?_
  intro z hz
  have hs : 0 ≤ z.1.val^2+z.2.val^2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hd hs
  rcases he with he | he
  · have hn := hv.1
    have hu := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 12+2*ν)
    linarith only [hu,he,hs,h₁,radius_global ha hv z]
  obtain ⟨hl,hu⟩ := central_rate ha ht (hz.trans hp)
  have hh : δ ≤ 4*alongRate k θ z.1 z.2-2*|change k θ z.1 z.2|-2*(151/100) :=
    by linarith only [hd,hl,hu]
  exact ((mul_le_mul_of_nonneg_right hh hs).trans (le_add_of_nonneg_left
    (by positivity : 0 ≤ 3*S.a^2))).trans (raw_radius ha he z)

end Island

end Fusion.Transport
