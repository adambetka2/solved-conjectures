module

public import Fusion.Transport.FastFlow
public import Fusion.Transport.ShearBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ : ℝ}

namespace Island

theorem swirl_form (k θ e β ω : ℝ) (z : Rect S) :
    swirl S k θ e β ω z = (e*gain k θ z.1 z.2*(β*z.1.val+ω*z.2.val),
      e*gain k θ z.1 z.2*(ω*z.1.val-β*z.2.val)) := by
  simp only [swirl,gain,mul_assoc]

theorem swirl_continuous (ha : admissible S k θ) (e β ω : ℝ) :
    Continuous (swirl S k θ e β ω) := by
  let v := crossed S k θ (e*β)
  let w := crossed S k θ (e*ω)
  have he : swirl S k θ e β ω = fun z => ((v z).2+(w z).1,(w z).2-(v z).1) := by
    funext z
    simp only [v,w,swirl_form,crossed_form]
    congr 1 <;> ring
  have hv : Continuous v := crossed_continuous ha _
  have hw : Continuous w := crossed_continuous ha _
  rw [he]
  exact (hv.snd.add hw.fst).prodMk (hw.snd.sub hv.fst)

theorem swirl_limited (ha : admissible S k θ) (he : |e| = 1) (hb : 0 ≤ β) (ω : ℝ) :
    limited (swirl S k θ e β ω) (β+|ω|) := by
  refine ⟨by positivity,fun z => ?_⟩
  have hh : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  have hg := pow_le_pow_left₀ (gain_pos ha z).le (gain_range ha z).2 2
  rw [one_pow] at hg
  rw [swirl_form]
  calc
    _ = e^2*gain k θ z.1 z.2^2*((β^2+ω^2)*(z.1.val^2+z.2.val^2)) := by ring
    _ ≤ (β^2+ω^2)*(z.1.val^2+z.2.val^2) := by
      rw [hh,one_mul]
      exact mul_le_of_le_one_left (by positivity) hg
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by linarith only [mul_nonneg hb (abs_nonneg ω),sq_abs ω]) (by positivity)

theorem swirl_across (k θ e β ω : ℝ) (z : Rect S) :
    across (swirl S k θ e β ω) z =
      e*ω*gain k θ z.1 z.2*(z.1.val^2+z.2.val^2) := by
  rw [across,swirl_form]
  ring

theorem swirl_transverse (ha : admissible S k θ) (he : |e| = 1) (β : ℝ) (ho : |ω| ≤ Ω) :
    transverse (swirl S k θ e β ω) Ω := by
  refine ⟨(abs_nonneg _).trans ho,fun z => ?_⟩
  rw [swirl_across,abs_mul,abs_mul,abs_mul,he,one_mul,abs_of_pos (gain_pos ha z),
    abs_of_nonneg (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (gain_range ha z).2).trans ho) (by positivity)

def gainFloor (R Q Θ : ℝ) : ℝ := 1/(2*(1+Θ*(R^2+Q^2)))

theorem gain_floor_pos (R Q : ℝ) (ht : 0 ≤ Θ) : 0 < gainFloor R Q Θ := by
  unfold gainFloor
  positivity

theorem gain_floor (ha : admissible S k θ) (ht : θ ≤ Θ) (z : Rect S) :
    gainFloor S.R S.Q Θ ≤ gain k θ z.1 z.2 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hu := (height_range ha.1.le ha.2.1 hx hy).2
  obtain ⟨hh,hp,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hv : heightSq k z.1 z.2 ≤ √(heightSq k z.1 z.2) :=
    (le_sqrt hh.le hh.le).mpr (by rw [sq]; exact mul_le_of_le_one_left hh.le hu)
  exact (shear_rate ha ht z).1.trans (mul_le_mul_of_nonneg_right hv (one_div_pos.mpr hp).le)

end Island

theorem fast_flow : FastFlowTarget := by
  intro S k θ e β ω ha he hb
  have hv := swirl_continuous ha e β ω
  have hw := swirl_limited ha he hb ω
  exact ⟨hv,hw,moving_exists ha hw hv⟩

end Fusion.Transport
