module

public import Fusion.Transport.DriftExposure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {v w : Flow S} {k θ ω η : ℝ}

def gain (k θ x y : ℝ) : ℝ := √(heightSq k x y)*strength k θ x y

theorem gain_range (ha : admissible S k θ) (z : Rect S) :
    √(1-curvature k S.R S.Q)/S.factor θ ≤ gain k θ z.1 z.2 ∧
    gain k θ z.1 z.2 ≤ 1 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨_,hp,hl,hu⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hr : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
  have hb : 1-curvature k S.R S.Q ≤ heightSq k z.1 z.2 :=
    sub_le_sub_left (square_charge ha.1.le ha.2.1 hx hy).1 _
  constructor
  · rw [div_eq_mul_one_div]
    exact mul_le_mul (sqrt_le_sqrt hb) hl (one_div_nonneg.mpr (zero_le_one.trans
      (S.factor_one ha.2.2.1))) (sqrt_nonneg _)
  · exact (mul_le_of_le_one_left hr.le
      ((sqrt_le_sqrt (height_range ha.1.le ha.2.1 hx hy).2).trans_eq sqrt_one)).trans hu

theorem gain_pos (ha : admissible S k θ) (z : Rect S) : 0 < gain k θ z.1 z.2 := by
  have ht := (curvature_small ha.1.le ha.2.1 S.span S.depth).2
  exact lt_of_lt_of_le (div_pos (sqrt_pos_of_pos (by linarith only [ht]))
    (zero_lt_one.trans_le (S.factor_one ha.2.2.1))) (gain_range ha z).1

theorem crossed_continuous (ha : admissible S k θ) (ω : ℝ) :
    Continuous (crossed S k θ ω) := by
  have hx : Continuous (fun z : Rect S => z.1.val) := continuous_fst.subtypeVal
  have hy : Continuous (fun z : Rect S => z.2.val) := continuous_snd.subtypeVal
  have hr : Continuous (fun z : Rect S => strength k θ z.1 z.2) := by
    refine continuous_const.div ?_ fun z => (metric_range ha.1.le ha.2.1 ha.2.2.1
      (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).2.1.ne'
    unfold Geometry.normSq
    fun_prop
  have hh : Continuous (fun z : Rect S => heightSq k z.1 z.2) :=
    continuous_const.sub (continuous_const.mul ((hx.add hy).pow 2))
  have he := ((continuous_const (y := ω)).mul hh.sqrt).mul hr
  exact (he.mul hy).prodMk (he.mul hx)

theorem crossed_form (S : Cell) (k θ ω : ℝ) (z : Rect S) :
    crossed S k θ ω z = (ω*gain k θ z.1 z.2*z.2.val,ω*gain k θ z.1 z.2*z.1.val) := by
  simp only [crossed,gain,mul_assoc]

theorem residual_dot (hv : limited (v-crossed S k θ ω) η) (z : Rect S) :
    |z.2.val*(v z).1+z.1.val*(v z).2 -
      ω*gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)| ≤ η*(z.1.val^2+z.2.val^2) := by
  have he := flow_cross hv z
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,crossed_form] at he
  convert he using 2
  ring

private theorem sum_limited {x y p q t l : ℝ} (hn : 0 ≤ η) (ht : |t| ≤ l)
    (hv : (p-t*y)^2+(q-t*x)^2 ≤ η^2*(x^2+y^2)) :
    p^2+q^2 ≤ (l+η)^2*(x^2+y^2) := by
  have hd := flow_pair (x := y) (y := x) (p := p-t*y) (q := q-t*x) hn
    (by rw [add_comm (y^2)]; exact hv)
  rw [add_comm (y^2)] at hd
  have he := (le_abs_self (t*(y*(p-t*y)+x*(q-t*x)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul ht hd (abs_nonneg _) ((abs_nonneg _).trans ht)))
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  linarith only [hv,he,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x^2+y^2)]

theorem residual_limited (ha : admissible S k θ) (hv : limited (v-crossed S k θ ω) η) :
    limited v (|ω|+η) := by
  refine ⟨add_nonneg (abs_nonneg _) hv.1,fun z => ?_⟩
  have he := hv.2 z
  simp only [Pi.sub_apply,Prod.fst_sub,Prod.snd_sub,crossed_form] at he
  apply sum_limited hv.1 _ he
  rw [abs_mul,abs_of_pos (gain_pos ha z)]
  exact mul_le_of_le_one_right (abs_nonneg _) (gain_range ha z).2

theorem crossed_limited (ha : admissible S k θ) (ω : ℝ) :
    limited (crossed S k θ ω) |ω| := by
  have he : limited (crossed S k θ ω - crossed S k θ ω) 0 :=
    ⟨le_rfl,fun _ => by simp⟩
  simpa only [add_zero] using residual_limited ha he

theorem crossed_exists (ha : admissible S k θ) (ω : ℝ) :
    ∃ F : Flux S, F.movingSteady k θ (crossed S k θ ω) :=
  moving_exists ha (crossed_limited ha ω) (crossed_continuous ha ω)

theorem polarity_interval (ha : admissible S k θ) (hw : 0 ≤ ω)
    (hp : limited (v-crossed S k θ ω) η) (hm : limited (w-crossed S k θ (-ω)) η)
    (z : Rect S) :
    let s := z.1.val^2+z.2.val^2
    let ν := ω+η
    let g := ω*√(1-curvature k S.R S.Q)/S.factor θ-η
    let α := k^2*S.a^2
    (g-4*α)*s ≤ current k v z ∧ current k v z ≤ ν*s ∧
    (-(ν+4*α))*s ≤ current k w z ∧ current k w z ≤ -g*s := by
  let s := z.1.val^2+z.2.val^2
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp (residual_dot hp z)
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp (residual_dot hm z)
  obtain ⟨hl,hu⟩ := gain_range ha z
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hw) hs
  rw [← mul_div_assoc] at ht
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hw) hs
  have hd : (z.1.val+z.2.val)^2 ≤ 2*s := by
    unfold s
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  have hc := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ k^2*S.a^2)
  have hc' : 0 ≤ k^2*S.a^2*(z.1.val+z.2.val)^2 := by positivity
  unfold s at ht he hc
  dsimp only [current]
  exact ⟨by linarith only [hp₁,ht,hc],by linarith only [hp₂,he,hc'],
    by linarith only [hm₁,he,hc],by linarith only [hm₂,ht,hc']⟩

end Island

end Fusion.Transport
