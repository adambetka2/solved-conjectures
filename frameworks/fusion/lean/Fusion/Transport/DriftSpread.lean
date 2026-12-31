module

public import Fusion.Transport.Voltage
public import Fusion.Transport.DriftDecision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ ζ : ℝ} {v : Island.Flow S}

namespace Island

def secondCurrent (k : ℝ) (v : Flow S) (z : Rect S) : ℝ :=
  2*(z.1.val*z.2.val)*current k v z + 2*S.a^2*Geometry.normSq k z.1 z.2

theorem moving_square (k θ : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (fun p => (p.1*p.2)^2) z = secondCurrent k v z := by
  let f (x : ℝ) := x^2
  have hf : ContDiff ℝ 2 f := contDiff_id.pow 2
  have hd : deriv f = fun x => 2*x := by
    funext x
    simp [f]
  have he (x : ℝ) : deriv (deriv f) x = 2 := by
    rw [hd]
    simp
  rw [show (fun p : ℝ × ℝ => (p.1*p.2)^2) = tensor f f from funext fun _ => mul_pow _ _ 2,
    moving,generator_tensor k θ hf hf,tensor_advection v hf hf]
  simp only [operate,he]
  simp only [hd,secondCurrent,current,Geometry.normSq,heightSq]
  unfold f
  ring

theorem current_interval (k : ℝ) (hv : transverse v ζ) (z : Rect S) :
    (-(ζ+4*(k^2*S.a^2)))*(z.1.val^2+z.2.val^2) ≤ current k v z ∧
    current k v z ≤ ζ*(z.1.val^2+z.2.val^2) := by
  have hu : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  obtain ⟨hl,hh⟩ := abs_le.mp (hv.2 z)
  unfold current
  unfold across at hl hh
  exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ k^2*S.a^2)],
    by linarith only [hh,show 0 ≤ k^2*S.a^2*(z.1.val+z.2.val)^2 by positivity]⟩

theorem current_abs (k : ℝ) (hv : transverse v ζ) (z : Rect S) :
    |current k v z| ≤ (ζ+4*(k^2*S.a^2))*(z.1.val^2+z.2.val^2) := by
  obtain ⟨hl,hu⟩ := current_interval k hv z
  rw [abs_le,← neg_mul]
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by positivity))⟩

theorem second_interval (ha : admissible S k θ) (hv : transverse v ζ) (z : Rect S) :
    2*spreadRate S k ζ*(z.1.val^2+z.2.val^2) ≤ secondCurrent k v z ∧
    secondCurrent k v z ≤ 2*spreadCost S k ζ*(z.1.val^2+z.2.val^2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hw : |z.1.val*z.2.val| ≤ S.R*S.Q := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) S.span.le
  have ht := mul_le_mul hw (current_abs k hv z) (abs_nonneg _) (mul_pos S.span S.depth).le
  rw [← abs_mul,abs_le] at ht
  have hh : 1-curvature k S.R S.Q ≤ heightSq k z.1 z.2 :=
    sub_le_sub_left (square_charge ha.1.le ha.2.1 hx hy).1 _
  obtain ⟨hl,hu⟩ := norm_range k z.1 z.2
  have hl' := (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ z.1.val^2+z.2.val^2)).trans hl
  unfold spreadRate spreadCost secondCurrent
  constructor
  · linarith only [ht.1,mul_le_mul_of_nonneg_left hl' (sq_nonneg S.a)]
  · linarith only [ht.2,mul_le_mul_of_nonneg_left hu (sq_nonneg S.a)]

end Island

open Island

theorem Flux.spread_law (hs : F.movingSteady k θ v) :
    Integrable (secondCurrent k v) (F.heat : Measure (Rect S)) ∧
    F.spread k = ∫ z, secondCurrent k v z ∂(F.heat : Measure (Rect S)) := by
  obtain ⟨hi,h⟩ := hs (fun t => (t.1*t.2)^2) ((contDiff_fst.mul contDiff_snd).pow 2)
  rw [funext (moving_square k θ v)] at hi
  simp only [moving_square] at h
  exact ⟨hi,sub_eq_iff_eq_add'.mpr h⟩

theorem Flux.projected_spread (ha : Island.admissible S k θ) (hs : F.movingSteady k θ v)
    (hv : Island.transverse v ζ) : F.spreadBounds k ζ := by
  obtain ⟨hi,he⟩ := F.spread_law hs
  have hh := F.output_compare ((continuous_fst.mul continuous_snd).pow 2)
    (continuous_const (y := (S.R*S.Q)^2)) fun x y hx hy =>
      sq_le_sq.mpr (by
        change |x*y| ≤ |S.R*S.Q|
        rw [abs_mul,abs_of_pos (mul_pos S.span S.depth)]
        exact mul_le_mul hx hy (abs_nonneg _) S.span.le)
  rw [F.moving_const hs] at hh
  have hl := integral_mono (F.weighted_integrable.const_mul (2*spreadRate S k ζ)) hi
    fun z => (second_interval ha hv z).1
  have hu := integral_mono hi (F.weighted_integrable.const_mul (2*spreadCost S k ζ))
    fun z => (second_interval ha hv z).2
  rw [integral_const_mul] at hl hu
  rw [← he] at hl hu
  have hk : -spreadCost S k ζ ≤ spreadRate S k ζ := by
    have hc := (curvature_small ha.1.le ha.2.1 S.span S.depth).2
    unfold spreadCost spreadRate
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg S.a),sq_nonneg S.a]
  have hw : 0 ≤ F.weighted := integral_nonneg fun _ => by positivity
  refine ⟨hl,abs_le.mpr ⟨?_,hu⟩,sub_le_sub hh le_rfl⟩
  change 2*spreadRate S k ζ*F.weighted ≤ F.spread k at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hk hw]

end Fusion.Transport
