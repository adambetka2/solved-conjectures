module

public import Fusion.Transport.LowExposure
public import Fusion.Transport.ReceiverLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ β e ω Ω Θ K l p b t x y : ℝ} {u : Test} {v : Flow S}

def tiltField (S : Cell) (e p b t : ℝ) : Test := fun w => b*(w.1*w.2)-t+p*stream S e w

def tiltPrice (R Q Ω K p b : ℝ) : ℝ :=
  streamCost R Q K*p+4*diffusionCap R Q K*p^2+rateCost R Q Ω K* |b| +K^2*b^2

theorem tilt_smooth (S : Cell) (e p b t : ℝ) : ContDiff ℝ 2 (tiltField S e p b t) :=
  ((contDiff_const.mul (contDiff_fst.mul contDiff_snd)).sub contDiff_const).add
    (contDiff_const.mul (stream_regular S e))

theorem diagonal_tilt (S : Cell) (e p b t x y i : ℝ) :
    deriv (diagonal x y i (tiltField S e p b t)) 0 = b*(y+i*x)+p*(-2*e*(x-i*y)) := by
  let f (z : ℝ) := (x+z)*(y+i*z)
  have he : Differentiable ℝ f := by unfold f; fun_prop
  have hh : deriv f 0 = y+i*x := by simpa [f] using (diagonal_rates contDiff_id x y i).1
  have hs := (diagonal_smooth (stream_regular S e) x y i).differentiable (by decide)
  have ha := (((he 0).hasDerivAt.const_mul b).sub_const t).add ((hs 0).hasDerivAt.const_mul p)
  rw [hh,stream_deriv] at ha
  exact ha.deriv

theorem orbit_tilt (S : Cell) (e p b t x y : ℝ) :
    deriv (orbit x y (tiltField S e p b t)) 0 = -2*p*e*(x^2+y^2) := by
  have h₁ := flow_left x 0
  have h₂ := flow_right y 0
  have hh := ((((h₁.pow 2).sub (h₂.pow 2)).const_mul e).const_sub S.diameterSq).const_mul p
  have he := ((((h₁.mul h₂).const_mul b).sub_const t).add hh).deriv
  simp only [exp_zero,neg_zero,mul_one,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  refine he.trans ?_
  ring


theorem tilt_noise (ha : admissible S k θ) (hk : S.a ≤ K) (he : |e| = 1)
    (p b t : ℝ) (z : Rect S) :
    dissipation k θ (tiltField S e p b t) z ≤
      (4*diffusionCap S.R S.Q K*p^2+K^2*b^2)*(z.1.val^2+z.2.val^2) := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh := (height_range ha.1.le ha.2.1 hx hy).2
  obtain ⟨_,hg,hg',_⟩ := axis_regular ha le_rfl hx hy
  have hs : 0 ≤ z.1.val^2+z.2.val^2 := by positivity
  have hd : e^2 = 1 := by rw [← sq_abs,he,one_pow]
  unfold dissipation
  rw [orbit_tilt,diagonal_tilt,diagonal_tilt]
  refine (add_le_add (mul_le_of_le_one_left (sq_nonneg _) (hg.trans hg'))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) hh)) (sq_nonneg _))
      (by norm_num))).trans ?_
  calc
    _ = 4*p^2*(z.1.val^2+z.2.val^2)*(z.1.val^2+z.2.val^2) +
        S.a^2*((b^2+4*p^2)*(z.1.val^2+z.2.val^2)) := by ring_nf; rw [hd]; ring
    _ ≤ 4*p^2*(S.R^2+S.Q^2)*(z.1.val^2+z.2.val^2)+
        K^2*((b^2+4*p^2)*(z.1.val^2+z.2.val^2)) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (radius_span hx hy) (by positivity)) hs)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S.layer.le hk 2) (by positivity))
    _ = _ := by unfold diffusionCap; ring

theorem tilt_run (k θ e p b t : ℝ) (v : Flow S) (z : Rect S) :
    moving k θ v (tiltField S e p b t) z = b*current k v z+p*moving k θ v (stream S e) z := by
  have hl : ContDiff ℝ 2 (fun w : ℝ × ℝ => w.1*w.2) := contDiff_fst.mul contDiff_snd
  have hs := stream_regular S e
  have h : tiltField S e p b t = b • (fun w : ℝ × ℝ => w.1*w.2) +
      (fun _ => -t) + p • stream S e := by
    funext w
    simp [tiltField,sub_eq_add_neg]
  have hb : ContDiff ℝ 2 (b • (fun w : ℝ × ℝ => w.1*w.2)) := hl.const_smul b
  have hp : ContDiff ℝ 2 (p • stream S e) := hs.const_smul p
  have ht : ContDiff ℝ 2 (fun _ : ℝ × ℝ => -t) := contDiff_const
  have hbt : ContDiff ℝ 2 (b • (fun w : ℝ × ℝ => w.1*w.2) + (fun _ => -t)) := hb.add ht
  rw [h,moving_add k θ v hbt hp,
    moving_add k θ v hb ht,moving_scale k θ v hl,
    moving_const,add_zero,moving_label,moving_scale k θ v hs]

theorem tilt_rate (ha : admissible S k θ) (ht : θ ≤ Θ) (hk : S.a ≤ K)
    (hf : F.turns k θ e β ω Ω) (hp : 0 < p) (t : ℝ)
    (hc : tiltPrice S.R S.Q Ω K p b ≤ p*β*gainFloor S.R S.Q Θ) (z : Rect S) :
    moving k θ (swirl S k θ e β ω) (tiltField S e p b t) z +
      dissipation k θ (tiltField S e p b t) z ≤
        -(p*β*gainFloor S.R S.Q Θ)*(z.1.val^2+z.2.val^2) := by
  have hr : 4*(k^2*S.a^2) ≤ K^2/S.diameterSq := by
    rw [le_div_iff₀ (size_pos S)]
    linarith only [mul_le_mul_of_nonneg_right (size_small ha) (sq_nonneg S.a),
      pow_le_pow_left₀ S.layer.le hk 2]
  have hs : 0 ≤ z.1.val^2+z.2.val^2 := by positivity
  have hj := (current_abs k (swirl_transverse ha hf.1 β hf.2.2.1) z).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hr) hs)
  have he := le_abs_self (b*current k (swirl S k θ e β ω) z)
  rw [abs_mul] at he
  replace he := he.trans (mul_le_mul_of_nonneg_left hj (abs_nonneg b))
  have hu := mul_le_mul_of_nonneg_left (stream_bound ha ht hk hf.1 hf.2.1 ω z) hp.le
  rw [tilt_run]
  have hq := mul_le_mul_of_nonneg_right hc hs
  unfold tiltPrice rateCost at hq
  unfold Cell.diameterSq at he
  linarith only [hq,he,hu,tilt_noise ha hk hf.1 p b t z]

end Island

end Fusion.Transport
