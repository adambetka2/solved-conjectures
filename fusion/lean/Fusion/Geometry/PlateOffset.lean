module

public import Fusion.Geometry.PlateReading
public import Fusion.Geometry.SpotArrival

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Survey

open Set Real

variable {D : Hardware} {S : Section} {K V k σ t : ℝ} {T : Survey}

def slice (k u x t : ℝ) : ℝ := bentX k (u+x) t * bentY k (u+x) t

theorem slice_rate (hk : 0 < k) (u x t : ℝ) :
    HasDerivAt (fun v => slice k u v t) (t + bow k (u+x+t)) x := by
  let B := Magnet.mk k 0 0 0 0
  have ht := (B.cross_rate t (u+x) hk).comp x ((hasDerivAt_id' x).const_add u)
  convert ht using 1
  · funext v
    simp [B,slice,Magnet.X,Magnet.Y,Magnet.X₀,Magnet.Y₀,coordinate,stable,
      bentX,bentY,bend]
    rw [add_comm t (u+v)]
    ring
  · simp [B,Magnet.U,normalField,shear,axial,spanPhase,gain,phase,add_comm t (u+x)]

theorem slice_estimate (hk : k ∈ Ioc 0 K) (hs : |σ| = 1) (ht : |t| ≤ D.stripHeight K V)
    {x y : ℝ} (hx : |x| ≤ S.dipoleCap) (hy : |y| ≤ S.dipoleCap) :
    let u := σ * D.planeDistance S + S.M*t
    |slice k u y t - slice k u x t| ≤
      (D.stripHeight K V + K ^ 2 * D.phaseLength S K V ^ 3 / 3) * |y-x| := by
  intro u
  let f (z : ℝ) := slice k u z t
  let I := Icc (-S.dipoleCap) S.dipoleCap
  have hd (z : ℝ) (_ : z ∈ I) : DifferentiableAt ℝ f z :=
    (slice_rate hk.1 u z t).differentiableAt
  have he (z : ℝ) (hz : z ∈ I) :
      ‖deriv f z‖ ≤ D.stripHeight K V + K ^ 2 * D.phaseLength S K V ^ 3 / 3 := by
    have hm := S.nonneg
    have hb : |u+z+t| ≤ D.phaseLength S K V := by
      rw [show u+z+t = σ * D.planeDistance S + z + (1+S.M)*t by unfold u; ring]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ (abs_le.mpr hz))) ?_)
      · rw [abs_mul,hs,one_mul,abs_of_pos (D.plane_positive S)]
      · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+S.M)]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
    rw [Real.norm_eq_abs, show deriv f z = _ from (slice_rate hk.1 u z t).deriv]
    refine (abs_add_le _ _).trans (add_le_add ht ((bow_cap hk.1 hb).trans ?_))
    have hh := (abs_nonneg _).trans hb
    have hw := (wave_loss hk.1 hh).2
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.1.le hk.2 2) (pow_nonneg hh 3)
    linarith
  simpa only [Real.norm_eq_abs,f] using
    (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hd he (abs_le.mp hx) (abs_le.mp hy)

theorem slice_reading (B : Magnet) (D : Hardware) (hb : B.m = S.M) (hk : B.k = k)
    (hs : |σ| = 1) (y : ℝ) :
    let t := y - B.center D.C.D σ
    σ * D.P.R * B.register D.C.D D.P.R σ y =
      slice k (σ * D.planeDistance S + S.M*t) B.translation t := by
  intro t
  have hx : B.X₀ (σ*D.C.D) y =
      σ * D.planeDistance S + S.M*t+B.translation := by
    unfold Magnet.X₀ coordinate Hardware.planeDistance t Magnet.center Magnet.translation
    rw [hb]
    ring
  have hy : B.Y₀ (σ*D.C.D) y = t := by
    unfold Magnet.Y₀ stable t Magnet.center
    ring
  rw [Magnet.register,Magnet.X,Magnet.Y,hx,hy,hk,slice]
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  field_simp [D.P.span.ne']
  linear_combination bentX k (σ * D.planeDistance S + S.M*t+B.translation) t *
    bentY k (σ * D.planeDistance S + S.M*t+B.translation) t * hσ

end Fusion.Geometry.Survey
