module

public import Fusion.Geometry.Reception
public import Fusion.Geometry.Conjugacy
public import Fusion.Geometry.Orientation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

namespace Magnet

variable (B : Magnet) (x y : ℝ) (hk : 0 < B.k)

include hk in
theorem cross_rate :
    HasDerivAt (fun t => B.X x t * B.Y x t) ((1 + B.m ^ 2) * B.U x y) y := by
  have hx : HasDerivAt (B.X₀ x) B.m y := by
    simpa only [mul_one] using! (((((hasDerivAt_id' y).const_mul B.m).const_add x).add_const
      B.A).add_const (B.m * B.Z)).sub_const B.u
  have hy : HasDerivAt (B.Y₀ x) 1 y :=
    ((((hasDerivAt_id' y).sub_const (B.m * x)).add_const (B.m * (B.A - 0))).sub_const B.Z).add_const B.u
  have hs := hx.add hy
  have hb : HasDerivAt (fun t => bend B.k (B.X₀ x t) (B.Y₀ x t))
      ((B.h x y - 1) * (B.m + 1) / 2) y := by
    convert (((hs.const_mul B.k).sin.div_const B.k).sub hs).div_const 2 using 1
    · rfl
    · simp only [Pi.add_apply, h]
      field_simp
  have hu : HasDerivAt (B.X x) (B.m + (B.h x y - 1) * (B.m + 1) / 2) y := hx.add hb
  have hv : HasDerivAt (B.Y x) (1 + (B.h x y - 1) * (B.m + 1) / 2) y := hy.add hb
  convert hu.mul hv using 1
  linear_combination (B.velocity x y hk).1 - B.m * (B.velocity x y hk).2

include hk in
theorem register_rate (D R s : ℝ) :
    HasDerivAt (B.register D R s) (s * (1 + B.m ^ 2) * B.U (s * D) y / R) y := by
  convert ((B.cross_rate (s * D) y hk).const_mul s).div_const R using 1
  · funext t
    unfold register
    ring
  · ring

theorem on_slab (D s : ℝ) :
    spanPhase B.m (s * D) y + phase B.m B.A B.Z =
      s * ((1 + B.m ^ 2) * D) + B.translation + (1 + B.m) * (y - B.center D s) ∧
    (1 + B.m ^ 2) * B.U (s * D) y =
      s * ((1 + B.m ^ 2) * D) + B.translation + 2 * B.m * (y - B.center D s) +
        (1 + B.m) * bow B.k (spanPhase B.m (s * D) y + phase B.m B.A B.Z) := by
  unfold spanPhase phase translation center U
  constructor
  · ring
  · unfold normalField axial shear gain adjoint spanPhase phase
    field_simp
    ring

end Magnet

namespace Hardware

variable {K V k A Z u s y : ℝ} {S : Section} {D : Hardware}

theorem slab_offset {B : Magnet} (hy : y ∈ D.slab K V B s) :
    |y - B.center D.C.D s| ≤ D.stripHeight K V := by
  rw [slab,mem_Icc] at hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem plane_positive (D : Hardware) (S : Section) : 0 < D.planeDistance S :=
  mul_pos (by positivity) D.C.distance

theorem field_bound (hk : k ∈ Ioc 0 K) (ht : S.state S.M A Z)
    (hu : |u| ≤ S.I) (hs : |s| = 1)
    (hy : y ∈ D.slab K V (Magnet.mk k S.M A Z u) s) :
    |(1 + S.M ^ 2) * (Magnet.mk k S.M A Z u).U (s * D.C.D) y - s * D.planeDistance S| ≤
      D.planeError S K V := by
  let B := Magnet.mk k S.M A Z u
  let p := spanPhase S.M (s * D.C.D) y + phase S.M A Z
  have hn := dipole_bound k ht hu
  have hh := slab_offset hy
  have hm := S.nonneg
  have he : |p| ≤ D.phaseLength S K V := by
    change |spanPhase B.m (s * D.C.D) y + phase B.m B.A B.Z| ≤ _
    rw [(B.on_slab y D.C.D s).1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hn)) ?_)
    · change |s * D.planeDistance S| ≤ _
      rw [abs_mul,hs,one_mul,abs_of_pos (D.plane_positive S)]
    · rw [abs_mul,abs_of_pos (show 0 < 1 + B.m from by dsimp [B]; positivity)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hc : |bow k p| ≤ K ^ 2 * D.phaseLength S K V ^ 3 / 3 := by
    apply (bow_cap hk.1 he).trans
    have hh := (abs_nonneg _).trans he
    have hw := (wave_loss hk.1 hh).2
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.1.le hk.2 2) (pow_nonneg hh 3)
    linarith
  change |(1 + B.m ^ 2) * B.U (s * D.C.D) y - s * ((1 + B.m ^ 2) * D.C.D)| ≤ _
  rw [(B.on_slab y D.C.D s).2, add_assoc, add_assoc, add_sub_cancel_left, ← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hn ?_)) ?_)
  · change |2 * S.M * _| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*S.M)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  · change |(1 + S.M) * bow k p| ≤ _
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1 + S.M)]
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1 + S.M)).trans (by ring_nf; exact le_rfl)

end Hardware

end Fusion.Geometry
