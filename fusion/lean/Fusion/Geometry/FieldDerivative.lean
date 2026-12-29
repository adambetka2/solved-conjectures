module

public import Fusion.Geometry.Conjugacy
public import Fusion.Transport.IslandProduct
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Magnet

open Real Transport CellTest

variable (B : Magnet) (x y : ℝ) (hk : 0 < B.k) {f : Test}

def transport (f : Test) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (z.1, -z.2)

theorem orbit_rate (hf : Differentiable ℝ f) (X Y t : ℝ) :
    deriv (Island.orbit X Y f) t = transport f (X * exp t, Y * exp (-t)) := by
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (Island.flow_left X t) (Island.flow_right Y t))).deriv

theorem transport_smooth (hf : ContDiff ℝ 2 f) : Differentiable ℝ (transport f) := by
  have ht : ContDiff ℝ 1 (transport f) :=
    (hf.comp (contDiff_snd (E := ℝ × ℝ))).fderiv_apply contDiff_id
      (contDiff_fst.prodMk contDiff_snd.neg) le_rfl
  exact ht.differentiable one_ne_zero

include hk in
theorem lift_speed (hf : Differentiable ℝ f) :
    HasDerivAt (B.track x y (B.lift f)) (B.h x y * transport f (B.X x y, B.Y x y)) 0 := by
  obtain ⟨hx,hy⟩ := B.speed x y hk
  have h := (hf (B.X x y, B.Y x y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (HasDerivAt.prodMk hx hy)
    (by simp only [origin])
  have he : (B.h x y * B.X x y, -B.h x y * B.Y x y) =
      B.h x y • (B.X x y, -B.Y x y) := by simp [Prod.smul_mk, smul_eq_mul]
  rw [he, map_smul, smul_eq_mul] at h
  exact h

include hk in
theorem pushed (hf : Differentiable ℝ f) :
    B.push (B.lift f) = fun X Y => B.h X Y * transport f (B.X X Y, B.Y X Y) := by
  funext X Y
  exact (B.lift_speed X Y hk hf).deriv

include hk in
theorem norm_speed :
    HasDerivAt (B.track x y (B.lift (fun z => normSq B.k z.1 z.2)))
      (2 * B.h x y ^ 3 * (B.X x y ^ 2 - B.Y x y ^ 2)) 0 := by
  obtain ⟨hx,hy⟩ := B.speed x y hk
  have hs := ((hx.pow 2).add (hy.pow 2)).sub ((((hx.add hy).pow 4).const_mul (B.k ^ 2)).div_const 2)
  simp only [Pi.add_apply, origin] at hs
  convert hs using 1
  · rfl
  · have hh := B.cosine_sq x y hk
    unfold heightSq at hh
    linear_combination 2 * B.h x y * (B.X x y ^ 2 - B.Y x y ^ 2) * hh

def inverseGuide (ℓ : ℝ) : ℝ := 1 / (ℓ ^ 2 * (1 + B.m ^ 2))

include hk in
theorem strength_eq {ℓ : ℝ} (hl : 0 < ℓ) :
    Island.strength B.k (B.inverseGuide ℓ) (B.X x y) (B.Y x y) = B.attenuation ℓ x y := by
  rw [Island.strength, inverseGuide, ← B.velocity_sq x y hk, attenuation]
  field_simp
  ring

include hk in
theorem attenuation_speed {ℓ : ℝ} (hl : 0 < ℓ) :
    HasDerivAt (B.track x y (B.attenuation ℓ))
      (-2 * B.inverseGuide ℓ * B.attenuation ℓ x y ^ 2 * B.h x y ^ 3 *
        (B.X x y ^ 2 - B.Y x y ^ 2)) 0 := by
  have hg := ((B.norm_speed x y hk).const_mul (B.inverseGuide ℓ)).const_add 1
  have hz : 1 + B.inverseGuide ℓ *
      B.track x y (B.lift (fun z => normSq B.k z.1 z.2)) 0 ≠ 0 := by
    rw [origin, lift, ← B.velocity_sq x y hk, inverseGuide]
    positivity
  have hd := hg.inv hz
  rw [← B.strength_eq x y hk hl]
  convert hd using 1
  · funext t
    unfold track
    rw [← B.strength_eq _ _ hk hl]
    simp only [Island.strength, Pi.inv_apply, lift, one_div]
  · rw [origin, lift]
    rw [Island.strength, one_div, inv_pow]
    ring

include hk in
theorem parallel_test {ℓ : ℝ} (hl : 0 < ℓ) (hf : ContDiff ℝ 2 f) :
    B.push (fun X Y => B.attenuation ℓ X Y * B.push (B.lift f) X Y) x y =
      Island.parallel B.k (B.inverseGuide ℓ) f (B.X x y) (B.Y x y) := by
  have hf' := hf.differentiable (by decide)
  have he : deriv (Island.orbit (B.X x y) (B.Y x y) f) =
      Island.orbit (B.X x y) (B.Y x y) (transport f) := by
    funext t
    exact orbit_rate hf' _ _ _
  have ht := transport_smooth hf
  have hd := (B.attenuation_speed x y hk hl).mul
    ((B.height_speed x y hk).mul (B.lift_speed x y hk ht))
  rw [B.pushed hk hf', Island.parallel, he, orbit_rate ht, Island.change, B.strength_eq x y hk hl,
    ← B.cosine_sq x y hk]
  refine hd.deriv.trans ?_
  simp only [Pi.mul_apply, origin, lift, Island.orbit, neg_zero, exp_zero, mul_one]
  ring

end Fusion.Geometry.Magnet
