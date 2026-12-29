module

public import Fusion.Transport.Band
public import Fusion.Transport.CurvedPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {u : Test} {f g : ℝ → ℝ}

def marked (u : Test) (f : ℝ → ℝ) : Test := fun z => u z * f (z.1*z.2)

def slopeCost (k : ℝ) (u : Test) (x y : ℝ) : ℝ :=
  (y-x)*deriv (diagonal x y (-1) u) 0 +
    heightSq k x y*(y+x)*deriv (diagonal x y 1 u) 0 - 2*k^2*(x+y)^2*u (x,y)

theorem marked_smooth (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (marked u f) := hu.mul (hf.comp (contDiff_fst.mul contDiff_snd))

theorem parallel_mark (hu : ContDiff ℝ 2 u) (f : ℝ → ℝ) (k θ x y : ℝ) :
    parallel k θ (marked u f) x y = parallel k θ u x y * f (x*y) := by
  have he : orbit x y (marked u f) = fun t => orbit x y u t * f (x*y) := by
    funext t
    rw [orbit,marked,orbit,flow_label]
  have hc := orbit_smooth hu x y
  have hd : deriv (orbit x y (marked u f)) = fun t => deriv (orbit x y u) t * f (x*y) := by
    rw [he]
    exact funext fun t => deriv_mul_const (hc.differentiable (by decide) t) (f (x*y))
  rw [parallel,parallel,hd,deriv_mul_const ((deriv_smooth hc).differentiable one_ne_zero 0) (f (x*y))]
  ring

theorem product_rates (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) :
    deriv (fun s => f s * g s) t = deriv f t * g t + f t * deriv g t ∧
    deriv (deriv (fun s => f s * g s)) t =
      deriv (deriv f) t * g t + 2*deriv f t*deriv g t + f t*deriv (deriv g) t := by
  have hu (s : ℝ) := (hf.differentiable (by decide) s).hasDerivAt
  have hv (s : ℝ) := (hg.differentiable (by decide) s).hasDerivAt
  have hw := ((deriv_smooth hf).differentiable one_ne_zero t).hasDerivAt
  have hz := ((deriv_smooth hg).differentiable one_ne_zero t).hasDerivAt
  have he : deriv (fun s => f s * g s) = fun t => deriv f t * g t + f t * deriv g t :=
    funext fun s => ((hu s).mul (hv s)).deriv
  rw [he]
  refine ⟨rfl,((hw.mul (hv t)).add ((hu t).mul hz)).deriv.trans ?_⟩
  ring

theorem composition_rates (hf : ContDiff ℝ 2 f) {g d : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (d t) t)
    {t e : ℝ} (he : HasDerivAt d e t) :
    deriv (fun s => f (g s)) t = deriv f (g t)*d t ∧
    deriv (deriv (fun s => f (g s))) t =
      deriv (deriv f) (g t)*(d t)^2 + deriv f (g t)*e := by
  have hu (s : ℝ) := (hf.differentiable (by decide) (g s)).hasDerivAt.comp s (hd s)
  have hv := ((deriv_smooth hf).differentiable one_ne_zero (g t)).hasDerivAt.comp t (hd t)
  have hh : deriv (fun s => f (g s)) = fun s => deriv f (g s)*d s :=
    funext fun s => (hu s).deriv
  rw [hh]
  refine ⟨rfl,(hv.mul he).deriv.trans ?_⟩
  simp only [Function.comp_apply]
  ring

theorem diagonal_rates (hf : ContDiff ℝ 2 f) (x y i : ℝ) :
    deriv (fun t => f ((x+t)*(y+i*t))) 0 = deriv f (x*y)*(y+i*x) ∧
    deriv (deriv (fun t => f ((x+t)*(y+i*t)))) 0 =
      deriv (deriv f) (x*y)*(y+i*x)^2 + deriv f (x*y)*(2*i) := by
  have hd (t : ℝ) : HasDerivAt (fun t => (x+t)*(y+i*t)) (y+i*x+2*i*t) t := by
    convert ((hasDerivAt_id' t).const_add x).mul
      (((hasDerivAt_id' t).const_mul i).const_add y) using 1
    ring
  have he : HasDerivAt (fun t => y+i*x+2*i*t) (2*i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (2*i)).const_add (y+i*x)
  simpa only [mul_zero,add_zero] using composition_rates hf hd he

theorem marked_rates (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (x y i : ℝ) :
    deriv (diagonal x y i (marked u f)) 0 = deriv (diagonal x y i u) 0 * f (x*y) +
      u (x,y)*(deriv f (x*y)*(y+i*x)) ∧
    deriv (deriv (diagonal x y i (marked u f))) 0 =
      deriv (deriv (diagonal x y i u)) 0 * f (x*y) +
      2*deriv (diagonal x y i u) 0*(deriv f (x*y)*(y+i*x)) +
      u (x,y)*(deriv (deriv f) (x*y)*(y+i*x)^2 + deriv f (x*y)*(2*i)) := by
  have hc : ContDiff ℝ 2 (fun t => f ((x+t)*(y+i*t))) :=
    hf.comp ((contDiff_const.add contDiff_id).mul (contDiff_const.add
      (contDiff_const.mul contDiff_id)))
  have he := product_rates (diagonal_smooth hu x y i) hc 0
  have hd : diagonal x y i u 0 = u (x,y) := by simp [diagonal]
  rw [(diagonal_rates hf x y i).2,(diagonal_rates hf x y i).1,hd,mul_zero,add_zero,add_zero] at he
  exact he

theorem perpendicular_mark (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f) (k x y : ℝ) :
    perpendicular k (marked u f) x y =
      perpendicular k u x y * f (x*y) + slopeCost k u x y * deriv f (x*y) +
        Geometry.normSq k x y * u (x,y) * deriv (deriv f) (x*y) := by
  rw [perpendicular,perpendicular,(marked_rates hu hf x y (-1)).2,
    (marked_rates hu hf x y 1).2,(marked_rates hu hf x y 1).1,slopeCost,Geometry.normSq,heightSq]
  ring

end Island

end Fusion.Transport
