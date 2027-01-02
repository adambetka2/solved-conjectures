module

public import Fusion.Transport.DriftOperator
public import Fusion.Transport.MarkedOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u : Test} {g : ℝ → ℝ}

theorem probe_smooth (b : ℝ) : ContDiff ℝ 2 (probe b) := by
  unfold probe
  by_cases hb : b = 0
  · simp only [hb,↓reduceIte]
    exact contDiff_id
  simp only [hb,↓reduceIte]
  fun_prop

theorem probe_first (b x : ℝ) : HasDerivAt (probe b) (exp (-b*x)) x := by
  by_cases hb : b = 0
  · subst b
    unfold probe
    simpa using hasDerivAt_id' x
  convert (((((hasDerivAt_id' x).const_mul (-b)).exp).const_sub 1).div_const b) using 1
  · funext t
    simp [probe,hb]
  field_simp

theorem probe_second (b x : ℝ) :
    deriv (deriv (probe b)) x = exp (-b*x)*(-b) := by
  rw [show deriv (probe b) = fun t => exp (-b*t) from funext fun t => (probe_first b t).deriv]
  simpa using (((hasDerivAt_id' x).const_mul (-b)).exp).deriv

theorem probe_mono (b : ℝ) : StrictMono (probe b) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(probe_first b x).deriv]
  exact exp_pos _

def dissipation (k θ : ℝ) (u : Test) (z : Rect S) : ℝ :=
  heightSq k z.1 z.2*strength k θ z.1 z.2*(deriv (orbit z.1 z.2 u) 0)^2 +
    S.a^2*((deriv (diagonal z.1 z.2 (-1) u) 0)^2 +
      heightSq k z.1 z.2*(deriv (diagonal z.1 z.2 1 u) 0)^2)/2

private theorem probe_path (b : ℝ) (hg : ContDiff ℝ 2 g) :
    deriv (fun s => probe b (g s)) 0 = exp (-b*g 0)*deriv g 0 ∧
    deriv (deriv (fun s => probe b (g s))) 0 =
      exp (-b*g 0)*(deriv (deriv g) 0 - b*(deriv g 0)^2) := by
  have he := composition_rates (probe_smooth b)
    (fun t => (hg.differentiable (by decide) t).hasDerivAt)
    (((deriv_smooth hg).differentiable one_ne_zero 0).hasDerivAt)
  rw [(probe_first b _).deriv,probe_second] at he
  rw [he.1,he.2]
  exact ⟨rfl,by ring⟩

theorem moving_probe (k θ b : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u) (z : Rect S) :
    moving k θ v (fun p => probe b (u p)) z =
      exp (-b*u (point z)) * (moving k θ v u z - b*dissipation k θ u z) := by
  have ho : orbit z.1 z.2 (fun p => probe b (u p)) =
      fun s => probe b (orbit z.1 z.2 u s) := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (fun p => probe b (u p)) =
      fun s => probe b (diagonal z.1 z.2 i u s) := rfl
  have hs : orbit z.1 z.2 u 0 = u (point z) := by simp [orbit,point]
  have ht (i : ℝ) : diagonal z.1 z.2 i u 0 = u (point z) := by simp [diagonal,point]
  have hm := probe_path b (orbit_smooth hu z.1 z.2)
  have he (i : ℝ) := probe_path b (diagonal_smooth hu z.1 z.2 i)
  simp only [moving,generator,parallel,perpendicular,advection,dissipation,ho,hd,hm.1,hm.2,
    (he _).1,(he _).2,hs,ht]
  ring

end Island

end Fusion.Transport
