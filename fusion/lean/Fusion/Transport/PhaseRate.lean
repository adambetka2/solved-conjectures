module

public import Fusion.Transport.RotatingRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

theorem mixture {f g h : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) (p t r b : ℝ) :
    let l := fun s => p*(f s-t)+r*g s+b*h s
    deriv l 0 = p*deriv f 0+r*deriv g 0+b*deriv h 0 ∧
    deriv (deriv l) 0 = p*deriv (deriv f) 0+r*deriv (deriv g) 0+b*deriv (deriv h) 0 := by
  intro l
  have he : deriv l = fun s => p*deriv f s+r*deriv g s+b*deriv h s :=
    funext fun s =>
    (((((hf.differentiable (by decide) s).hasDerivAt.sub_const t).const_mul p).add
      ((hg.differentiable (by decide) s).hasDerivAt.const_mul r)).add
        ((hh.differentiable (by decide) s).hasDerivAt.const_mul b)).deriv
  rw [he]
  refine ⟨rfl,?_⟩
  exact (((((deriv_smooth hf).differentiable one_ne_zero 0).hasDerivAt.const_mul p).add
    (((deriv_smooth hg).differentiable one_ne_zero 0).hasDerivAt.const_mul r)).add
      (((deriv_smooth hh).differentiable one_ne_zero 0).hasDerivAt.const_mul b)).deriv

theorem phase_diagonal (B : FlightBox) (w : Mode) (r b p t : ℝ) (z : ℝ × ℝ) (i : ℝ) :
    slope (phase B w r b p t) z i =
      p*(z.2+i*z.1)+r*slope (duration B) z i+b*slope (delay B w) z i ∧
    bend (phase B w r b p t) z i =
      p*(2*i)+r*bend (duration B) z i+b*bend (delay B w) z i := by
  have hl : ContDiff ℝ 2 (fun s : ℝ => (z.1+s)*(z.2+i*s)) := by fun_prop
  have he := mixture hl (diagonal_smooth (duration_smooth B) z.1 z.2 i)
    (diagonal_smooth ((delay_smooth B).slice w) z.1 z.2 i) p t r b
  have hr := diagonal_rates (f := id) contDiff_id z.1 z.2 i
  simp only [id_eq,deriv_id',deriv_const,one_mul,zero_mul,zero_add] at hr
  simp only [hr.1,hr.2] at he
  exact he

theorem phase_orbit (B : FlightBox) (w : Mode) (r b p t : ℝ) (x y : ℝ) :
    Wave.run (phase B w r b p t) (x,y) =
      r*Wave.run (duration B) (x,y)+b*Wave.run (delay B w) (x,y) ∧
    acceleration (phase B w r b p t) (x,y) =
      r*acceleration (duration B) (x,y)+b*acceleration (delay B w) (x,y) := by
  have hl : ContDiff ℝ 2 (fun s : ℝ => x*exp s*(y*exp (-s))) := by fun_prop
  have he := mixture hl (orbit_smooth (duration_smooth B) x y)
    (orbit_smooth ((delay_smooth B).slice w) x y) p t r b
  have h₀ : (fun s : ℝ => x*exp s*(y*exp (-s))) = fun _ => x*y := funext (flow_label x y)
  have he' : deriv (fun s : ℝ => x*exp s*(y*exp (-s))) = fun _ => 0 := by
    rw [h₀]; exact funext fun _ => deriv_const _ _
  simp only [he',deriv_const,mul_zero,zero_add] at he
  simp only [Wave.run,Flight.orbit_slope (phase_smooth B w r b p t),Flight.orbit_slope (duration_smooth B),
    Flight.orbit_slope ((delay_smooth B).slice w)]
  exact he

theorem phase_channel (B : FlightBox) (w : Mode) (r b p t : ℝ) (z : ℝ × ℝ) :
    Wave.channel (phase B w r b p t) z =
      p*(z.1^2+z.2^2)+r*Wave.channel (duration B) z+b*Wave.channel (delay B w) z := by
  have hl : ContDiff ℝ 2 (fun s : ℝ => (z.1+z.2*s)*(z.2+z.1*s)) := by fun_prop
  have he := (mixture hl (across_smooth (duration_smooth B) z)
    (across_smooth ((delay_smooth B).slice w) z) p t r b).1
  have h₀ : deriv (fun s => (z.1+z.2*s)*(z.2+z.1*s)) 0 = z.1^2+z.2^2 := by
    refine ((((hasDerivAt_id' (0:ℝ)).const_mul z.2).const_add z.1).mul
      (((hasDerivAt_id' (0:ℝ)).const_mul z.1).const_add z.2)).deriv.trans ?_
    ring
  rw [h₀] at he
  rw [across_rate (phase_smooth B w r b p t),across_rate (duration_smooth B),
    across_rate ((delay_smooth B).slice w)]
  exact he

theorem phase_perp (B : FlightBox) (w : Mode) (r b p t : ℝ) (z : ℝ × ℝ) :
    perpendicular w.1.1 (phase B w r b p t) z.1 z.2 =
      p*(-2*w.1.1^2*(z.1+z.2)^2) + r*perpendicular w.1.1 (duration B) z.1 z.2 +
        b*perpendicular w.1.1 (delay B w) z.1 z.2 := by
  have hd := phase_diagonal B w r b p t z
  rw [shape_perp _ _ z,shape_perp _ (duration B) z,shape_perp _ (delay B w) z,
    (hd 1).2,(hd (-1)).2,(hd 1).1,heightSq]
  ring

theorem phase_cross (B : FlightBox) (w : Mode) (r b p t : ℝ) (f : Test) (z : ℝ × ℝ) :
    cross w f (phase B w r b p t) z = p*Wave.gradient w.1.1 f z/2 +
      r*cross w f (duration B) z+b*cross w f (delay B w) z := by
  have hd := phase_diagonal B w r b p t z
  unfold cross
  rw [(hd 1).1,(hd (-1)).1]
  unfold Wave.gradient slope smoothH
  ring

theorem phase_square (B : FlightBox) (w : Mode) (r b p t : ℝ) (z : ℝ × ℝ) :
    cross w (phase B w r b p t) (phase B w r b p t) z =
      p^2*Geometry.normSq w.1.1 z.1 z.2+p*r*Wave.gradient w.1.1 (duration B) z+
      p*b*Wave.gradient w.1.1 (delay B w) z+r^2*cross w (duration B) (duration B) z+
      2*r*b*cross w (duration B) (delay B w) z+b^2*cross w (delay B w) (delay B w) z := by
  have hd := phase_diagonal B w r b p t z
  unfold cross
  rw [(hd 1).1,(hd (-1)).1]
  unfold Wave.gradient slope smoothH Geometry.normSq heightSq
  ring

end Dispersion

end Fusion.Transport
