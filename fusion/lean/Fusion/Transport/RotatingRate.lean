module

public import Fusion.Transport.DispersionTime

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

def coupling (w : Mode) (z : ℝ × ℝ) := smoothH w z*smoothR w z

def speed (w : Mode) (z : ℝ × ℝ) := √(smoothH w z)*smoothR w z

def slow (w : Mode) (a u : ℝ) (f : Test) (z : ℝ × ℝ) :=
  coupling w z*acceleration f z + smoothChange w z*Wave.run f z +
    a^2*perpendicular w.1.1 f z.1 z.2 + speed w z*u*Wave.channel f z

def rate (w : Mode) (a β u : ℝ) (f : Test) (z : ℝ × ℝ) :=
  slow w a u f z + speed w z*β*Wave.run f z

def slope (f : Test) (z : ℝ × ℝ) (i : ℝ) := deriv (diagonal z.1 z.2 i f) 0

def bend (f : Test) (z : ℝ × ℝ) (i : ℝ) := deriv (deriv (diagonal z.1 z.2 i f)) 0

def cross (w : Mode) (f h : Test) (z : ℝ × ℝ) :=
  (slope f z (-1)*slope h z (-1)+smoothH w z*slope f z 1*slope h z 1)/2

def joint (w : Mode) (a : ℝ) (f h : Test) (z : ℝ × ℝ) :=
  coupling w z*Wave.run f z*Wave.run h z + a^2*cross w f h z

def turn (f h : Test) : Test := fun z => exp (-f z)*sin (h z)

def first (A φ x y : ℝ) := exp (-A)*(cos φ*y-sin φ*x)

def second (A φ x y i j : ℝ) :=
  exp (-A)*(sin φ*(x^2-i-y^2)+cos φ*(j-2*x*y))

theorem oscillation {f h : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) :
    deriv (fun s => exp (-f s)*sin (h s)) 0 = first (f 0) (h 0) (deriv f 0) (deriv h 0) ∧
    deriv (deriv (fun s => exp (-f s)*sin (h s))) 0 =
      second (f 0) (h 0) (deriv f 0) (deriv h 0) (deriv (deriv f) 0) (deriv (deriv h) 0) := by
  have he := product_rates hf.neg.exp hh.sin 0
  have hx := composition_rates (f := Real.exp) contDiff_exp
    (fun s => (hf.neg.differentiable (by decide) s).hasDerivAt)
    (((deriv_smooth hf.neg).differentiable one_ne_zero 0).hasDerivAt)
  have hy := composition_rates (f := Real.sin) contDiff_sin
    (fun s => (hh.differentiable (by decide) s).hasDerivAt)
    (((deriv_smooth hh).differentiable one_ne_zero 0).hasDerivAt)
  have hn : deriv (fun s => -f s) = -deriv f := funext fun s =>
    (hf.differentiable (by decide) s).hasDerivAt.neg.deriv
  have hm := ((deriv_smooth hf).differentiable one_ne_zero 0).hasDerivAt.neg.deriv
  simp only [Real.deriv_exp,hn,hm,Pi.neg_apply] at hx
  simp only [Real.deriv_sin,Real.deriv_cos] at hy
  simp only [hx.1,hx.2,hy.1,hy.2] at he
  refine ⟨he.1.trans ?_,he.2.trans ?_⟩ <;> simp only [first,second] <;> ring

variable {f h : Test}

theorem turn_smooth (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) : ContDiff ℝ 2 (turn f h) :=
  hf.neg.exp.mul hh.sin

theorem turn_diagonal (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (z : ℝ × ℝ) (i : ℝ) :
    slope (turn f h) z i = first (f z) (h z) (slope f z i) (slope h z i) ∧
    bend (turn f h) z i =
      second (f z) (h z) (slope f z i) (slope h z i) (bend f z i) (bend h z i) := by
  have he := oscillation (diagonal_smooth hf z.1 z.2 i) (diagonal_smooth hh z.1 z.2 i)
  simpa only [slope,bend,Island.diagonal,turn,add_zero,mul_zero] using! he

theorem turn_orbit (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (x y : ℝ) :
    Wave.run (turn f h) (x,y) = first (f (x,y)) (h (x,y)) (Wave.run f (x,y)) (Wave.run h (x,y)) ∧
    acceleration (turn f h) (x,y) = second (f (x,y)) (h (x,y)) (Wave.run f (x,y)) (Wave.run h (x,y))
      (acceleration f (x,y)) (acceleration h (x,y)) := by
  simp only [Wave.run,Flight.orbit_slope hf,Flight.orbit_slope hh,Flight.orbit_slope (turn_smooth hf hh)]
  simpa only [acceleration,orbit,turn,neg_zero,exp_zero,mul_one] using!
    oscillation (orbit_smooth hf x y) (orbit_smooth hh x y)

def acrossPath (f : Test) (z : ℝ × ℝ) (t : ℝ) := f (z.1+z.2*t,z.2+z.1*t)

theorem across_smooth (hf : ContDiff ℝ 2 f) (z : ℝ × ℝ) :
    ContDiff ℝ 2 (acrossPath f z) :=
  hf.comp ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_id)))

theorem across_rate (hf : ContDiff ℝ 2 f) (z : ℝ × ℝ) :
    Wave.channel f z = deriv (acrossPath f z) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul z.2).const_add z.1).prodMk
    (((hasDerivAt_id' (0:ℝ)).const_mul z.1).const_add z.2)
  simp only [mul_one] at hd
  exact ((hf.differentiable (by decide) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by simp)).deriv.symm

theorem turn_across (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (z : ℝ × ℝ) :
    Wave.channel (turn f h) z = first (f z) (h z) (Wave.channel f z) (Wave.channel h z) := by
  rw [across_rate (turn_smooth hf hh),across_rate hf,across_rate hh]
  simpa only [acrossPath,turn,add_zero,mul_zero] using!
    (oscillation (across_smooth hf z) (across_smooth hh z)).1

theorem shape_perp (k : ℝ) (f : Test) (z : ℝ × ℝ) :
    perpendicular k f z.1 z.2 =
      (bend f z (-1)+heightSq k z.1 z.2*bend f z 1)/2-k^2*(z.1+z.2)*slope f z 1 := rfl

set_option maxHeartbeats 800000 in
theorem turn_rate (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (w : Mode) (a β u : ℝ) (z : ℝ × ℝ) :
    rate w a β u (turn f h) z = exp (-f z) *
      (sin (h z)*(-rate w a β u f z+joint w a f f z-joint w a h h z)+
        cos (h z)*(rate w a β u h z-2*joint w a f h z)) := by
  obtain ⟨x,y⟩ := z
  have ho := turn_orbit hf hh x y
  have hp := turn_diagonal hf hh (x,y) 1
  have hm := turn_diagonal hf hh (x,y) (-1)
  simp only [rate,slow,shape_perp _ _ (x,y),joint,cross,ho.1,ho.2,hp.1,hp.2,hm.2,turn_across hf hh,
    first,second,smoothH]
  ring

end Dispersion

end Fusion.Transport
