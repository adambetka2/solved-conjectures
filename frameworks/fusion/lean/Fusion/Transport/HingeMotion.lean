module

public import Fusion.Transport.HingeBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u w : Test} {g f : ℝ → ℝ} {k θ x y t : ℝ}

def bendRatio (t : ℝ) (w : Test) : Test := fun z => (z.1*z.2-t)/w z

def expandHinge (t : ℝ) (w : Test) : Test := fun z => bentHinge t (w z) (z.1*z.2)

theorem ratio_smooth (t : ℝ) (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z) :
    ContDiff ℝ 2 (bendRatio t w) :=
  ((contDiff_fst.mul contDiff_snd).sub contDiff_const).div hw (fun z => (hp z).ne')

theorem expand_smooth (t : ℝ) (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z) :
    ContDiff ℝ 2 (expandHinge t w) :=
  hw.mul (round_smooth.comp (ratio_smooth t hw hp))

theorem hinge_path (hw : ContDiff ℝ 2 g) (hf : ContDiff ℝ 2 f) :
    deriv (fun s => g s*roundUp (f s)) 0 =
      deriv roundUp (f 0)*deriv (fun s => g s*f s) 0 + rounding (f 0)*deriv g 0 ∧
    deriv (deriv (fun s => g s*roundUp (f s))) 0 =
      deriv roundUp (f 0)*deriv (deriv (fun s => g s*f s)) 0 +
      rounding (f 0)*deriv (deriv g) 0 + g 0*deriv (deriv roundUp) (f 0)*(deriv f 0)^2 := by
  have he := composition_rates round_smooth
    (fun s => (hf.differentiable (by decide) s).hasDerivAt)
    (((deriv_smooth hf).differentiable one_ne_zero 0).hasDerivAt)
  have hc : ContDiff ℝ 2 (fun s => roundUp (f s)) := round_smooth.comp hf
  obtain ⟨hl,hu⟩ := product_rates hw hc 0
  obtain ⟨hl',hu'⟩ := product_rates hw hf 0
  rw [hl,hu,hl',hu',he.1,he.2,rounding]
  constructor <;> ring

theorem hinged_product (k θ : ℝ) (v : Flow S) (hw : ContDiff ℝ 2 w)
    (hu : ContDiff ℝ 2 u) (z : Rect S) :
    moving k θ v (fun p => w p*roundUp (u p)) z =
      deriv roundUp (u (point z))*moving k θ v (fun p => w p*u p) z +
      rounding (u (point z))*moving k θ v w z +
      w (point z)*deriv (deriv roundUp) (u (point z))*dissipation k θ u z := by
  have ho : orbit z.1 z.2 (fun p => w p*roundUp (u p)) =
      fun s => orbit z.1 z.2 w s*roundUp (orbit z.1 z.2 u s) := rfl
  have hd (i : ℝ) : diagonal z.1 z.2 i (fun p => w p*roundUp (u p)) =
      fun s => diagonal z.1 z.2 i w s*roundUp (diagonal z.1 z.2 i u s) := rfl
  have ho' : orbit z.1 z.2 (fun p => w p*u p) =
      fun s => orbit z.1 z.2 w s*orbit z.1 z.2 u s := rfl
  have hd' (i : ℝ) : diagonal z.1 z.2 i (fun p => w p*u p) =
      fun s => diagonal z.1 z.2 i w s*diagonal z.1 z.2 i u s := rfl
  have hs (f : Test) : orbit z.1 z.2 f 0 = f (point z) := by simp [orbit,point]
  have ht (f : Test) (i : ℝ) : diagonal z.1 z.2 i f 0 = f (point z) := by simp [diagonal,point]
  have hm := hinge_path (orbit_smooth hw z.1 z.2) (orbit_smooth hu z.1 z.2)
  have he (i : ℝ) := hinge_path (diagonal_smooth hw z.1 z.2 i) (diagonal_smooth hu z.1 z.2 i)
  simp only [moving,generator,parallel,perpendicular,advection,dissipation,ho,hd,ho',hd',
    hm.1,hm.2,(he _).1,(he _).2,hs,ht]
  ring

theorem ratio_product (t : ℝ) (hp : ∀ z, 0 < w z) :
    (fun z => w z*bendRatio t w z) = (fun z : ℝ × ℝ => z.1*z.2)+(fun _ => -t) := by
  funext z
  simp only [bendRatio,mul_div_cancel₀ _ (hp z).ne',Pi.add_apply,sub_eq_add_neg]

theorem expanded_rate (k θ t : ℝ) (v : Flow S) (hw : ContDiff ℝ 2 w)
    (hp : ∀ z, 0 < w z) (z : Rect S) :
    let a := bendRatio t w (point z)
    moving k θ v (expandHinge t w) z =
      deriv roundUp a*current k v z + rounding a*moving k θ v w z +
      w (point z)*deriv (deriv roundUp) a*dissipation k θ (bendRatio t w) z := by
  have he := hinged_product k θ v hw (ratio_smooth t hw hp) z
  have hl : ContDiff ℝ 2 (fun z : ℝ × ℝ => z.1*z.2) := contDiff_fst.mul contDiff_snd
  rw [ratio_product t hp,moving_add _ _ _ hl contDiff_const,moving_const,add_zero,moving_label] at he
  exact he

theorem ratio_deriv (t x y i : ℝ) (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z) :
    deriv (diagonal x y i w) 0*bendRatio t w (x,y) +
      w (x,y)*deriv (diagonal x y i (bendRatio t w)) 0 = y+i*x := by
  have hh := (product_rates (diagonal_smooth hw x y i)
    (diagonal_smooth (ratio_smooth t hw hp) x y i) 0).1
  have he : (fun s => diagonal x y i w s*diagonal x y i (bendRatio t w) s) =
      fun s => (x+s)*(y+i*s)-t := by
    funext s
    exact mul_div_cancel₀ _ (hp _).ne'
  rw [he] at hh
  have hd := (((hasDerivAt_id' 0).const_add x).fun_mul
    (((hasDerivAt_id' 0).const_mul i).const_add y)).sub_const t
  rw [hd.deriv] at hh
  simpa [diagonal,mul_comm,add_comm] using hh.symm

end Island

end Fusion.Transport
