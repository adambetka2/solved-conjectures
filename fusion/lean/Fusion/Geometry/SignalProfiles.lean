module

public import Fusion.Geometry.FlightError

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test} {p : ℝ → ℝ}

def electricPart (p : ℝ → ℝ) : PathProfile := fun _ z =>
  (z.1^2+z.2^2)*deriv p (z.1*z.2)

def thermalPart (p : ℝ → ℝ) : PathProfile := fun w z =>
  smoothWeight w.1 w.2 z.1 z.2 *
    (Geometry.normSq w.1 z.1 z.2*deriv (deriv p) (z.1*z.2) -
      2*w.1^2*(z.1+z.2)^2*deriv p (z.1*z.2))

theorem electric_smooth (hp : ContDiff ℝ 4 p) :
    ContDiff ℝ 2 (Function.uncurry (electricPart p)) := by
  have hd : ContDiff ℝ 3 (deriv p) := hp.deriv'
  exact ((contDiff_snd.fst.pow 2).add (contDiff_snd.snd.pow 2)).mul
    ((hd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).comp (contDiff_snd.fst.mul contDiff_snd.snd))

theorem thermal_smooth (hp : ContDiff ℝ 4 p) :
    ContDiff ℝ 2 (Function.uncurry (thermalPart p)) := by
  have hd : ContDiff ℝ 3 (deriv p) := hp.deriv'
  have he : ContDiff ℝ 2 (deriv (deriv p)) := hd.deriv'
  have hh : ContDiff ℝ 2 (deriv p) := hd.of_le (by decide)
  have hw : ContDiff ℝ 2 (fun z : Parameters => smoothWeight z.1.1 z.1.2 z.2.1 z.2.2) :=
    weight_smooth contDiff_fst.fst contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd
  have hn : ContDiff ℝ 2 (fun z : Parameters => Geometry.normSq z.1.1 z.2.1 z.2.2) := by
    unfold Geometry.normSq
    fun_prop
  have hxy : ContDiff ℝ 2 (fun z : Parameters => z.2.1*z.2.2) := contDiff_snd.fst.mul contDiff_snd.snd
  exact hw.mul ((hn.mul (he.comp hxy)).sub (((contDiff_const.mul (contDiff_fst.fst.pow 2)).mul
    ((contDiff_snd.fst.add contDiff_snd.snd).pow 2)).mul (hh.comp hxy)))

theorem profile_limits (B : FlightBox) (hp : ContDiff ℝ 4 p) :
    ∃ L : ℝ, B.bounded (electricPart p) L ∧ B.bounded (thermalPart p) L := by
  let d (z : Parameters) := |deriv p (z.2.1*z.2.2)|
  let e (z : Parameters) := |deriv (deriv p) (z.2.1*z.2.2)|
  let g (z : Parameters) := |smoothWeight z.1.1 z.1.2 z.2.1 z.2.2|
  let H (z : Parameters) := d z + g z*(e z + 4*z.1.1^2*d z)
  have hd : ContDiff ℝ 3 (deriv p) := hp.deriv'
  have he : ContDiff ℝ 2 (deriv (deriv p)) := hd.deriv'
  have hw : Continuous g := (weight_smooth (K := fun z : Parameters => z.1.1)
    contDiff_fst.fst contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd).continuous.abs
  have hu : Continuous H := by
    have := hd.continuous
    have := he.continuous
    unfold H d e
    fun_prop
  have hc : IsCompact (domain B.R B.Q B.Θ) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨A,hA⟩ := hc.bddAbove_image hu.continuousOn
  have bound (k θ x y : ℝ) (hk : 0 ≤ k) (hm : k*(B.R+B.Q) ≤ 1/2) (ht : 0 ≤ θ)
      (hu' : θ ≤ B.Θ) (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q) :
      H ((k,θ),(x,y)) ≤ max 0 A :=
    (hA (mem_image_of_mem _ (show ((k,θ),(x,y)) ∈ domain B.R B.Q B.Θ from
      ⟨⟨⟨hk,(le_div_iff₀ (add_pos B.span B.depth)).mpr hm⟩,ht,hu'⟩,abs_le.mp hx,abs_le.mp hy⟩))).trans
      (le_max_right _ _)
  refine ⟨max 0 A,⟨electric_smooth hp,le_max_left _ _,?_⟩,thermal_smooth hp,le_max_left _ _,?_⟩
  · intro k θ x y hk hm ht hu' hx hy
    rw [electricPart,abs_mul,abs_of_nonneg (by positivity : 0 ≤ x^2+y^2),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine le_trans ?_ (bound k θ x y hk hm ht hu' hx hy)
    exact le_add_of_nonneg_right (by unfold g d e; positivity)
  intro k θ x y hk hm ht hu' hx hy
  have hn := norm_nonnegative (metric_range hk hm ht hx hy).1
  have h₁ := (norm_range k x y).2
  have h₂ : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have hs : 0 ≤ x^2+y^2 := by positivity
  have h₃ : g ((k,θ),(x,y))*(e ((k,θ),(x,y))+4*k^2*d ((k,θ),(x,y))) ≤ max 0 A :=
    le_trans (le_add_of_nonneg_left (abs_nonneg _)) (bound k θ x y hk hm ht hu' hx hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ hs)
  rw [thermalPart,abs_mul,mul_assoc (g _)]
  dsimp only [g]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg (by positivity : 0 ≤ 2*k^2*(x+y)^2)]
  dsimp only [d,e]
  linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg (deriv (deriv p) (x*y))),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 2*k^2* |deriv p (x*y)|)]

end Fusion.Geometry.Flight
