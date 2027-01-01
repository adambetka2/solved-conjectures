module

public import Fusion.Transport.PhaseEstimate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

theorem reverse_rates {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    deriv (fun s => f (-s)) 0 = -deriv f 0 ∧
    deriv (deriv (fun s => f (-s))) 0 = deriv (deriv f) 0 := by
  simpa using composition_rates hf (fun t => hasDerivAt_neg' t)
    (hasDerivAt_const (0:ℝ) (-1:ℝ))

theorem reverse_parallel (hu : ContDiff ℝ 2 u) (k θ x y : ℝ) :
    parallel k θ (u ∘ Prod.swap) x y = parallel k θ u y x := by
  have he : orbit x y (u ∘ Prod.swap) = fun t => orbit y x u (-t) := by
    funext t
    simp [orbit]
  have hr := reverse_rates (orbit_smooth hu y x)
  have hc : change k θ x y = -change k θ y x := by
    have hs : strength k θ x y = strength k θ y x := by
      unfold strength Geometry.normSq
      rw [add_comm x y,add_comm (x^2) (y^2)]
    unfold change
    rw [hs]
    unfold heightSq
    rw [add_comm x y]
    ring
  rw [parallel,parallel,he,hr.1,hr.2,hc]
  unfold strength Geometry.normSq heightSq
  rw [add_comm x y,add_comm (x^2) (y^2),neg_mul_neg]

theorem reverse_perp (hu : ContDiff ℝ 2 u) (k x y : ℝ) :
    perpendicular k (u ∘ Prod.swap) x y = perpendicular k u y x := by
  have he : Island.diagonal x y (-1) (u ∘ Prod.swap) = fun t => Island.diagonal y x (-1) u (-t) := by
    funext t
    simp [Island.diagonal]
  have hp : Island.diagonal x y 1 (u ∘ Prod.swap) = Island.diagonal y x 1 u := by
    funext t
    simp [Island.diagonal]
  have hr := reverse_rates (diagonal_smooth hu y x (-1))
  rw [perpendicular,perpendicular,he,hp,hr.2,heightSq,heightSq,add_comm x y]

theorem axes_smooth (e : ℝ) : ContDiff ℝ 2 (Flight.axes e) := by
  unfold Flight.axes
  by_cases he : e = 1
  · simp only [he,ite_true]
    exact contDiff_id
  · simp only [he,ite_false]
    exact contDiff_snd.prodMk contDiff_fst

theorem axes_rate (hu : ContDiff ℝ 2 u) (e : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (u ∘ Flight.axes e) z v = fderiv ℝ u (Flight.axes e z) (Flight.axes e v) := by
  have hd := (hu.differentiable (by decide) (Flight.axes e z)).hasFDerivAt
  by_cases he : e = 1
  · have hi : Flight.axes e = id := by ext <;> simp [Flight.axes,he]
    rw [hi,Function.comp_id]
    rfl
  · have hi : Flight.axes e = Prod.swap := by ext <;> simp [Flight.axes,he]
    rw [hi] at hd ⊢
    have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk hasFDerivAt_fst
    exact congrArg (fun d : (ℝ × ℝ) →L[ℝ] ℝ => d v) (hd.comp z hh).fderiv

theorem generator_axes (hu : ContDiff ℝ 2 u) (k θ e : ℝ) (z : Rect S) :
    let a := Flight.axes e (point z)
    generator k θ (u ∘ Flight.axes e) z = parallel k θ u a.1 a.2 + S.a^2*perpendicular k u a.1 a.2 := by
  by_cases he : e = 1
  · have hi : Flight.axes e = id := by ext <;> simp [Flight.axes,he]
    rw [hi]
    rfl
  · have hi : Flight.axes e = Prod.swap := by ext <;> simp [Flight.axes,he]
    rw [hi]
    exact congrArg₂ (· + ·) (reverse_parallel hu _ _ _ _)
      (congrArg (S.a^2 * ·) (reverse_perp hu _ _ _))

theorem axes_swirl (he : |e| = 1) (k θ β ω : ℝ) (z : Rect S) :
    let a := Flight.axes e (point z)
    Flight.axes e (swirl S k θ e β ω z) =
      Island.gain k θ a.1 a.2 • (β • (a.1,-a.2)+(e*ω) • (a.2,a.1)) := by
  have hg : Island.gain k θ z.2 z.1 = Island.gain k θ z.1 z.2 := by
    unfold Island.gain strength Geometry.normSq heightSq
    rw [add_comm z.2.val z.1.val,add_comm (z.2.val^2) (z.1.val^2)]
  have hn : (-1:ℝ) ≠ 1 := by norm_num
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;>
    ext <;> simp only [swirl_form,Flight.axes,point,hn,ite_true,ite_false,
      Prod.fst_swap,Prod.snd_swap,Prod.smul_mk,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,hg] <;> ring

theorem moving_rate (hu : ContDiff ℝ 2 u) (he : |e| = 1) (z : Rect S)
    (ha : Admitted B w (Flight.axes e (point z))) (β ω : ℝ) :
    moving w.1.1 w.1.2 (swirl S w.1.1 w.1.2 e β ω) (u ∘ Flight.axes e) z =
      rate w S.a β (e*ω) u (Flight.axes e (point z)) := by
  have hd := hu.comp (axes_smooth e)
  rw [moving,generator_axes hu,Drive.drift_operator _ (hd.differentiable (by decide))]
  change _ + fderiv ℝ (u ∘ Flight.axes e) (point z) _ = _
  rw [axes_rate hu,axes_swirl he]
  generalize hs : Flight.axes e (point z) = s at ha ⊢
  obtain ⟨x,y⟩ := s
  rw [rate,slow,Wave.run,Flight.orbit_slope hu,coupling,speed,smoothH,
    strength_eq ha.metal ha.height,ha.change,Island.gain,parallel,acceleration]
  simp only [map_add,map_smul,smul_eq_mul,Wave.channel]
  rw [← Flight.orbit_slope hu]
  ring

def flipBox (B : FlightBox) : FlightBox :=
  ⟨B.Q,B.R,B.Θ,B.Ω,B.K,B.l,B.depth,B.span,B.guide,B.drive,B.layer,B.pad⟩

def axesBox (B : FlightBox) (e : ℝ) := if e = 1 then B else flipBox B

theorem axes_box (hb : B.contains S k θ) (e : ℝ) :
    Flight.reach S e = (axesBox B e).R := by
  by_cases he : e = 1 <;> simp [Flight.reach,axesBox,he,hb.1,hb.2.1,flipBox]

theorem axes_label (e : ℝ) (z : ℝ × ℝ) :
    (Flight.axes e z).1*(Flight.axes e z).2 = z.1*z.2 := by
  by_cases he : e = 1 <;> simp [Flight.axes,he,mul_comm]

theorem axes_inside (B : FlightBox) (e : ℝ) (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q) :
    |(Flight.axes e (x,y)).1| ≤ (axesBox B e).R ∧
    |(Flight.axes e (x,y)).2| ≤ (axesBox B e).Q := by
  by_cases he : e = 1 <;> simp [Flight.axes,axesBox,he,flipBox,hx,hy]

theorem axes_pad (B : FlightBox) (e : ℝ) : (axesBox B e).l = B.l := by
  by_cases he : e = 1 <;> simp [axesBox,he,flipBox]

theorem axes_band {M : ℝ} (hb : B.contains S k θ) (hf : F.turns k θ e β ω B.Ω)
    (hM : 0 ≤ M) (hβ : 1 ≤ β) (hw : S.a^2*p^2 ≤ M*β) (hp : (p*ω)^2 ≤ M*β^3) :
    BandLimit (axesBox B e) M k θ S.a β (e*ω) p := by
  have ha := hb.2.2.2.1
  have hs := ha.2.1
  rw [hb.1,hb.2.1] at hs
  have he : |e*ω| ≤ B.Ω := by rw [abs_mul,hf.1,one_mul]; exact hf.2.2.1
  have hu : (p*(e*ω))^2 ≤ M*β^3 := by
    rw [mul_left_comm,mul_pow,← sq_abs e,hf.1,one_pow,one_mul]
    exact hp
  have hv : S.a ≤ B.K := hb.2.2.1
  have hg : θ ≤ B.Θ := hb.2.2.2.2.1
  unfold axesBox
  split
  · exact ⟨hM,ha.1.le,hs,ha.2.2.1,hg,S.layer,hv,hβ,he,hw,hu⟩
  · rw [add_comm B.R B.Q] at hs
    exact ⟨hM,ha.1.le,hs,ha.2.2.1,hg,S.layer,hv,hβ,he,hw,hu⟩

end Dispersion

end Fusion.Transport
