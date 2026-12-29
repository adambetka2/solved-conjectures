module

public import Fusion.Transport.Angular
public import Fusion.Transport.ReflectedField
public import Fusion.Transport.SourceCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

open Dispersion

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

abbrev Pose := (ℝ × ℝ) × ℝ × ℝ

def pose (S : Cell) (k : ℝ) : Pose := ((k,S.m),S.c,S.d)

def ray (o : Pose) (x : ℝ) : ℝ := o.2.1-o.1.2*(x-o.2.2)

def span (k t : ℝ) := ∫ v in (0:ℝ)..1, t*cos (k*t*v)

def location (o : Pose) (x : ℝ) : ℝ × ℝ :=
  let y := ray o x
  let d := (span o.1.1 (x+y)-(x+y))/2
  (x+d,y+d)

def pivot (e : ℝ) (o : Pose) (x : ℝ) := Flight.axes e (location o x)

def extent (B : FlightBox) (e : ℝ) (o : Pose) (x : ℝ) :=
  Flight.potential (axesBox B e).R (pivot e o x)

def track (B : FlightBox) (S : Cell) (k e r : ℝ) (x : ℝ) :=
  sampleLabel S k x+r*extent B e (pose S k) x

theorem span_eq (hk : 0 < k) (t : ℝ) : span k t = sin (k*t)/k := by
  let f (z : ℝ) := sin (k*t*z)/k
  have hd (z : ℝ) : HasDerivAt f (t*cos (k*t*z)) z := by
    have hu := (((hasDerivAt_id' z).const_mul (k*t)).sin.div_const k)
    convert hu using 1
    field_simp
  have hc : Continuous (fun z => t*cos (k*t*z)) := by fun_prop
  rw [span,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (hc.intervalIntegrable _ _)]
  simp [f]

theorem location_eq (S : Cell) (hk : 0 < k) (x : ℝ) :
    location (pose S k) x = (bentX k x (S.sourceY x),bentY k x (S.sourceY x)) := by
  simp only [location,pose,span_eq hk]
  rfl

theorem span_smooth : ContDiff ℝ 2 (Function.uncurry span) := by
  have hh : ContDiff ℝ 2 (fun z : (ℝ × ℝ) × ℝ => z.1.2*cos (z.1.1*z.1.2*z.2)) := by fun_prop
  exact hh.parametric_intervalIntegral (n := 2)

theorem location_smooth : ContDiff ℝ 2 (Function.uncurry location) := by
  have hc : ContDiff ℝ 2 (fun z : Pose × ℝ => ray z.1 z.2) := by unfold ray; fun_prop
  have hd : ContDiff ℝ 2 (fun z : Pose × ℝ =>
      (span z.1.1.1 (z.2+ray z.1 z.2)-(z.2+ray z.1 z.2))/2) :=
    ((span_smooth.comp (contDiff_fst.fst.fst.prodMk (contDiff_snd.add hc))).sub
      (contDiff_snd.add hc)).div_const _
  exact (contDiff_snd.add hd).prodMk (hc.add hd)

theorem pivot_smooth (e : ℝ) : ContDiff ℝ 2 (Function.uncurry (pivot e)) :=
  (axes_smooth e).comp location_smooth

theorem extent_smooth (B : FlightBox) (e : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (extent B e)) :=
  (show ContDiff ℝ 2 (Flight.potential (axesBox B e).R) by
    unfold Flight.potential; fun_prop).comp (pivot_smooth e)

theorem label_smooth (S : Cell) (k : ℝ) : ContDiff ℝ 2 (sampleLabel S k) := by
  unfold sampleLabel bentX bentY Geometry.bend Cell.sourceY
  fun_prop

theorem fiber {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {f : E → ℝ → ℝ} (hf : ContDiff ℝ n (Function.uncurry f)) (o : E) :
    ContDiff ℝ n (f o) := by
  have hc := hf.comp (show ContDiff ℝ n (fun x : ℝ => (o,x))
    from contDiff_const.prodMk contDiff_id)
  exact hc

theorem extent_reg (B : FlightBox) (e : ℝ) (o : Pose) : ContDiff ℝ 2 (extent B e o) :=
  fiber (n := 2) (extent_smooth B e) o

theorem track_smooth (B : FlightBox) (S : Cell) (k e r : ℝ) :
    ContDiff ℝ 2 (track B S k e r) :=
  (label_smooth S k).add (contDiff_const.mul (extent_reg B e (pose S k)))

end Angular

end Fusion.Transport
