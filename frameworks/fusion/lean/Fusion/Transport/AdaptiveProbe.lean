module

public import Fusion.Transport.ProbeAccuracy

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

namespace Experiment

variable {T : Table S}

variable {A c : ℝ}

theorem update_error (hd : E.valid B) (hb : B.contains S k θ) (hf : feed S k E.t E.h)
    (hs : Calibrated B δ c A) (hD : 0 < D) (hh : 1+A ≤ c*D*δ) (ht : D*E.error ≤ 1/2)
    (hw : |ω| ≤ E.Ω) (hx : |ω-x| ≤ E.radius S.a D n)
    (hy : E.possible S k θ ω (-x) (E.frequency S.a δ D n) y) :
    |ω-E.update S k θ δ D n x y| ≤ E.radius S.a D (n+1) := by
  let p := E.frequency S.a δ D n
  let r := E.radius S.a D n
  have hp := frequency_bounds hd S.layer hs.range D n
  have hu : |ω+ -x| ≤ E.radius S.a D n := hx
  have he := hs.price E S k θ D n ω (-x) y hd hb hD hu hy
  have hl := charge hd hs.charge hs.gain hs.width hD hh hp.1 hp.2.1
  have h₀ := mul_le_mul_of_nonneg_left (converge hd S.layer hD ht n)
    (mul_pos hs.gain hp.1).le
  have hm := hs.monotone E S k θ D n hd hb hD hf
  have hi := inverse_error hd hD hs.gain hs.range hm hu (he.trans (hl.trans h₀))
  have hr := radius_bounds hd S.layer hD (n+1)
  unfold update
  split
  next h => rw [sub_zero,h]; exact hw
  next h =>
    have hg : E.radius S.a D (n+1) = E.full S.a D (n+1) := by
      exact min_eq_right (le_of_not_ge (fun h' => h (min_eq_left h')))
    refine trim_margin hd.2.1 (hw.trans (le_add_of_nonneg_right hr.1)) ?_
    rw [hg,← sub_sub]
    exact hi

theorem tracking (hd : E.valid B) (hb : B.contains S k θ) (hf : feed S k E.t E.h)
    (hs : Calibrated B δ c A) (hD : 0 < D) (hh : 1+A ≤ c*D*δ) (ht : D*E.error ≤ 1/2)
    (hw : |ω| ≤ E.Ω) (y : ℕ → ℝ) (n : ℕ)
    (hy : ∀ i < n, E.queried S k θ δ D ω y i) :
    |ω-E.center S k θ δ D y n| ≤ E.radius S.a D n := by
  induction n with
  | zero =>
    rw [center,sub_zero,radius,pow_zero,one_mul,min_eq_left]
    · exact hw
    · exact le_add_of_nonneg_right (by have := floor_pos hd S.layer hD; positivity)
  | succ n ih =>
    rw [center]
    exact update_error hd hb hf hs hD hh ht hw (ih (fun i hi => hy i (Nat.lt_succ_of_lt hi)))
      (hy n (Nat.lt_succ_self _))

end Experiment

end Probe

open Probe Probe.Experiment

theorem adaptive_probe : AdaptiveTarget := by
  intro B
  obtain ⟨δ,c,A,hs⟩ := calibration B
  let D := max 1 ((1+A)/(c*δ))
  have hD : 1 ≤ D := le_max_left _ _
  have hp := zero_lt_one.trans_le hD
  have hh : 1+A ≤ c*D*δ := by
    rw [mul_right_comm c,mul_comm (c*δ)]
    exact (div_le_iff₀ (mul_pos hs.gain hs.range)).mp (le_max_right _ _)
  refine ⟨δ,D,hs.range,hs.width,hD,?_⟩
  intro E S k θ ω hd hb ht hf hw
  obtain ⟨T,hT⟩ := nominal_table hd hb ω
  refine ⟨⟨E.readings k θ δ D T,realizable hd (exact_table hd hT) δ D⟩,?_⟩
  intro y n hy
  have hx := tracking hd hb hf hs hp hh ht hw y n hy
  refine ⟨center_range hd S k θ δ D y n,hx,(frequency_bounds hd S.layer hs.range D n).1,?_⟩
  intro I hi j
  have he := trim_range hi (E.center S k θ δ D y n)
  refine ⟨by unfold j; rw [abs_neg]; exact he,?_⟩
  exact trim_margin hi (by linarith only [hw,le_max_left (E.Ω-I) (E.radius S.a D n)])
    (hx.trans (le_max_right _ _))

end Fusion.Transport
