module

public import Fusion.Transport.HingeProfile
public import Fusion.Transport.FastRange
public import Fusion.Transport.TiltMass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry CellTest

variable {S : Cell} {F : Flux S} {k θ ζ t d c r : ℝ} {v : Flow S} {u : Test}

namespace Island

def exactHinge (t : ℝ) : Test := carried (fun x => max (x-t) 0)

def hingeRate (S : Cell) (k ζ : ℝ) : ℝ := ζ+4*k^2*S.a^2

theorem exact_continuous (t : ℝ) : Continuous (exactHinge t) :=
  ((continuous_fst.mul continuous_snd).sub continuous_const).max continuous_const

theorem paid_current (hv : Island.transverse v ζ) (k : ℝ) (z : Rect S)
    (hl : 0 ≤ c) (hu : c ≤ 1) :
    |current k v z*c| ≤ hingeRate S k ζ*(z.1.val^2+z.2.val^2) := by
  rw [abs_mul,abs_of_nonneg hl,hingeRate,mul_assoc 4]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (current_abs k hv z)

theorem hinge_run (ha : Island.admissible S k θ) (hv : Island.transverse v ζ)
    (hd : 0 < d) (t : ℝ) (z : Rect S) :
    -(hingeRate S k ζ)*(z.1.val^2+z.2.val^2) ≤ moving k θ v (carried (bentHinge t d)) z ∧
    moving k θ v (carried (bentHinge t d)) z ≤
      hingeRate S k ζ*(z.1.val^2+z.2.val^2) + (2*S.a^2/d)*density t d z := by
  rw [carried_run _ _ _ (hinge_smooth t d)]
  obtain ⟨hl,hu,hn,hh⟩ := hinge_rates hd t (z.1.val*z.2.val)
  obtain ⟨hl',hu'⟩ := abs_le.mp (paid_current hv k z hl hu)
  rw [← neg_mul] at hl'
  refine ⟨hl'.trans (le_add_of_nonneg_right (mul_nonneg (transfer_nonneg ha z) hn)),
    add_le_add hu' ?_⟩
  refine (mul_le_mul (transfer_range ha z).2 hh hn (by positivity)).trans_eq ?_
  unfold density
  ring

theorem hinge_input (S : Cell) (k t : ℝ) (hd : 0 < d) :
    bentInput S k (fun x y => max (x*y-t) 0) ≤ bentInput S k (fun x y => bentHinge t d (x*y)) ∧
    bentInput S k (fun x y => bentHinge t d (x*y)) ≤
      bentInput S k (fun x y => max (x*y-t) 0) + d*envelope S k t d := by
  have he := (exact_continuous t).comp (S.bent_continuous k)
  have hc := (hinge_smooth t d).continuous.comp (label_continuous S k)
  have hw := (kernel_smooth t d).continuous.comp (label_continuous S k)
  refine ⟨S.incident_compare he hc (fun x _ => (hinge_gap hd t _).1),?_⟩
  refine (S.incident_compare hc (he.add ((continuous_const (y := d)).mul hw))
    (fun x _ => (hinge_gap hd t _).2)).trans_eq ?_
  refine (S.incident_add he ((continuous_const (y := d)).mul hw)).trans ?_
  exact congrArg (fun y => bentInput S k (fun x y => max (x*y-t) 0)+y)
    (S.incident_scale d (fun x => kernel t d (sampleLabel S k x)))

end Island

theorem Flux.hinge_test (hs : F.movingSteady k θ v) (hu : ContDiff ℝ 2 u)
    (ho : F.output u ≤ F.output (exactHinge t)+d)
    (hi : bentInput S k (fun x y => max (x*y-t) 0) + r ≤ bentInput S k (fun x y => u (x,y)))
    (hg : ∀ z : Rect S, -(hingeRate S k ζ)*(z.1.val^2+z.2.val^2) ≤ moving k θ v u z) :
    r ≤ F.hingeShift k t+F.hingeCost k ζ+d := by
  obtain ⟨hm,he⟩ := hs u hu
  have hh := integral_mono (F.weighted_integrable.const_mul _) hm hg
  rw [integral_const_mul,neg_mul] at hh
  change -(F.hingeCost k ζ) ≤ _ at hh
  change r ≤ F.output (exactHinge t)-bentInput S k (fun x y => max (x*y-t) 0)+F.hingeCost k ζ+d
  linarith only [ho,hi,he,hh]

theorem hinge_floor : HingeFloorTarget := by
  intro S F k θ v ζ ha hs hv t
  apply le_of_forall_pos_le_add
  intro d hd
  have hc := carried_smooth (hinge_smooth t d)
  have he := exact_continuous t
  have ho := F.output_compare hc.continuous (he.add (continuous_const (y := d)))
    (fun x y _ _ => hinge_cap hd t (x*y))
  have hu : Continuous (fun _ : ℝ × ℝ => d) := continuous_const
  change _ ≤ F.output (exactHinge t+(fun _ => d)) at ho
  rw [F.output_add he hu,F.moving_const hs] at ho
  have hi := (hinge_input S k t hd).1
  have hh := Flux.hinge_test (r := 0) hs hc ho (by rw [add_zero]; exact hi)
    (fun z => (hinge_run ha hv hd t z).1)
  linarith only [hh]

end Fusion.Transport
