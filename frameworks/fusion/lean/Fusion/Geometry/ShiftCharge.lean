module

public import Fusion.Geometry.ExitStability
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def transform {c : Cell} (f : Marks c) (u : ℝ → ℝ) (hu : Continuous u) : Marks c :=
  ((⟨fun y => u (f.1.1 y),hu.comp f.1.1.continuous⟩,
    ⟨fun y => u (f.1.2 y),hu.comp f.1.2.continuous⟩),
   (⟨fun x => u (f.2.1 x),hu.comp f.2.1.continuous⟩,
    ⟨fun x => u (f.2.2 x),hu.comp f.2.2.continuous⟩))

def power {c : Cell} (f : Marks c) : Marks c :=
  transform f (fun t => t^2) (continuous_id.pow 2)

def trial (t x : ℝ) : ℝ := log (1+t*x+(t*x)^2)

theorem trial_cost (x : ℝ) : 0 < 1+x+x^2 := by
  nlinarith only [sq_nonneg (2*x+1)]

theorem trial_floor (t x : ℝ) : t*x+(-(t^2))*x^2 ≤ trial t x := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (trial_cost (t*x)))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ (trial_cost (t*x))]
  linarith only [sq_nonneg (t*x),sq_nonneg ((t*x)^2)]

theorem trial_continuous (t : ℝ) : Continuous (trial t) :=
  Continuous.log (by fun_prop) (fun x => (trial_cost (t*x)).ne')

theorem trial_bound (f : Marks c) (t : ℝ) :
    t • f + (-(t^2)) • power f ≤ transform f (trial t) (trial_continuous t) :=
  ⟨⟨fun _ => trial_floor _ _,fun _ => trial_floor _ _⟩,
    ⟨fun _ => trial_floor _ _,fun _ => trial_floor _ _⟩⟩

theorem trial_readout (f : Marks c) (t : ℝ) :
    (transform f (trial t) (trial_continuous t)).exponential =
      Marks.uniform c 1+t • f+t^2 • power f := by
  apply Prod.ext <;> apply Prod.ext <;> ext x <;>
    simp [transform,trial,Marks.exponential,Marks.uniform,power] <;>
    rw [exp_log (trial_cost _),mul_pow]

theorem charge_test (hg : G.turns k θ e β ω' B.Ω)
    (hc : ∀ f : Marks c, exp (F.score f-C) ≤ G.score f.exponential)
    (f : Marks c) (t : ℝ) :
    t*(F.score f-G.score f) ≤ C+t^2*(F.score (power f)+G.score (power f)) := by
  have ht := F.score_mono (trial_bound f t)
  rw [F.score_add,F.score_scale,F.score_scale] at ht
  have hi := (add_one_le_exp _).trans (hc (transform f (trial t) (trial_continuous t)))
  rw [trial_readout,G.score_add,G.score_add,Flux.score_const hg.2.2.2,G.score_scale,
    G.score_scale] at hi
  linarith only [ht,hi]

theorem power_floor (ht : F.turns k θ e β ω B.Ω) (f : Marks c) :
    (F.score f)^2 ≤ F.score (power f) := by
  let a := F.score f
  have hh (t : ℝ) : -a^2+2*a*t ≤ t^2 := by linarith only [sq_nonneg (t-a)]
  have he : Marks.uniform c (-(a^2))+(2*a) • f ≤ power f :=
    ⟨⟨fun _ => hh _,fun _ => hh _⟩,⟨fun _ => hh _,fun _ => hh _⟩⟩
  have hi := F.score_mono he
  rw [F.score_add,Flux.score_const ht.2.2.2,F.score_scale] at hi
  unfold a at hi
  linarith only [hi]

theorem power_price (ht : F.turns k θ e β ω B.Ω) (hg : G.turns k θ e β ω' B.Ω)
    (hc : ∀ f : Marks c, exp (F.score f-C) ≤ G.score f.exponential)
    (f : Marks c) :
    (F.score f-G.score f)^2 ≤ 4*min 1 C*(F.score (power f)+G.score (power f)) := by
  rcases le_total 1 C with hq|hq
  · rw [min_eq_left hq]
    linarith only [power_floor ht f,power_floor hg f,sq_nonneg (F.score f+G.score f),
      sq_nonneg (F.score f-G.score f)]
  rw [min_eq_right hq]
  have hi := discrim_le_zero (a := F.score (power f)+G.score (power f))
    (b := -(F.score f-G.score f)) (c := C)
    (fun t => by linarith only [charge_test hg hc f t])
  unfold discrim at hi
  linarith only [hi]

end Fusion.Geometry.Beam
