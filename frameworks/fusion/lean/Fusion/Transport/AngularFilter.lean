module

public import Fusion.Transport.AngularTrack
public import Fusion.Transport.JitterIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set



variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

def central (p d : ℝ) := 1/(1+p*d^2)

def edge (p d : ℝ) := d/(1+p*d^2)

def edgeRate (p d v : ℝ) := v*(1-p*d^2)/(1+p*d^2)^2

structure Aperture (S : Cell) (L : ℝ) (f : ℝ → ℝ) : Prop where
  regular : ContDiff ℝ 1 f
  size : 0 ≤ L
  bound : ∀ x ∈ Source.chartInterval S, |f x| ≤ L ∧ |deriv f x| ≤ L

structure Tariff (S : Cell) (q : ℝ → ℝ) (p D A E : ℝ) (U : ℝ → ℝ) : Prop where
  frequency : 0 < p
  scale : 0 < D
  edgeCost : 0 ≤ A
  centerCost : 0 ≤ E
  regular : ContDiff ℝ 1 U
  bound : ∀ x ∈ Source.chartInterval S, |U x| ≤ E ∧
    D*central p (deriv q x) ≤ deriv U x ∧ D*|edge p (deriv q x)| ≤ A

def reading (q f : ℝ → ℝ) (p t x : ℝ) := f x*sin (p*q x+t)

def primitive (q f : ℝ → ℝ) (p t x : ℝ) :=
  -(edge p (deriv q x)*f x*cos (p*q x+t))

theorem central_nonneg (hp : 0 < p) (d : ℝ) : 0 ≤ central p d := by
  unfold central
  positivity

theorem edge_central (hp : 0 < p) (d : ℝ) : p*d*edge p d = 1-central p d := by
  unfold edge central
  field_simp
  ring

theorem edge_reg (hp : 0 < p) : ContDiff ℝ 1 (edge p) :=
  contDiff_id.div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
    (fun z => (show (0:ℝ) < 1+p*z^2 by positivity).ne')

theorem edge_rate {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hp : 0 < p) (x : ℝ) :
    HasDerivAt (fun z => edge p (deriv q z)) (edgeRate p (deriv q x) (deriv (deriv q) x)) x := by
  have hd := ((deriv_smooth hq).differentiable one_ne_zero x).hasDerivAt
  have hu := hd.div (((hd.pow 2).const_mul p).const_add 1)
    (show 1+p*deriv q x^2 ≠ 0 by positivity)
  convert hu using 1
  · rfl
  simp only [edgeRate,Pi.pow_apply]
  push_cast
  ring

theorem edge_bound (hp : 0 < p) {d v : ℝ} (hv : |v| ≤ 3) :
    |edgeRate p d v| ≤ 3*central p d := by
  have hd : 0 ≤ p*d^2 := by positivity
  have he : |1-p*d^2| ≤ 1+p*d^2 := by
    rw [abs_le]
    constructor <;> linarith only [hd]
  rw [edgeRate,abs_div,abs_of_pos (by positivity : 0 < (1+p*d^2)^2),abs_mul,central]
  rw [div_le_iff₀ (by positivity : 0 < (1+p*d^2)^2)]
  exact (mul_le_mul hv he (abs_nonneg _) (by norm_num)).trans_eq (by field_simp)

theorem primitive_reg {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 1 f)
    (hp : 0 < p) (t : ℝ) : ContDiff ℝ 1 (primitive q f p t) :=
  ((((edge_reg hp).comp (deriv_smooth hq)).mul hf).mul
    ((contDiff_const.mul (hq.of_le (by decide))).add contDiff_const).cos).neg

theorem primitive_deriv {q : ℝ → ℝ} (hq : ContDiff ℝ 2 q) (hf : ContDiff ℝ 1 f)
    (hp : 0 < p) (t x : ℝ) :
    reading q f p t x-deriv (primitive q f p t) x =
    central p (deriv q x)*reading q f p t x+
      (edgeRate p (deriv q x) (deriv (deriv q) x)*f x+
        edge p (deriv q x)*deriv f x)*cos (p*q x+t) := by
  have hh := ((edge_rate hq hp x).mul (hf.differentiable one_ne_zero x).hasDerivAt).mul
    ((((hq.differentiable (by decide) x).hasDerivAt.const_mul p).add_const t).cos)
  have he : deriv (primitive q f p t) x = _ := hh.neg.deriv
  rw [he,reading,Pi.mul_apply]
  linear_combination -(f x*sin (p*q x+t))*edge_central hp (deriv q x)

theorem Aperture.read (hf : Aperture S L f) (q : ℝ → ℝ) (p t : ℝ)
    (hx : x ∈ Source.chartInterval S) : |reading q f p t x| ≤ L := by
  rw [reading,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hf.bound x hx).1

theorem Track.local_loss (h : Track B S k e r m₀ s₀) (hf : Aperture S L f)
    (hp : 0 < p) (t : ℝ) (hx : x ∈ Source.chartInterval S) :
    let q := track B S k e r
    |reading q f p t x-deriv (primitive q f p t) x| ≤
      L*(4*central p (deriv q x)+|edge p (deriv q x)|) := by
  intro q
  have hh := h.shape x hx
  have hu : |deriv (deriv q) x| ≤ 3 :=
    abs_le.mpr ⟨hh.1.1,hh.1.2.trans (by linarith only [h.tilt])⟩
  have hc := central_nonneg hp (deriv q x)
  obtain ⟨hl,hr⟩ := hf.bound x hx
  rw [primitive_deriv (track_smooth B S k e r) hf.regular hp]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hc]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf.read q p t hx) hc)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (abs_add_le ..))).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add le_rfl (add_le_add (mul_le_mul (edge_bound hp hu) hl (abs_nonneg _)
      (mul_nonneg (by norm_num) hc)) (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))).trans_eq ?_
  ring

end Angular

end Fusion.Transport
