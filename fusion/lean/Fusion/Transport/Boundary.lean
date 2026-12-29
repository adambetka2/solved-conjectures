module

public import Fusion.Transport.Tolerance
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

structure Certificate where
  plus : ℝ
  minus : ℝ
  escape : ℝ
  D : ℝ
  defect : ℝ
  plus_nonneg : 0 ≤ plus
  minus_nonneg : 0 ≤ minus
  escape_nonneg : 0 ≤ escape
  defect_nonneg : 0 ≤ defect
  balance : plus + minus + escape = 1
  error : |plus - minus - D| ≤ escape + defect

structure Cell where
  a : ℝ
  R : ℝ
  Q : ℝ
  p : ℕ
  b : ℝ
  w : ℝ
  d : ℝ
  c : ℝ
  m : ℝ
  layer : 0 < a
  span : 0 < R
  depth : 0 < Q
  width : 0 < b
  thickness : 0 ≤ w
  insideX : |d| + w + b ≤ R
  insideY : |c| + |m| * (w + b) ≤ Q

abbrev Segment (r : ℝ) := Set.Icc (-r) r

abbrev Rect (S : Cell) := Segment S.R × Segment S.Q

structure Coefficients (S : Cell) where
  weight : Rect S → ℝ
  variation : Rect S → ℝ
  driftX : Rect S → ℝ
  driftY : Rect S → ℝ
  δ : ℝ
  χ : ℝ
  V : ℝ
  attenuation : 0 ≤ δ ∧ δ < 1
  rate : 0 ≤ χ
  speed : 0 ≤ V
  range : ∀ z, 1 - δ ≤ weight z ∧ weight z ≤ 1 ∧ |variation z| ≤ χ ∧
    |driftX z| ≤ V ∧ |driftY z| ≤ V

structure Flux (S : Cell) where
  plus : FiniteMeasure (Segment S.Q)
  minus : FiniteMeasure (Segment S.Q)
  high : FiniteMeasure (Segment S.R)
  low : FiniteMeasure (Segment S.R)
  heat : FiniteMeasure (Rect S)

def load {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α) : ℝ :=
  (μ : Measure α).real Set.univ

def trace {r : ℝ} (μ : FiniteMeasure (Segment r)) (f : ℝ → ℝ) : ℝ :=
  ∫ t, f t.val ∂(μ : Measure (Segment r))

namespace Cell

variable (S : Cell)

def N : ℝ := angle S.a S.R

def M : ℝ := angle S.a S.Q

def incident (f : ℝ → ℝ) : ℝ :=
  spread (fun u => ∫ t in (0 : ℝ)..1,
    (f (u + S.b * t ^ S.p) + f (u - S.b * t ^ S.p)) / 2) S.w S.d

def sourceY (x : ℝ) : ℝ := S.c - S.m * (x - S.d)

def ideal : ℝ := thick S.p S.a S.R S.b S.w S.d

def momentX : ℝ := S.incident fun x => angle S.a x ^ 2

def momentY : ℝ := S.incident fun x => angle S.a (S.sourceY x) ^ 2

def difference : ℝ := S.momentY - S.momentX

end Cell

def projected (a r h v x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (a ^ 2 + r * x ^ 2) * deriv (deriv f) x + ((r + h) * x + v) * deriv f x

namespace Coefficients

variable {S : Cell} (K : Coefficients S)

def operate (f g : ℝ → ℝ) (z : Rect S) : ℝ :=
  let x := z.1.val
  let y := z.2.val
  projected S.a (K.weight z) (K.variation z) (K.driftX z) x f * g y +
    f x * projected S.a (K.weight z) (-K.variation z) (K.driftY z) y g -
    2 * K.weight z * x * y * deriv f x * deriv g y

def errorRate : ℝ := K.δ + K.χ + K.V / S.a

def spreadRate : ℝ := K.δ + (S.N + S.M) * K.errorRate

def coercivity (B : ℝ) : ℝ := 1 - K.δ - B * K.errorRate

end Coefficients

namespace Flux

variable {S : Cell} (F : Flux S)

def escape : ℝ := load F.high + load F.low

def total : ℝ := load F.plus + load F.minus + F.escape

def outflow (f g : ℝ → ℝ) : ℝ :=
  f S.R * trace F.plus g + f (-S.R) * trace F.minus g +
  g S.Q * trace F.high f + g (-S.Q) * trace F.low f

def steady (K : Coefficients S) : Prop :=
  ∀ (f g : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    Integrable (K.operate f g) (F.heat : Measure (Rect S)) ∧
    F.outflow f g = S.incident (fun x => f x * g (S.sourceY x)) +
      ∫ z, K.operate f g z ∂(F.heat : Measure (Rect S))

def defect (K : Coefficients S) : ℝ := K.errorRate * load F.heat / S.N

def budget (K : Coefficients S) : ℝ := 2 * K.spreadRate * load F.heat

def account (K : Coefficients S) : Prop :=
  F.total = 1 ∧
  |load F.plus - load F.minus - S.ideal| ≤ F.escape + F.defect K ∧
  (1 - F.escape) * S.N ^ 2 ≤ S.M ^ 2 - S.difference + F.budget K ∧
  F.escape * S.M ^ 2 ≤ S.N ^ 2 + S.difference + F.budget K ∧
  2 * K.coercivity S.N * load F.heat ≤ S.N ^ 2 - S.momentX ∧
  2 * K.coercivity S.M * load F.heat ≤ S.M ^ 2 - S.momentY

end Flux

def BoundaryTarget : Prop :=
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S), F.steady K →
    F.account K ∧ ∃ c : Certificate, c.plus = load F.plus ∧ c.minus = load F.minus ∧
      c.escape = F.escape ∧ c.D = S.ideal ∧ c.defect = F.defect K ∧
      c.plus ≤ (1 + c.D + c.defect) / 2 ∧ c.minus ≤ (1 - c.D + c.defect) / 2 ∧
      (1 + c.D - c.defect) / 2 - c.escape ≤ c.plus ∧
      (1 - c.D - c.defect) / 2 - c.escape ≤ c.minus

namespace Certificate

variable (c : Certificate)

theorem plus_upper : c.plus ≤ (1 + c.D + c.defect) / 2 := by
  linarith [c.balance, (abs_le.mp c.error).2]

theorem minus_upper : c.minus ≤ (1 - c.D + c.defect) / 2 := by
  linarith [c.balance, (abs_le.mp c.error).1]

theorem plus_lower : (1 + c.D - c.defect) / 2 - c.escape ≤ c.plus := by
  linarith [c.balance, (abs_le.mp c.error).1]

theorem minus_lower : (1 - c.D - c.defect) / 2 - c.escape ≤ c.minus := by
  linarith [c.balance, (abs_le.mp c.error).2]

end Certificate

theorem thick_zero_width (p : ℕ) (a R b d : ℝ) :
    thick p a R b 0 d = imbalance p a R b d := by
  simp only [thick, spread, zero_mul, add_zero, sub_zero, intervalIntegral.integral_const, one_smul]
  ring

theorem load_nonneg {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α) : 0 ≤ load μ :=
  measureReal_nonneg

theorem trace_const {r : ℝ} (μ : FiniteMeasure (Segment r)) (c : ℝ) :
    trace μ (fun _ => c) = load μ * c := by
  rw [trace, integral_const, smul_eq_mul, load]

namespace Cell

variable (S : Cell)

theorem N_pos : 0 < S.N := angle_pos S.layer S.span

theorem M_pos : 0 < S.M := angle_pos S.layer S.depth

theorem incident_const (c : ℝ) : S.incident (fun _ => c) = c := by
  simp only [incident, spread, intervalIntegral.integral_const, sub_zero, one_smul]
  ring

theorem incident_nonneg {f : ℝ → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ S.incident f := by
  have hp (u : ℝ) :
      0 ≤ ∫ t in (0 : ℝ)..1, (f (u + S.b * t ^ S.p) + f (u - S.b * t ^ S.p)) / 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
      div_nonneg (add_nonneg (h _) (h _)) (by norm_num)
  exact intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num)

theorem incident_angle : S.incident (angle S.a) = S.N * S.ideal := by
  have he : S.ideal = S.incident (angle S.a) / S.N := by
    unfold ideal thick imbalance signal pair incident spread N
    simp only [← add_div, div_right_comm _ (angle S.a S.R) (2 : ℝ)]
    rw [← intervalIntegral.integral_div]
  rw [he, mul_div_cancel₀ _ S.N_pos.ne']

theorem ideal_bound : |S.ideal| ≤ 1 :=
  thick_le_one S.p S.layer S.span S.thickness (by linarith [S.insideX, S.width])

end Cell

namespace Coefficients

variable {S : Cell} (K : Coefficients S)

def applyX (f : ℝ → ℝ) (z : Rect S) : ℝ :=
  projected S.a (K.weight z) (K.variation z) (K.driftX z) z.1 f

def applyY (g : ℝ → ℝ) (z : Rect S) : ℝ :=
  projected S.a (K.weight z) (-K.variation z) (K.driftY z) z.2 g

theorem operate_x (f : ℝ → ℝ) : K.operate f (fun _ => 1) = K.applyX f := by
  funext z
  simp [operate, applyX, projected]

theorem operate_y (g : ℝ → ℝ) : K.operate (fun _ => 1) g = K.applyY g := by
  funext z
  simp [operate, applyY, projected]

end Coefficients

namespace Flux

variable {S : Cell} {K : Coefficients S} {F : Flux S}

def outX (F : Flux S) (f : ℝ → ℝ) : ℝ :=
  f S.R * load F.plus + f (-S.R) * load F.minus + trace F.high f + trace F.low f

def outY (F : Flux S) (g : ℝ → ℝ) : ℝ :=
  trace F.plus g + trace F.minus g + g S.Q * load F.high + g (-S.Q) * load F.low

theorem steady_x (hs : F.steady K) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Integrable (K.applyX f) (F.heat : Measure (Rect S)) ∧
    F.outX f = S.incident f + ∫ z, K.applyX f z ∂(F.heat : Measure (Rect S)) := by
  simpa only [outflow, outX, Coefficients.operate_x, trace_const, one_mul, mul_one]
    using hs f (fun _ => 1) hf contDiff_const

theorem steady_y (hs : F.steady K) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Integrable (K.applyY g) (F.heat : Measure (Rect S)) ∧
    F.outY g = S.incident (fun x => g (S.sourceY x)) +
      ∫ z, K.applyY g z ∂(F.heat : Measure (Rect S)) := by
  simpa only [outflow, outY, Coefficients.operate_y, trace_const, one_mul, mul_one]
    using hs (fun _ => 1) g contDiff_const hg

theorem balance (hs : F.steady K) : F.total = 1 := by
  have h := (steady_x hs (f := fun _ => 1) contDiff_const).2
  simp [outX, trace_const, Coefficients.applyX, projected, Cell.incident_const] at h
  unfold total escape
  linarith

theorem escape_nonneg (F : Flux S) : 0 ≤ F.escape :=
  add_nonneg (load_nonneg F.high) (load_nonneg F.low)

end Flux

theorem trace_bound {r C : ℝ} (μ : FiniteMeasure (Segment r)) {f : ℝ → ℝ}
    (h : ∀ t, |t| ≤ r → |f t| ≤ C) : |trace μ f| ≤ C * load μ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun t : Segment r => by
      rw [Real.norm_eq_abs]
      exact h t.val (abs_le.mpr t.property))

theorem trace_nonneg {r : ℝ} (μ : FiniteMeasure (Segment r)) {f : ℝ → ℝ}
    (h : ∀ t, 0 ≤ f t) : 0 ≤ trace μ f := integral_nonneg fun _ => h _

theorem angle_bound {a R x : ℝ} (ha : 0 < a) (hx : |x| ≤ R) :
    |angle a x| ≤ angle a R := by
  rw [abs_le, ← angle_neg]
  exact ⟨angle_mono ha (abs_le.mp hx).1, angle_mono ha (abs_le.mp hx).2⟩

namespace Flux

variable {S : Cell} {K : Coefficients S} {F : Flux S}

theorem outX_bound (hs : F.steady K) {f : ℝ → ℝ} {C : ℝ}
    (hp : f S.R = C) (hn : f (-S.R) = C) (hf : ∀ t, 0 ≤ f t)
    (hu : ∀ t, |t| ≤ S.R → f t ≤ C) :
    (1 - F.escape) * C ≤ F.outX f ∧ F.outX f ≤ C := by
  have hh (t : ℝ) (ht : |t| ≤ S.R) : |f t| ≤ C := by
    rw [abs_of_nonneg (hf _)]
    exact hu t ht
  have hb := balance hs
  unfold total escape at hb
  rw [outX, hp, hn, escape]
  have h₁ := (le_abs_self _).trans (trace_bound F.high hh)
  have h₂ := (le_abs_self _).trans (trace_bound F.low hh)
  constructor <;> linarith [trace_nonneg F.high hf, trace_nonneg F.low hf, congrArg (C * ·) hb]

theorem outY_bound (hs : F.steady K) {f : ℝ → ℝ} {C : ℝ}
    (hp : f S.Q = C) (hn : f (-S.Q) = C) (hf : ∀ t, 0 ≤ f t)
    (hu : ∀ t, |t| ≤ S.Q → f t ≤ C) :
    F.escape * C ≤ F.outY f ∧ F.outY f ≤ C := by
  have hh (t : ℝ) (ht : |t| ≤ S.Q) : |f t| ≤ C := by
    rw [abs_of_nonneg (hf _)]
    exact hu t ht
  have hb := balance hs
  unfold total escape at hb
  rw [outY, hp, hn, escape]
  have h₁ := (le_abs_self _).trans (trace_bound F.plus hh)
  have h₂ := (le_abs_self _).trans (trace_bound F.minus hh)
  constructor <;> linarith [trace_nonneg F.plus hf, trace_nonneg F.minus hf, congrArg (C * ·) hb]

theorem signed_error (hs : F.steady K) {E : ℝ}
    (h : |∫ z, K.applyX (angle S.a) z ∂(F.heat : Measure (Rect S))| ≤ E) :
    |load F.plus - load F.minus - S.ideal| ≤ F.escape + E / S.N := by
  have hd : ContDiff ℝ 2 (angle S.a) := (contDiff_id.div_const S.a).arsinh
  have hq := (steady_x hs hd).2
  rw [outX, angle_neg, S.incident_angle] at hq
  have h₁ := abs_le.mp (trace_bound F.high (f := angle S.a) (fun _ hx => angle_bound S.layer hx))
  have h₂ := abs_le.mp (trace_bound F.low (f := angle S.a) (fun _ hx => angle_bound S.layer hx))
  have h₃ := abs_le.mp h
  rw [← mul_le_mul_iff_right₀ S.N_pos, mul_add, mul_div_cancel₀ _ S.N_pos.ne',
    ← abs_of_pos S.N_pos, ← abs_mul, abs_of_pos S.N_pos, abs_le]
  unfold escape
  unfold Cell.N at hq ⊢
  constructor <;> linarith

end Flux

end Fusion.Transport
