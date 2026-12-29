module

public import Fusion.Geometry.ThermalPeak
public import Fusion.Transport.RapidPower
public import Fusion.Transport.StreamScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {F : Flux c} {v : Flow c}
    {m₀ k θ β ω t t₀ r u x z s h d C L U ε : ℝ}

def magnify (B : FlightBox) := max 1 (800*(B.R^2+B.Q^2)/gainFloor B.R B.Q B.Θ)

def onset (B : FlightBox) :=
  max (max 1 (2*rapidFloor B.R B.Q B.Θ B.K))
    (max ((magnify B*B.K/(B.R^2+B.Q^2))^2) (magnify B*B.Ω/(B.R^2+B.Q^2)))

def resolution (B : FlightBox) (c : Cell) (β ω : ℝ) :=
  magnify B*max (c.a/√β) (|ω|/β)

theorem enlarge (B : FlightBox) : 1 ≤ magnify B := le_max_left _ _

theorem onset_one (B : FlightBox) : 1 ≤ onset B :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem onset_fast (hb : onset B ≤ β) : 2*rapidFloor B.R B.Q B.Θ B.K ≤ β :=
  (le_max_right _ _).trans ((le_max_left _ _).trans hb)

theorem resolution_range (ha : B.contains c k θ) (hb : onset B ≤ β) (hw : |ω| ≤ B.Ω) :
    0 < resolution B c β ω ∧ resolution B c β ω ≤ c.diameterSq := by
  have hp := zero_lt_one.trans_le ((onset_one B).trans hb)
  have hc := zero_lt_one.trans_le (enlarge B)
  have hr := B.span
  have hd : 0 < B.R^2+B.Q^2 := by positivity
  have hs := sqrt_pos.mpr hp
  have hk := c.layer
  have h₁ := (max_le_iff.mp (max_le_iff.mp hb).2).1
  have h₂ := (max_le_iff.mp (max_le_iff.mp hb).2).2
  unfold resolution
  refine ⟨by positivity,?_⟩
  rw [Cell.diameterSq,ha.1,ha.2.1,mul_max_of_nonneg _ _ hc.le]
  apply max_le
  · have hi := le_trans (le_abs_self _) ((Real.sqrt_sq_eq_abs _).ge.trans (Real.sqrt_le_sqrt h₁))
    rw [← mul_div_assoc,div_le_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left ha.2.2.1 hc.le).trans
      (((div_le_iff₀ hd).mp hi).trans_eq (mul_comm _ _))
  rw [← mul_div_assoc,div_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hw hc.le).trans
    (((div_le_iff₀ hd).mp h₂).trans_eq (mul_comm _ _))

theorem resolution_cost (ha : B.contains c k θ) (hb : onset B ≤ β) (hw : |ω| ≤ B.Ω) :
    let d := resolution B c β ω
    magnify B*c.a^2 ≤ β*d^2 ∧ magnify B*|ω| * d ≤ β*d^2 := by
  intro d
  have hp := zero_lt_one.trans_le ((onset_one B).trans hb)
  have hc := zero_lt_one.trans_le (enlarge B)
  have hd : 0 < d := (resolution_range ha hb hw).1
  have hs := sqrt_pos.mpr hp
  have hk := c.layer
  have h₁ : magnify B*(c.a/√β) ≤ d := mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le
  have h₂ : magnify B*(|ω|/β) ≤ d := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  rw [← mul_div_assoc,div_le_iff₀ hs] at h₁
  rw [← mul_div_assoc,div_le_iff₀ hp] at h₂
  constructor
  · have hi := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le] at hi
    have hh : magnify B ≤ magnify B^2 := by nlinarith [enlarge B]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg c.a),hi]
  · linarith only [mul_le_mul_of_nonneg_right h₂ hd.le]

theorem resolution_scale (ha : B.contains c k θ) (hb : onset B ≤ β) (hw : |ω| ≤ B.Ω) :
    hingeScale c.R c.Q B.Θ |ω| c.a β (resolution B c β ω) := by
  let d := resolution B c β ω
  have hd : 0 < d := (resolution_range ha hb hw).1
  have hg := gain_floor_pos B.R B.Q B.guide
  have hc := zero_lt_one.trans_le (enlarge B)
  have he : 2*streamCost B.R B.Q c.a ≤ β*gainFloor B.R B.Q B.Θ := by
    have hh := onset_fast hb
    rw [rapidFloor,← mul_div_assoc,div_le_iff₀ hg] at hh
    have hu : streamCost B.R B.Q c.a ≤ streamCost B.R B.Q B.K := by
      unfold streamCost
      have := c.layer
      gcongr
      exact ha.2.2.1
    linarith
  obtain ⟨hl,hu⟩ := resolution_cost ha hb hw
  change _ ≤ β*d^2 at hl hu
  have hv : 800*(B.R^2+B.Q^2) ≤ magnify B*gainFloor B.R B.Q B.Θ :=
    (div_le_iff₀ hg).mp (le_max_right _ _)
  have h₁ := mul_le_mul_of_nonneg_right hv (sq_nonneg c.a)
  have h₂ := mul_le_mul_of_nonneg_right hv (mul_nonneg (abs_nonneg ω) hd.le)
  unfold hingeScale
  rw [ha.1,ha.2.1]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg d),h₁,h₂,
    mul_le_mul_of_nonneg_right hl hg.le,mul_le_mul_of_nonneg_right hu hg.le]

def biasFactor (B : FlightBox) := 4*rapidCap B.R B.Q B.Θ/(B.R*B.Q)

theorem biasFactor_pos (B : FlightBox) : 0 < biasFactor B := by
  have := B.span
  have := B.depth
  have := rapid_cap_pos (Q := B.Q) B.span B.guide
  unfold biasFactor
  positivity

theorem drift_charge (ha : B.contains c k θ) (hb : onset B ≤ β)
    (hf : F.turns k θ 1 β ω B.Ω) :
    F.hingeCost k |ω|/(c.R*c.Q) ≤ biasFactor B*(|ω|+k^2*c.a^2)/β := by
  have hp := zero_lt_one.trans_le ((onset_one B).trans hb)
  have hu : rapidFloor c.R c.Q B.Θ B.K ≤ β := by
    rw [ha.1,ha.2.1]
    linarith only [onset_fast hb,hp]
  have hv := rapid_weight ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.1 hf hu
  rw [ha.1,ha.2.1] at hv
  have hw : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  have hr := B.span
  have hq := B.depth
  rw [Flux.hingeCost,ha.1,ha.2.1,biasFactor,div_mul_eq_mul_div,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 4*(|ω|+k^2*c.a^2)*(B.R*B.Q)),
    show 0 ≤ β*|ω| * F.weighted*(B.R*B.Q) by positivity]

end Fusion.Geometry.Strip
