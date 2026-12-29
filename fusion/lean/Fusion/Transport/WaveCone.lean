module

public import Fusion.Transport.WaveBound
public import Fusion.Geometry.SignalAction

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {C δ x y ω₁ ω₂ : ℝ}

def confined (B : FlightBox) (C : ℝ) :=
  ∀ (q k θ x y : ℝ), 0 ≤ q → q ≤ 1 → ((k,θ),(x,y)) ∈ domain B.R B.Q B.Θ →
    |integral B spread (k,θ) (x,y)| ≤ C ∧ |integral B (skew B q) (k,θ) (x,y)| ≤ C

theorem finite_paths (B : FlightBox) : ∃ C : ℝ, 0 < C ∧ confined B C := by
  have hh : ContDiff ℝ 2 (lift (fun _ => integral B spread)) :=
    smooth_base (integral_smooth B spread_regular)
  have he : ContDiff ℝ 2 (lift (bends B)) := bends_smooth B
  obtain ⟨C,h⟩ := (compact B 1).bddAbove_image
    (hh.continuous.abs.max he.continuous.abs).continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro q k θ x y h₁ h₂ hz
  have hm : ((q,0,0),((k,θ),(x,y))) ∈ allowed B 1 :=
    ⟨⟨⟨h₁,h₂⟩,abs_le.mp (by norm_num),abs_le.mp (by rw [abs_zero]; positivity)⟩,hz⟩
  exact max_le_iff.mp ((h (Set.mem_image_of_mem _ hm)).trans (le_max_right _ _))

def radius (B : FlightBox) := (B.R^2+B.Q^2)/2

def floorTime (B : FlightBox) := B.R*B.l/2

def cone (B : FlightBox) (C : ℝ) := 1/(1+radius B+B.K*C)

theorem radius_pos (B : FlightBox) : 0 < radius B := by
  have := B.span
  unfold radius
  positivity

theorem time_pos (B : FlightBox) : 0 < floorTime B := by
  have := B.span
  have := B.pad
  unfold floorTime
  positivity

theorem cone_range (B : FlightBox) (hC : 0 < C) : 0 < cone B C ∧ cone B C ≤ 1 := by
  have ht := radius_pos B
  have hk := B.layer
  unfold cone
  exact ⟨by positivity, (div_le_one (by positivity)).mpr
    (by linarith only [ht,mul_pos hk hC])⟩

theorem scales (hb : B.contains S k θ) (hu : 1 ≤ β) (hp : 0 < p)
    (hl : δ ≤ 1) (ha : S.a*√β*p ≤ δ*β) :
    0 ≤ S.a^2*p^2/β ∧ S.a^2*p^2 ≤ 1*β ∧ |S.a^2*p/β| ≤ B.K*δ := by
  have hβ := zero_lt_one.trans_le hu
  have hs := S.layer
  have he : 1 ≤ √β := by simpa using Real.sqrt_le_sqrt hu
  have hw : S.a*p ≤ δ*β := by
    linarith only [ha,mul_le_mul_of_nonneg_right he (mul_pos hs hp).le]
  have hw' : S.a*√β*p ≤ β := ha.trans (mul_le_of_le_one_left hβ.le hl)
  have ht := pow_le_pow_left₀ (by positivity) hw' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt hβ.le] at ht
  refine ⟨by positivity,le_of_mul_le_mul_left ?_ hβ,?_⟩
  · linarith only [ht]
  rw [abs_of_pos (by positivity),div_le_iff₀ hβ]
  linarith only [mul_le_mul hb.2.2.1 hw (mul_pos hs hp).le B.layer.le]

theorem sine_interval (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : x ≤ y) :
    (y-x)/2 ≤ sin y-sin x ∧ sin y-sin x ≤ y-x := by
  rcases he.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,h₀⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
    (fun z _ => hasDerivAt_sin z)
  have hh : |z| ≤ 1 := abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hy).2⟩
  have hl : 1/2 ≤ cos z := by
    have hs : z^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg z) hh
    linarith only [one_sub_sq_div_two_le_cos (x := z),hs]
  have hu := cos_le_one z
  rw [h₀,le_div_iff₀ (sub_pos.mpr h)] at hl
  rw [h₀,div_le_iff₀ (sub_pos.mpr h)] at hu
  constructor <;> linarith only [hl,hu]

end Wave

end Fusion.Transport
