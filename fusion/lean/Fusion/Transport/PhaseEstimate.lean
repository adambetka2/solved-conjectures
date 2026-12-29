module

public import Fusion.Transport.PhaseBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

theorem errors_nonnegative (B : FlightBox) (z : Site) : 0 ≤ errors B z := by
  unfold errors
  positivity

theorem scalar_cost {v : ℝ} (hv : 1 ≤ v) (r i j k l t : ℝ) :
    |sin t*(r+v^2*j)+cos t*(i+v*k+v^3*l)| ≤
      v^4*(1+|r|+|i|+(|j|+|k|+|l|)) := by
  have hp := zero_lt_one.trans_le hv
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (abs_sin_le_one _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _))).trans ?_
  rw [one_mul,one_mul]
  refine (add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _))).trans ?_
  simp only [abs_mul,abs_pow,abs_of_pos hp]
  have h0 := one_le_pow₀ hv (n := 4)
  have h1 := pow_le_pow_right₀ hv (show 1 ≤ (4:ℕ) by decide)
  rw [pow_one] at h1
  have h2 := pow_le_pow_right₀ hv (show 2 ≤ (4:ℕ) by decide)
  have h3 := pow_le_pow_right₀ hv (show 3 ≤ (4:ℕ) by decide)
  linarith only [mul_le_mul_of_nonneg_right h0 (abs_nonneg r),
    mul_le_mul_of_nonneg_right h0 (abs_nonneg i),mul_le_mul_of_nonneg_right h2 (abs_nonneg j),
    mul_le_mul_of_nonneg_right h1 (abs_nonneg k),mul_le_mul_of_nonneg_right h3 (abs_nonneg l),h0]

theorem response_le (B : FlightBox) (w : Mode) (a u r b p t : ℝ) (z : ℝ × ℝ) :
    |response B w r b p t z| ≤ budget B ((a,u,b),w,z) := by
  rw [response,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((abs_sin_le_one _).trans (by
    dsimp only [budget]
    have he := errors_nonnegative B (w,z)
    linarith only [he,abs_nonneg (realCost B w a u b z),abs_nonneg (imagCost B w a u b z)]))
    (exp_pos _).le

theorem global_rate {u v : ℝ} (h : Scaled w a u p v) (hv : 1 ≤ v) (B : FlightBox) (t : ℝ)
    (z : ℝ × ℝ) :
    |rate w a (v^2) u (response B w (p*u/v^2) (1/v) p t) z| ≤
      v^4*budget B ((a,u,1/v),w,z) := by
  dsimp only [budget,errors]
  rw [scaled_response h,abs_mul,abs_of_pos (exp_pos _),mul_left_comm (v^4)]
  exact mul_le_mul_of_nonneg_left (scalar_cost hv _ _ _ _ _ _) (exp_pos _).le

theorem active_rate {u v : ℝ} (h : Scaled w a u p v) (ha : Admitted B w (x,y))
    (hz : B.l^2/2 < x*y) (t : ℝ) :
    |rate w a (v^2) u (response B w (p*u/v^2) (1/v) p t) (x,y)| ≤
      budget B ((a,u,1/v),w,(x,y)) := by
  obtain ⟨hr,hi,hj⟩ := ha.cancel hz
  dsimp only [budget,errors]
  rw [scaled_response h,abs_mul,abs_of_pos (exp_pos _),hr,hi,hj]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa only [one_pow,one_mul,mul_zero] using scalar_cost (v := 1) le_rfl
    (realCost B w a u (1/v) (x,y)) (imagCost B w a u (1/v) (x,y)) 0 0 0
    (phase B w (p*u/v^2) (1/v) p t (x,y))

structure BandLimit (B : FlightBox) (M k θ a β u p : ℝ) : Prop where
  positive : 0 ≤ M
  curve : 0 ≤ k
  small : k*(B.R+B.Q) ≤ 1/2
  field : 0 ≤ θ
  guide : θ ≤ B.Θ
  layer : 0 < a
  size : a ≤ B.K
  fast : 1 ≤ β
  motor : |u| ≤ B.Ω
  width : a^2*p^2 ≤ M*β
  pitch : (p*u)^2 ≤ M*β^3

variable {M U : ℝ}

theorem BandLimit.beta (h : BandLimit B M k θ a β U p) : 0 < β := one_pos.trans_le h.fast

theorem BandLimit.transverse (h : BandLimit B M k θ a β U p) :
    |a*p/√β| ≤ √M := by
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg M)).mp
  rw [sq_abs,div_pow,sq_sqrt h.beta.le,sq_sqrt h.positive,mul_pow,div_le_iff₀ h.beta]
  exact h.width

theorem BandLimit.angular (h : BandLimit B M k θ a β U p) :
    |p*U/(β*√β)| ≤ √M := by
  apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg M)).mp
  rw [sq_abs,div_pow,mul_pow β,sq_sqrt h.beta.le,sq_sqrt h.positive,
    ← pow_succ,div_le_iff₀ (pow_pos h.beta 3)]
  exact h.pitch

theorem BandLimit.admit (h : BandLimit B M k θ a β U p)
    (hx : |z.1| ≤ B.R) (hy : |z.2| ≤ B.Q) :
    Admitted B (mode k θ a β U p) z := ⟨h.curve,h.small,h.field,hx,hy⟩

theorem BandLimit.mode_mem (h : BandLimit B M k θ a β U p) :
    mode k θ a β U p ∈ band B M := by
  have hc : k ≤ 1/(2*(B.R+B.Q)) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos B.span B.depth))]
    linarith only [h.small]
  refine ⟨⟨⟨h.curve,hc⟩,h.field,h.guide⟩,⟨abs_le.mp h.transverse,abs_le.mp h.angular⟩,
    abs_le.mp ?_,abs_le.mp ?_⟩
  · dsimp only [mode]
    rw [abs_mul,abs_of_pos h.layer]
    exact mul_le_mul h.size h.transverse (abs_nonneg _) B.layer.le
  · dsimp only [mode]
    rw [abs_mul,mul_comm]
    exact mul_le_mul h.motor h.angular (abs_nonneg _) B.drive

theorem BandLimit.station (h : BandLimit B M k θ a β U p) (hx : |z.1| ≤ B.R) (hy : |z.2| ≤ B.Q) :
    ((a,U,1/√β),mode k θ a β U p,z) ∈ range B M :=
  ⟨⟨⟨h.layer.le,h.size⟩,abs_le.mp h.motor,one_div_nonneg.mpr (sqrt_nonneg _),
    one_div_le_one_div_of_le one_pos (one_le_sqrt.mpr h.fast) |>.trans_eq (one_div_one)⟩,
    h.mode_mem,abs_le.mp hx,abs_le.mp hy⟩

end Dispersion

end Fusion.Transport
