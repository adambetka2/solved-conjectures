import Stress

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace YM.Polar

theorem quaternion {c s : ℝ} (unit : c^2+s = 1) :
    2*s+(2-2*c)^2/2 = 2*(2-2*c) := by
  linarith

theorem trace_difference {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (equal : ‖x‖ = ‖y‖) :
    ‖y‖^2-⟪x,y⟫ = ‖x-y‖^2/2 := by
  rw [norm_sub_sq_real,equal]
  ring

theorem oscillator {s a δ : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hd : 0 ≤ δ)
    (sq : a^2 = s^2+δ^2) :
    s ≤ (a+s^2/a)/2 ∧ (a+s^2/a)/2 ≤ s+δ := by
  have hh : a ≤ s+δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  constructor
  · rw [le_div_iff₀ (by norm_num),← sub_le_iff_le_add',le_div_iff₀ ha]
    nlinarith [sq_nonneg (a-s)]
  · have h : s^2/a ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
    linarith

theorem conformal (q p t : ℝ) :
    (1+t^2*q^2/8)^2*(-p+3*t^2*q/(8*(1+t^2*q^2/8)))^2 =
    p^2+t^2*(q^2*p^2/4-3*p*q/4)+t^4*(q^2*p-3*q)^2/64 := by
  have hp : 0 < 1+t^2*q^2/8 := by positivity
  field_simp
  ring

variable {E F : Type} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
theorem square (s : E) (y : F) (z : E) (p : F)
    (split : ‖z‖^2+‖p‖^2=‖y‖^2) {tr : ℝ} (ibp : 2*⟪s,z⟫ = -tr) :
    ‖s+z‖^2+‖p‖^2 = ‖s‖^2+‖y‖^2-tr := by
  rw [norm_add_sq_real]
  linarith only [split,ibp]

theorem defects (s : E) (y : F) (z : E) (w : F)
    (hz : ‖z‖ ≤ ‖y‖) (hw : ‖w‖ ≤ ‖s‖) (hadj : ⟪s,z⟫ = ⟪y,w⟫)
    {tr a b excess : ℝ} (ibp : 2*⟪s,z⟫ = -tr)
    (upper : ‖s‖^2+‖y‖^2+excess ≤ a) (lower : b ≤ tr) :
    ‖s+z‖^2+excess ≤ a-b ∧ ‖y+w‖^2+excess ≤ a-b ∧
    b ≤ ‖s‖^2+‖y‖^2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h3 := sq_nonneg ‖s+z‖
  rw [norm_add_sq_real] at h3
  rw [norm_add_sq_real,norm_add_sq_real]
  constructor
  · linarith only [ibp,h1,upper,lower]
  constructor
  · linarith only [ibp,h2,hadj,upper,lower]
  · linarith only [ibp,h1,h3,lower]

theorem commutator (A : E → E) (anti : ∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) (x : E) :
    ⟪x,A x⟫ = 0 := by
  have he := anti x x
  rw [real_inner_comm x (A x)] at he
  linarith

theorem scales {x : ℝ} (hx : 0 < x) :
    x^2+(x^3)^2/(x^2)^2 = 2*x^2 ∧
    1/(1/x^2)+(1/x^2)^2*(x^3)^2 = 2*x^2 := by
  constructor <;> field_simp <;> ring

end YM.Polar

#print axioms YM.Polar.quaternion
#print axioms YM.Polar.trace_difference
#print axioms YM.Polar.oscillator
#print axioms YM.Polar.conformal
#print axioms YM.Polar.square
#print axioms YM.Polar.defects
#print axioms YM.Polar.commutator
#print axioms YM.Polar.scales
