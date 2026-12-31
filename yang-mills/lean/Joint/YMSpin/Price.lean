import Bending

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace YM.Price

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

def cost (s : ℝ) (x : E) := Q x x - s*‖x‖^2

theorem dual {f z x : E} (nn : ∀ y, 0 ≤ Q y y) (sym : ∀ a b, Q a b = Q b a)
    (solve : ∀ y, Q z y = ⟪f,y⟫) (pos : 0 < ⟪f,z⟫) :
    ⟪f,x⟫^2 ≤ ⟪f,z⟫*Q x x := by
  let a := ⟪f,x⟫
  let b := ⟪f,z⟫
  have hh := nn (b • x - a • z)
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [sym x z,solve x,solve z] at hh
  apply le_of_mul_le_mul_left _ pos
  unfold a b at hh
  linarith only [hh]

theorem lower {f z x : E} {s p : ℝ} (nn : ∀ y, 0 ≤ Q y y)
    (sym : ∀ a b, Q a b = Q b a)
    (solve : ∀ y, Q z y = ⟪f,y⟫) (pos : 0 < ⟪f,z⟫)
    (unit : ‖x‖ = 1) (signal : p ≤ ⟪f,x⟫^2) :
    p/⟪f,z⟫-s ≤ cost Q s x := by
  unfold cost
  rw [unit,one_pow,mul_one,sub_le_sub_iff_right,div_le_iff₀ pos,mul_comm (Q x x)]
  exact signal.trans (dual Q nn sym solve pos)

theorem normalized {f z : E} (solve : ∀ y, Q z y = ⟪f,y⟫)
    (pos : 0 < ‖z‖) (s : ℝ) :
    let x := ‖z‖⁻¹ • z
    ‖x‖ = 1 ∧ ⟪f,x⟫^2 = ⟪f,z⟫^2/‖z‖^2 ∧
    cost Q s x = ⟪f,z⟫/‖z‖^2-s := by
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']
  dsimp only [cost]
  refine ⟨hu,?_,?_⟩
  · rw [inner_smul_right]
    field_simp
  · simp only [hu,map_smul,LinearMap.smul_apply,solve,smul_eq_mul]
    field_simp

theorem optimal {f z : E} (nn : ∀ y, 0 ≤ Q y y) (sym : ∀ a b, Q a b = Q b a)
    (solve : ∀ y, Q z y = ⟪f,y⟫) (hp : 0 < ⟪f,z⟫) (hz : 0 < ‖z‖) (s : ℝ) :
    ∃ x : E, ‖x‖ = 1 ∧ ⟪f,x⟫^2 = ⟪f,z⟫^2/‖z‖^2 ∧
      ∀ y : E, ‖y‖ = 1 → ⟪f,x⟫^2 ≤ ⟪f,y⟫^2 → cost Q s x ≤ cost Q s y := by
  obtain ⟨hu,hv,he⟩ := normalized Q solve hz s
  refine ⟨‖z‖⁻¹ • z,hu,hv,?_⟩
  intro y hyp hy
  have hh := lower Q (s:=s) nn sym solve hp hyp hy
  rw [hv,show ⟪f,z⟫^2/‖z‖^2/⟪f,z⟫ = ⟪f,z⟫/‖z‖^2 by field_simp] at hh
  exact he.le.trans hh

theorem fill {f z d : E} (solve : ∀ y, Q z y = ⟪f,y⟫)
    (zero : ∀ x, Q d x = 0) (hd : ‖d‖ = 1) (orth : ⟪z,d⟫ = 0) (dark : ⟪f,d⟫ = 0)
    {p : ℝ} (hp : 0 ≤ p) (pos : 0 < ⟪f,z⟫) (cap : p * ‖z‖^2 ≤ ⟪f,z⟫^2) :
    ∃ x : E, ‖x‖ = 1 ∧ ⟪f,x⟫^2 = p ∧ Q x x = p/⟪f,z⟫ := by
  let a := Real.sqrt p/⟪f,z⟫
  let b := Real.sqrt (1-a^2*‖z‖^2)
  have ha : a^2 = p/⟪f,z⟫^2 := by unfold a; rw [div_pow,Real.sq_sqrt hp]
  have hs : 0 ≤ 1-a^2*‖z‖^2 := by
    rw [sub_nonneg,ha,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    simpa using cap
  have hb : b^2 = 1-a^2*‖z‖^2 := Real.sq_sqrt hs
  refine ⟨a • z + b • d,?_,?_,?_⟩
  · have hn := norm_nonneg (a • z + b • d)
    have he : ‖a • z + b • d‖^2 = 1 := by
      rw [norm_add_sq_real,real_inner_smul_left,inner_smul_right,orth,norm_smul,norm_smul,
          Real.norm_eq_abs,Real.norm_eq_abs,hd,mul_pow, mul_pow, sq_abs,sq_abs,hb]
      ring
    nlinarith
  · rw [inner_add_right,inner_smul_right,inner_smul_right,dark,mul_zero,add_zero,mul_pow,ha]
    field_simp
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      zero,solve,dark]
    have he : a^2*⟪f,z⟫ = p/⟪f,z⟫ := by rw [ha];field_simp
    linarith only [he]

end YM.Price

#print axioms YM.Price.dual
#print axioms YM.Price.lower
#print axioms YM.Price.normalized
#print axioms YM.Price.optimal
#print axioms YM.Price.fill
