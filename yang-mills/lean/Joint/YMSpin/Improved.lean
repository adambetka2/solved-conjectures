import AssemblySpin

noncomputable section
set_option autoImplicit false
namespace YM.Improved
open Newton Gap

def disc (b : ℝ) := 1-16*b/3+10*b^2/9
def eps (b : ℝ) := 1-8*b/3-Real.sqrt (disc b)
def h (b : ℝ) := (3/2)*eps b
def q (b : ℝ) := 8*b/3+eps b

theorem admissible {b : ℝ} (hb : 0 ≤ b) (hs : b*(8/3+Real.sqrt 6) < 1) :
    0 < 1-8*b/3 ∧ 0 < disc b := by
  have hp : 0 ≤ b*Real.sqrt 6 := by positivity
  have hl : 0 < 1-8*b/3-b*Real.sqrt 6 := by linarith
  have hr : 0 < 1-8*b/3+b*Real.sqrt 6 := by linarith
  refine ⟨by linarith,?_⟩
  unfold disc
  linarith only [mul_pos hl hr,congrArg (fun t => b^2*t) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6))]

theorem radius {b : ℝ} (hb : 0 ≤ b) (hs : b*(8/3+Real.sqrt 6) < 1) :
    0 ≤ h b ∧ 9/2*b^2+8*b/3*h b+1/3*h b^2 = h b ∧ 8*b/3+2*(1/3)*h b < 1 := by
  obtain ⟨hl,hd⟩ := admissible hb hs
  have hp := Real.sqrt_pos.mpr hd
  have he := Real.sq_sqrt hd.le
  have hu : Real.sqrt (disc b) ≤ 1-8*b/3 := by
    apply (Real.sqrt_le_left hl.le).mpr
    unfold disc
    nlinarith
  unfold h eps
  have hg : disc b = 1-16*b/3+10*b^2/9 := rfl
  exact ⟨by linarith, by linarith only [he,hg], by linarith⟩

theorem ledger (b : ℝ) :
    (18+12*12)*(b/6)^2 = 9/2*b^2 ∧ (18+12*12)*b/(18*4) = 9*b/4 := by
  constructor <;> ring

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem vacuum (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (v : X) {b : ℝ}
    (hb : 0 ≤ b) (hs : b*(8/3+Real.sqrt 6) < 1) (hv : ‖v‖ ≤ 4*b)
    (quad : ∀ x y, ‖B x y‖ ≤ 1/3*‖x‖*‖y‖)
    (source : ‖B v v‖ ≤ (18+12*12)*(b/6)^2) :
    ∃ z, ‖z-v‖ ≤ h b ∧ v+B z z = z := by
  obtain ⟨h0,h1,h2⟩ := radius hb hs
  have ht (x : X) : ‖x - (LinearMap.id : X →ₗ[ℝ] X) (linear B v x)‖ ≤ 8*b/3*‖x‖ := by
    simp only [LinearMap.id_apply,linear,sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    linarith only [quad v x,quad x v,mul_le_mul_of_nonneg_right hv (norm_nonneg x)]
  rw [(ledger b).1] at source
  refine solve B LinearMap.id v v (by norm_num) (by positivity) h0 (fun _ _ h => h)
    ?_ ht quad h1.le h2
  simpa [Newton.residual] using source

theorem physical (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (M : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {b : ℝ} (hb : 0 ≤ b) (hs : b*(8/3+Real.sqrt 6) < 1) (hv : ‖v‖ ≤ 4*b)
    (vac : ∀ x y, Assembly.Approximable (B x y) ‖x‖ ‖y‖)
    (modes : ∀ x y, Assembly.Approximable (M x y) ‖x‖ ‖y‖)
    (source : ‖B v v‖ ≤ (18+12*12)*(b/6)^2) :
    ∃ z, ‖z-v‖ ≤ h b ∧ v+B z z = z ∧ ∀ (lam : ℝ) (f y : Y), 0 ≤ lam → y ≠ 0 →
      6*‖f‖ ≤ ‖y‖ → drift M z y = lam • f → 6*Real.sqrt (disc b) ≤ lam := by
  obtain ⟨z,hz,hf⟩ := vacuum B v hb hs hv
    (fun x y => Assembly.limiting (vac x y) (norm_nonneg _)) source
  refine ⟨z,hz,hf,?_⟩
  intro lam f y hlam hy hg he
  have hu : ‖z‖ ≤ 4*b+h b := by linarith only [hz,hv,norm_sub_norm_le z v]
  have ht := direct M z (by norm_num) hlam (by norm_num)
    (fun x y => Assembly.limiting (modes x y) (norm_nonneg _)) hu hy hg he
  unfold h eps at ht
  linarith only [ht]

end YM.Improved

#print axioms YM.Improved.admissible
#print axioms YM.Improved.radius
#print axioms YM.Improved.ledger
#print axioms YM.Improved.vacuum
#print axioms YM.Improved.physical
