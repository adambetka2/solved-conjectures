import Colors

noncomputable section
set_option autoImplicit false
namespace YM.Plaquette
open Exterior Newton Gap

def ratio (N : ℝ) := 7/8-1/(4*N^2*(N+2))
def same (N : ℝ) := 2*((1-1/N)*(N*(N+1)/2)^2 +
    (1+1/N)*(N*(N-1)/2)^2 + (g N)^2/N)
def disc (c u d : ℝ) := (1-2*c*u)^2-4*c^2*u^2*d
def radius (c u d : ℝ) := (1-2*c*u-Real.sqrt (disc c u d))/(2*c)

theorem ledger {N : ℝ} (hn : 2 ≤ N) (b : ℝ) :
    (same N + 12*K N*(cas N 1)^2*N^4)*(b/(4*cas N 1))^2 =
      ratio N*K N*(N^2*b)^2 := by
  have hp : 0 < N := by linarith
  have hh : 0 < N-1 := by linarith
  have hg : 0 < N^2-1 := by nlinarith
  unfold same K g cas ratio
  field_simp
  ring

theorem limits {N : ℝ} (hn : 2 ≤ N) : 0 ≤ ratio N ∧ ratio N < 7/8 := by
  have hp : 0 < N := by linarith
  unfold ratio
  have hh : 1/(4*N^2*(N+2)) ≤ (1:ℝ)/(4*2^2*(2+2)) := by gcongr
  exact ⟨by linarith only [hh], sub_lt_self _ (by positivity)⟩

theorem effective {c u d : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hs : 2*c*u*(1+Real.sqrt d) < 1) :
    0 < 1-2*c*u ∧ 0 < disc c u d := by
  have hg : 0 ≤ 2*c*u*Real.sqrt d := by positivity
  have hp : 0 < 1-2*c*u-2*c*u*Real.sqrt d := by linarith
  have hq : 0 < 1-2*c*u+2*c*u*Real.sqrt d := by linarith
  unfold disc
  exact ⟨by linarith, by linarith only [mul_pos hp hq, congrArg (fun x => 4*c^2*u^2*x) (Real.sq_sqrt hd)]⟩

theorem centered {c u d : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hl : 0 < 1-2*c*u) (hr : 0 < disc c u d) :
    0 ≤ radius c u d ∧ d*c*u^2+2*c*u*radius c u d+c*radius c u d^2 = radius c u d ∧
    2*c*(u+radius c u d) = 1-Real.sqrt (disc c u d) := by
  have hh := Real.sq_sqrt hr.le
  have he : disc c u d = (1-2*c*u)^2-4*c^2*u^2*d := rfl
  have hp : Real.sqrt (disc c u d) ≤ 1-2*c*u := by
    apply (Real.sqrt_le_left hl.le).mpr
    rw [he]
    exact sub_le_self _ (by positivity)
  unfold radius
  refine ⟨div_nonneg (sub_nonneg.mpr hp) (by positivity),?_,?_⟩
  · field_simp
    linarith only [hh,he]
  · field_simp
    ring

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem sectors (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) {c u d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hu : ‖v‖ ≤ u)
    (hl : 0 < 1-2*c*u) (hr : 0 < disc c u d)
    (quad : ∀ x y, ‖B x y‖ ≤ c*‖x‖*‖y‖)
    (mix : ∀ x y, ‖C x y‖ ≤ c*‖x‖*‖y‖) (hvv : ‖B v v‖ ≤ d*c*u^2) :
    ∃ z, ‖z-v‖ ≤ radius c u d ∧ v+B z z = z ∧ ∀ (lam G : ℝ) (f y : Y), 0 ≤ lam →
      0 < G → y ≠ 0 → G*‖f‖ ≤ ‖y‖ → drift C z y = lam • f →
      G*Real.sqrt (disc c u d) ≤ lam := by
  have ⟨h0,h1,h2⟩ := centered hc hd hl hr
  have ht (x : X) : ‖x - (LinearMap.id : X →ₗ[ℝ] X) (linear B v x)‖ ≤ 2*c*u*‖x‖ := by
    simp only [LinearMap.id_apply,linear,sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    linarith only [quad v x,quad x v,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ c*‖x‖ by positivity)]
  have hu0 := (norm_nonneg _).trans hu
  have he : ‖Newton.residual B v v‖ ≤ d*c*u^2 := by simpa [Newton.residual] using hvv
  obtain ⟨z,hz,hf⟩ := solve B LinearMap.id v v hc.le (show 0 ≤ 2*c*u by positivity) h0 (fun _ _ h => h)
    he ht quad h1.le (by linarith only [h2,Real.sqrt_pos.mpr hr])
  refine ⟨z,hz,hf,?_⟩
  intro lam G f y hlam hG hy hg heig
  have hw : ‖z‖ ≤ u+radius c u d := by linarith only [hz,hu,norm_sub_norm_le z v]
  have h := direct C z hc.le hlam hG mix hw hy hg heig
  rw [h2] at h
  linarith only [h]

theorem three_colors :
    0 < 1-2*K 3*(3^2*(2759/10000)) ∧
    (17/1000:ℝ)^2 < disc (K 3) (3^2*(2759/10000)) (ratio 3) ∧
    (3/10:ℝ)^2 < disc (K 3) (3^2*(1/4)) (ratio 3) := by
  norm_num [disc,K,g,ratio]

end YM.Plaquette

#print axioms YM.Plaquette.ledger
#print axioms YM.Plaquette.limits
#print axioms YM.Plaquette.effective
#print axioms YM.Plaquette.centered
#print axioms YM.Plaquette.sectors
#print axioms YM.Plaquette.three_colors
