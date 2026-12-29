module

public import Fusion.Geometry.CurrentPolicy
public import Fusion.Geometry.CoilDesign
public import Fusion.Geometry.PlateReserve
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.CoilLine

open Set Filter Topology Real

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k : ℝ} {J : Access}

theorem tilted_gain (hm : 0 < S.M) : √(1+S.M^2) * adjoint S.M < 1 := by
  have hh : 1 ≤ √(1+S.M^2) :=
    one_le_sqrt.mpr (by nlinarith)
  rw [adjoint,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  have hs := sq_sqrt (by positivity : 0 ≤ 1 + S.M^2)
  nlinarith

theorem strict_thresholds (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K)
    (ht : |X.offset S D.P k| < X.U / 2)
    (hw : 2 * (D.P.w + D.P.b) / (1 + S.M) + X.U < S.I)
    (hn : J.total ∈ Ioc 0 (adjoint S.M * X.U / 2)) : X.ranked S D.P k J := by
  obtain ⟨hl,hu⟩ := Hardware.device_radii hr hk
  have ha := S.adjoint_pos
  have hj := hn.1
  have h₁ : 0 < √(1 + S.M^2) * J.total := by positivity
  have h₂ : √(1 + S.M^2) * J.total < J.total / adjoint S.M := by
    rw [lt_div_iff₀ ha,mul_right_comm]
    exact mul_lt_of_lt_one_left hj (tilted_gain hr.1.1)
  have h₃ : J.total / adjoint S.M < X.U - |X.offset S D.P k| := by
    apply lt_of_le_of_lt (b := X.U / 2) _ (by linarith)
    rw [div_le_iff₀ ha]
    linarith [hn.2]
  have h₄ : X.U - |X.offset S D.P k| ≤ X.U := sub_le_self _ (abs_nonneg _)
  simp only [ranked,Diagnostic.threshold,Diagnostic.ambiguity,Diagnostic.full,Diagnostic.tilted,
    Diagnostic.scanned,Diagnostic.fixed,min_eq_left (h₁.trans (h₂.trans h₃)).le,
    min_eq_left (h₂.trans h₃).le,min_eq_left h₃.le,min_eq_right h₄]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem offset_control (P : Pulse) (hx : X.baseY S = S.M * X.baseX S) (hu : 0 < X.U) :
    ∃ K : ℝ, 0 < K ∧ ∀ k ∈ Ioc 0 K, |X.offset S P k| < X.U/2 := by
  let g (k z : ℝ) :=
    let v := X.baseX S + X.baseY S + (1 - S.M) * z
    ((1-S.M) * (v * sinc (2*k*v)) - (1+S.M)*(X.baseX S-X.baseY S+(1+S.M)*z))/2
  let f (k : ℝ) := -(g k (-(P.w+P.b)) + g k (P.w+P.b))/(2*(1+S.M))
  have h₀ : f 0 = 0 := by
    simp only [f,g,mul_zero,zero_mul,sinc_zero,mul_one,hx]
    apply div_eq_zero_iff.mpr
    left
    ring
  have he : ∀ᶠ k in 𝓝 (0 : ℝ), |f k| < X.U/2 :=
    Hardware.at_zero (by unfold f g; fun_prop) (by fun_prop) (by rw [h₀,abs_zero]; positivity)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε/2,by positivity,?_⟩
  intro k hk
  have hp := hk.1
  have h : ∀ v, v * sinc (2*k*v) = wave k v := by
    intro v
    by_cases hz : v = 0
    · simp [wave,hz]
    rw [sinc_of_ne_zero (mul_ne_zero (by positivity) hz),wave]
    field_simp
  have h' : f k = X.offset S P k := by simp only [f,g,h,offset,slope]
  rw [← h']
  apply hh
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  linarith [hk.2]

end Fusion.Geometry.CoilLine
