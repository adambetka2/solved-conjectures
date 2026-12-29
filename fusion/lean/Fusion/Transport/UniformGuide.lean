module

public import Fusion.Transport.AxisBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

variable {S : Cell} {K : Coefficients S} {F : Flux S} {R Q Θ β ε : ℝ} {n : ℕ}

theorem scale_small (hp : 0 < β) (hn : 2 ≤ S.N)
    (ht : 16*S.R*(n+2).factorial/β ≤ S.N) : 4*S.a*S.N^(n+1) ≤ β := by
  have hh := S.N_pos
  have ha := S.layer
  have he : exp S.N ≤ 4*sinh S.N := by
    rw [sinh_eq]
    have hl := exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)
    linarith only [hn,hl,add_one_le_exp S.N]
  rw [Cell.N,angle,sinh_arsinh] at he
  change exp S.N ≤ 4*(S.R/S.a) at he
  have hf : 0 < ((n+2).factorial : ℝ) := by positivity
  have hg := (pow_div_factorial_le_exp _ hh.le (n+2)).trans he
  rw [← mul_div_assoc,div_le_div_iff₀ hf ha,show n+2 = (n+1)+1 by rfl, pow_succ _ (n+1)] at hg
  rw [div_le_iff₀ hp] at ht
  apply le_of_mul_le_mul_right _ hh
  linarith only [ht,hg]

theorem ratio_small {C H N : ℝ} (hn : 2 ≤ N) (he : 0 < ε)
    (ht : (|C| + |H|)/ε ≤ N) : C/N + H/N^2 ≤ ε := by
  have hh : 0 < N := by linarith
  have hp := div_le_div_of_nonneg_right (le_abs_self C) hh.le
  have hq := (div_le_div_of_nonneg_right (le_abs_self H) (sq_nonneg N)).trans
    (div_le_div_of_nonneg_left (abs_nonneg H) hh (show N ≤ N^2 by nlinarith))
  refine (add_le_add hp hq).trans ?_
  rw [← add_div, div_le_iff₀ hh,mul_comm ε]
  exact (div_le_iff₀ he).mp ht

def level (R Q Θ β ε : ℝ) (n : ℕ) : ℝ :=
  max 2 (max (16*R*(n+2).factorial/β) ((|axisCost R Q Θ β n| + |capCost R Q Θ|)/ε))

theorem uniform_scale (hR : 0 < R) (Q Θ : ℝ) (hp : 0 < β) (n : ℕ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Cell, S.R = R → S.Q = Q → S.a ≤ A →
      2 ≤ S.N ∧ 4*S.a*S.N^(n+1) ≤ β ∧ axisError S Θ β n ≤ ε := by
  let L := level R Q Θ β ε n
  have hl : 2 ≤ L := le_max_left _ _
  have hs : 0 < sinh L := sinh_pos_iff.mpr (by linarith)
  refine ⟨R / sinh L, div_pos hR hs, ?_⟩
  intro S hr hq ha
  have hn : L ≤ S.N := by
    rw [← sinh_le_sinh,Cell.N,angle,sinh_arsinh,hr,le_div_iff₀ S.layer,mul_comm]
    exact (le_div_iff₀ hs).mp ha
  have hu := hl.trans hn
  have hd := (max_le_iff.mp (max_le_iff.mp hn).2)
  refine ⟨hu,scale_small hp hu ?_,?_⟩
  · rw [hr]
    exact hd.1
  · rw [axisError,hr,hq]
    exact ratio_small hu he hd.2

end Axis

theorem uniform_limit : UniformTarget := by
  intro R Q b w p Θ ε hR _ hb _ hp _ he
  have hw : ∃ β n, 0 < β ∧ ∀ S : Cell, S.b = b → S.w = w → S.p = p → S.scale β n := by
    rcases hp with hl | hr
    · exact ⟨b,p,hb,fun S h _ h' => ⟨hb,hl, Or.inl ⟨h.symm,h'.symm⟩⟩⟩
    · exact ⟨w,1,hr,fun S _ h _ => ⟨hr,by decide,Or.inr ⟨h.symm,rfl⟩⟩⟩
  obtain ⟨β,n,hβ,hs⟩ := hw
  obtain ⟨A,hA,h⟩ := Axis.uniform_scale hR Q Θ hβ n he
  refine ⟨A,hA,?_⟩
  intro S K F θ hr hq h₁ h₂ h₃ ha hθ ht hk hv hf σ hd
  obtain ⟨hn,hu,hl⟩ := h S hr hq ha
  exact (Axis.bound hθ ht hk hv hf (hs S h₁ h₂ h₃) hn hu hd).trans hl

end Fusion.Transport
