module

public import ControlledCurvature.Coefficient
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

def four (a b : ℤ) : Fin 2 → Fin 4 → ℤ :=
  ![![a,0,b,b],![0,a,b,-b]]

lemma four_frequency (a b : ℤ) (x : R 2) :
    frequency (four a b) x =
      ![(a:ℝ)*x 0,a*x 1,b*(x 0+x 1),b*(x 0-x 1)] := by
  ext i
  fin_cases i <;> simp [frequency,four,Fin.sum_univ_two] <;> ring

private lemma four_bound {a b C : ℝ} (h : 2*b^2 ≤ a^2)
    (hc : 4*(a^4+2*b^4) ≤ C ^ 2*(a^2+2*b^2)^2) (u v : ℝ) :
    4*((a*u)^4+(a*v)^4+(b*(u+v))^4+(b*(u-v))^4) ≤
      C ^ 2*((a*u)^2+(a*v)^2+(b*(u+v))^2+(b*(u-v))^2)^2 := by
  have he : 4*b^4 ≤ a^4 := by nlinarith [pow_le_pow_left₀ (by positivity) h 2]
  calc
    _ ≤ 4*(a^4+2*b^4) * (u^2+v^2)^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (u*v))]
    _ ≤ C ^ 2*(a^2+2*b^2)^2 * (u^2+v^2)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

theorem four_circles {C : ℝ} (h : Real.sqrt (3/2) < C) : CliffordBound 2 4 C := by
  have hc : 0 < C := (Real.sqrt_nonneg _).trans_lt h
  have hh : 3/2 < C ^ 2 := (Real.sqrt_lt' hc).mp h
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : 4*((Real.sqrt 2)^4+2) < C ^ 2*((Real.sqrt 2)^2+2)^2 := by
    rw [show (Real.sqrt 2)^4 = 4 by rw [show (4:ℕ) = 2*2 from rfl, pow_mul,h₂]; norm_num,h₂]
    linarith
  have hl : Continuous (fun t : ℝ => 4*(t^4+2)) := by fun_prop
  have hr : Continuous (fun t : ℝ => C ^ 2*(t^2+2)^2) := by fun_prop
  have ho : IsOpen {t : ℝ | 4*(t^4+2) < C ^ 2*(t^2+2)^2} := isOpen_lt hl hr
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds he))
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn (show Real.sqrt 2 < z from hz)
  have hrat : 4*((r:ℝ)^4+2) < C ^ 2*((r:ℝ)^2+2)^2 := hz' ⟨hrl,hru⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hpos : 0 < (r:ℝ) := (Real.sqrt_nonneg _).trans_lt hrl
  have hs := (Real.sqrt_lt' hpos).mp hrl
  rw [Rat.cast_def] at hrat hs hpos
  have hn : (0 : ℝ) < r.num := by simpa using (lt_div_iff₀ hd).mp hpos
  refine ⟨hc.le,four r.num r.den,?_,?_⟩
  · intro x y heq
    rw [four_frequency,four_frequency] at heq
    funext i
    fin_cases i
    · exact mul_left_cancel₀ hn.ne' (congrFun heq 0)
    · exact mul_left_cancel₀ hn.ne' (congrFun heq 1)
  intro x
  rw [four_frequency,Fin.sum_univ_four,Fin.sum_univ_four]
  norm_num
  have hs' : 2*(r.den:ℝ)^2 ≤ r.num^2 := by
    field_simp at hs
    linarith
  have hr' : 4*((r.num:ℝ)^4+2*r.den^4) ≤ C ^ 2*(r.num^2+2*(r.den:ℝ)^2)^2 := by
    field_simp at hrat
    linarith
  exact four_bound hs' hr' _ _

theorem four_circle_limit : CliffordLimit 2 4 (baseline 2) := by
  intro ε hε
  apply four_circles
  norm_num [baseline]
  linarith

end Gromov.Controlled
end
