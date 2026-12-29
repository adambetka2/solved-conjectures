module

public import CliffordTorus.AuxiliaryJets
public import Gromov.LocalDecomp.TorusThreeSeven
public import Mathlib.Analysis.Analytic.Order

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open scoped ContDiff
open Filter Set Topology Gromov Gromov.Universal Gromov.Jets Gromov.Targets
open Gromov.LocalDecomp Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Curved.Conormal

variable {f : R 3 → R 7} (hf : ContDiff ℝ ω f)

def origin : (Set.univ : Set (R 3)) := ⟨0,trivial⟩

def data (hf : ContDiff ℝ ω f) : RealChart.Fields origin 7 :=
  fields isOpen_univ origin (X := f) fun _ => (hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).contDiffAt

def atPoint (hf : ContDiff ℝ ω f) (x : R 3) : Base →+* ℝ :=
  (RealChart.raw (data hf) ⟨x,trivial⟩).toRingHom

def read (b : Base) (x : R 3) := atPoint hf x b

theorem read_denom {b : Base} {k : ℕ} (hk : Expr.weight b ≤ k) (x : R 3) :
    read hf b x = denom b k (jet k f x) :=
  (Expr.read_weight (gather_reads isOpen_univ origin ⟨x,trivial⟩
    (X := f) (fun _ => (hf.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).contDiffAt) k) hk).symm

theorem read_analytic (b : Base) : ContDiff ℝ ω (read hf b) := by
  rw [show read hf b = _ from funext (read_denom hf (le_refl (Expr.weight b)))]
  exact denom_analytic hf b

theorem read_partial (b : Base) (i : Axis) (x : R 3) :
    read hf (rationalTotal 7 i b) x = fderiv ℝ (read hf b) x (basisVector i) := by
  let M := Expr.fieldModel isOpen_univ (data hf)
  have he (a : Base) (y : R 3) : read hf a y = (M.ev a).val ⟨y,trivial⟩ :=
    (Expr.field_eval isOpen_univ (data hf) a ⟨y,trivial⟩).symm
  rw [he]
  change (M.ev (total 7 i b)).val ⟨x,trivial⟩ = _
  rw [← M.chain]
  change RealChart.partialD origin i (M.ev b).val ⟨x,trivial⟩ = _
  unfold RealChart.partialD
  have hh : (fun y : R 3 => (M.ev b).val (RealChart.retract origin y)) = read hf b := by
    funext y
    rw [he]
    simp [RealChart.retract]
  rw [hh]
  rfl

def axisLine (x : R 3) (i : Axis) (t : ℝ) := x + t • basisVector i

theorem along (x : R 3) (i : Axis) (b : Base) :
    _root_.deriv (read hf b ∘ axisLine x i) = read hf (rationalTotal 7 i b) ∘ axisLine x i := by
  funext t
  have hl : HasDerivAt (axisLine x i) (basisVector i) t := by
    have hh := ((hasDerivAt_id' t).smul_const (basisVector i)).const_add x
    rw [one_smul] at hh
    exact hh
  rw [Function.comp_apply,read_partial]
  exact (((read_analytic hf b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem axis_zero (x : R 3) (i : Axis) (t : ℝ) {b : Base}
    (h : stays (rationalTotal 7) (RingHom.ker (atPoint hf x)) b) :
    read hf b (axisLine x i t) = 0 := by
  have hl : ContDiff ℝ ω (axisLine x i) := by unfold axisLine; fun_prop
  have ha : AnalyticOnNhd ℝ (read hf b ∘ axisLine x i) univ := ((read_analytic hf b).comp hl).analyticOnNhd
  have hz : ∀ (n : ℕ) (g : Base), stays (rationalTotal 7) (RingHom.ker (atPoint hf x)) g →
      iteratedDeriv n (read hf g ∘ axisLine x i) 0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro g hg
      rw [iteratedDeriv_zero, Function.comp_apply, show axisLine x i 0 = x by simp [axisLine]]
      exact hg []
    | succ n ih =>
      intro g hg
      rw [iteratedDeriv_succ',along]
      exact ih _ (hg.next i)
  have ho : analyticOrderAt (read hf b ∘ axisLine x i) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha _ (mem_univ 0))).mpr
      (fun j _ => hz j b h)
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero ha
    isPreconnected_univ (mem_univ 0) (analyticOrderAt_eq_top.mp ho) (mem_univ t)

theorem axis_stays (x : R 3) (i : Axis) (t : ℝ) {b : Base}
    (h : stays (rationalTotal 7) (RingHom.ker (atPoint hf x)) b) :
    stays (rationalTotal 7) (RingHom.ker (atPoint hf (axisLine x i t))) b := by
  intro l
  have hh : stays (rationalTotal 7) (RingHom.ker (atPoint hf x))
      (repeatD (rationalTotal 7) l b) := by
    induction l generalizing b with
    | nil => exact h
    | cons j l ih => exact ih (h.next j)
  exact axis_zero hf x i t hh

theorem live_at_every_point {b : Base} {y : R 3} (hne : read hf b y ≠ 0) (x : R 3) :
    ¬ stays (rationalTotal 7) (RingHom.ker (atPoint hf x)) b := by
  intro h
  have h0 := axis_stays hf x 0 (y 0 - x 0) h
  have h1 := axis_stays hf _ 1 (y 1 - x 1) h0
  have h2 := axis_zero hf _ 2 (y 2 - x 2) h1
  apply hne
  refine Eq.trans (congrArg (read hf b) ?_) h2
  funext i
  fin_cases i <;> simp [axisLine,basisVector]

end CliffordTorus.Ordered
end
