module

public import CliffordTorus.CompactSolver

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open scoped ContDiff
open Filter Set Topology Gromov Gromov.Universal Gromov.Jets Gromov.Targets
open Gromov.LocalDecomp Gromov.LocalDecomp.TorusThreeSeven
open Gromov.Curved.Conormal
open MvPolynomial

abbrev FieldData := {g : R 3 → ℝ // ContDiff ℝ ω g}

def duplicate (g : FieldData) : R 3 → R 7 := fun x _ => g.val x

theorem dup_analytic (g : FieldData) : ContDiff ℝ ω (duplicate g) :=
  contDiff_pi.mpr fun _ => g.property

def auxiliary (x : R 3) (v : FieldData × MI 3) : Base :=
  C (atPoint (dup_analytic v.1) x (X (0,v.2)))

def field (g : FieldData) : Enlarged FieldData := X (Sum.inr g,0)

variable {f : R 3 → R 7} (hf : ContDiff ℝ ω f)

def sample (x : R 3) : Enlarged FieldData →+* ℝ :=
  (atPoint hf x).comp (forget (auxiliary x))

theorem at_constant (x : R 3) (r : ℝ) : atPoint hf x (C r) = r := by
  change RealChart.raw (data hf) ⟨x,trivial⟩ (C r) = r
  simp [RealChart.raw,RealChart.evaluate]

theorem sample_C (x : R 3) (r : ℝ) : sample hf x (C r) = r := by
  simp [sample,forget,at_constant]

theorem sample_inl (x : R 3) (k : Fin 7) (m : MI 3) :
    sample hf x (X (Sum.inl k,m)) = atPoint hf x (X (k,m)) := by
  simp [sample,forget]

theorem sample_inr (x : R 3) (g : FieldData) (m : MI 3) :
    sample hf x (X (Sum.inr g,m)) = atPoint (dup_analytic g) x (X (0,m)) := by
  simp [sample,forget,auxiliary,at_constant]

theorem sample_field (x : R 3) (g : FieldData) :
    sample hf x (field g) = g.val x := by
  rw [field,sample_inr]
  change RealChart.raw (data (dup_analytic g)) ⟨x,trivial⟩ (X (0,0)) = _
  rw [RealChart.raw_X isOpen_univ,RealChart.sample_apply]
  exact RealChart.lift_zero ((data (dup_analytic g) 0).property) isOpen_univ _

theorem sample_include (x : R 3) (b : Base) :
    sample hf x (includeJets FieldData b) = atPoint hf x b := by
  rw [sample,RingHom.comp_apply,retract]

theorem read_axis (i : Axis) (b : Base) (x : R 3) :
    HasDerivAt (fun t => atPoint hf (axisLine x i t) b)
      (atPoint hf x (total 7 i b)) 0 := by
  have hh : Differentiable ℝ (read hf b ∘ axisLine x i) :=
    ((read_analytic hf b).comp (show ContDiff ℝ ω (axisLine x i) by
      unfold axisLine;fun_prop)).differentiable (by simp)
  have he := (hh 0).hasDerivAt
  rw [along,Function.comp_apply,show axisLine x i 0 = x by simp [axisLine]] at he
  exact he

theorem sample_axis (i : Axis) (x : R 3) (b : Enlarged FieldData) :
    HasDerivAt (fun t => sample hf (axisLine x i t) b) (sample hf x (shift FieldData i b)) 0 := by
  have h0 : axisLine x i 0 = x := by simp [axisLine]
  have hx (v : (Fin 7 ⊕ FieldData) × MI 3) :
      HasDerivAt (fun t => sample hf (axisLine x i t) (X v))
        (sample hf x (shift FieldData i (X v))) 0 := by
    rcases v with ⟨k|g,m⟩
    · simp only [shift_variable,sample_inl]
      have h := read_axis hf i (X (k,m)) x
      rwa [total_X] at h
    · simp only [shift_variable,sample_inr]
      have h := read_axis (dup_analytic g) i (X (0,m)) x
      rwa [total_X] at h
  induction b using MvPolynomial.induction_on with
  | C a => simp [sample_C,shift,hasDerivAt_const]
  | add b c hb hc =>
    simp only [map_add]
    exact hb.add hc
  | mul_X b v hb =>
    have h := hb.mul (hx v)
    simp only [h0] at h
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add]
    rw [add_comm, mul_comm (sample hf x (X v))]
    exact h

theorem vanishes (b : Enlarged FieldData) (h : ∀ x, sample hf x b = 0) (x : R 3) :
    stays (differentials FieldData) ((RingHom.ker (atPoint hf x)).comap (forget (auxiliary x))) b := by
  intro l
  induction l generalizing b with
  | nil => exact h x
  | cons i l ih =>
    rw [repeatD]
    apply ih
    intro y
    have hh := (sample_axis hf i y b).deriv.symm
    rw [show (fun t => sample hf (axisLine y i t) b) = (fun _ : ℝ => (0 : ℝ)) from
      funext (fun t => h _),deriv_const'] at hh
    exact hh

end CliffordTorus.Ordered
end
