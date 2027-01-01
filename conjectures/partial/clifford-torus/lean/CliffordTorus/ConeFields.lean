module

public import CliffordTorus.AnalyticFrame
public import CliffordTorus.FlatKernel
public import CliffordTorus.ConeSeparation
public import CliffordTorus.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered.Cone

open Gromov Gromov.Curved Gromov.Curved.Conormal MvPolynomial Finset

open scoped ContDiff
open Gromov.Nash Gromov.Targets
open Gromov.Jets Gromov.LocalDecomp Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven

abbrev Z := Enlarged FieldData
abbrev D := differentials FieldData
abbrev ev := sample coneTorus37Coord_analytic
def f (k : Fin 7) : Z := includeJets FieldData (X (k,0))
def weight : Axis → ℝ := ![6/7,3/7,2/7]
def rowOne : Axis → ℝ := ![-3/7,2/7,6/7]
def rowTwo : Axis → ℝ := ![2/7,-6/7,3/7]
def a (j : Axis) : Z :=
  field ⟨fun x => weight j * zrReal x j, contDiff_const.mul (zrReal_analytic j)⟩
def b (j : Axis) : Z :=
  field ⟨fun x => weight j * ziReal x j, contDiff_const.mul (ziReal_analytic j)⟩
def u := a 0 + a 1 + a 2
def v := b 0 + b 1 + b 2
def r := field ⟨rhoReal,rhoReal_analytic⟩

theorem ev_f (x : R 3) (k : Fin 7) : ev x (f k) = coneTorus37Coord x k := by
  rw [f,ev,sample_include]
  change RealChart.raw (data coneTorus37Coord_analytic) ⟨x,trivial⟩ (X (k,0)) = _
  rw [RealChart.raw_X isOpen_univ,RealChart.sample_apply]
  exact RealChart.lift_zero ((data coneTorus37Coord_analytic k).property) isOpen_univ _

theorem d_f (i : Axis) (k : Fin 7) :
    D i (f k) = includeJets FieldData (first k i) := by
  rw [f,D,include_differential]
  change includeJets FieldData (Gromov.Universal.total 7 i (X (k,0))) = _
  rw [Gromov.Universal.total_X,zero_add]
  rfl

theorem dd_f (i j : Axis) (k : Fin 7) :
    D i (D j (f k)) = includeJets FieldData (second k i j) := by
  rw [d_f,D,include_differential]
  exact congrArg (includeJets FieldData) (Gromov.Universal.total_X _ _ _)

theorem d_C (i : Axis) (c : ℝ) : D i (C c) = 0 := by
  change shift FieldData i (C c) = 0
  simp [shift]

theorem ev_a (x : R 3) (j : Axis) : ev x (a j) = weight j * zrReal x j := by
  rw [ev,a,sample_field]

theorem ev_b (x : R 3) (j : Axis) : ev x (b j) = weight j * ziReal x j := by
  rw [ev,b,sample_field]

theorem ev_u (x : R 3) : ev x u = u0Real x := by
  simp only [u,map_add,ev_a]; rfl

theorem ev_v (x : R 3) : ev x v = u1Real x := by
  simp only [v,map_add,ev_b]; rfl

theorem ev_r (x : R 3) : ev x r = rhoReal x := by rw [ev,r,sample_field]

theorem d_a (x : R 3) (i j : Axis) :
    ev x (D i (a j)) = if j = i then -ev x (b j) else 0 := by
  rw [ev_b,ev,a,D,sample_partial]
  change partial3 i (fun y => weight j * zrReal y j) x = _
  simp only [partial3_const_mul _ ((zrReal_analytic j).of_le (by simp)),partial3_zrReal]
  fin_cases j <;> simp only [ziReal,eq_comm (a := i)] <;> split <;> ring

theorem d_b (x : R 3) (i j : Axis) :
    ev x (D i (b j)) = if j = i then ev x (a j) else 0 := by
  rw [ev_a,ev,b,D,sample_partial]
  change partial3 i (fun y => weight j * ziReal y j) x = _
  simp only [partial3_const_mul _ ((ziReal_analytic j).of_le (by simp)),partial3_ziReal]
  fin_cases j <;> simp only [zrReal,eq_comm (a := i)] <;> split <;> ring

end CliffordTorus.Ordered.Cone
end
