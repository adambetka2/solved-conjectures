module

public import SquareGap.Range.ElectricQuadratic


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
set_option maxRecDepth 8192

variable {p q r s : Tile} {e : Edge} {b : ℝ}
variable {F G : Site → ℝ}

def projectLink (b : ℝ) (e : Edge) (F : Site → ℝ) (X : Site) :=
  ∫ u, F (Function.update X e u) * Sheet.density b (X e) u ∂su2Haar

lemma project_comm (b : ℝ) {j : Edge} (hn : j ≠ e) (hf : Continuous F) (X : Site) :
    projectLink b j (averageLink e F) X = averageLink e (projectLink b j F) X := by
  have c : Continuous (fun t : SU2 × SU2 =>
      F (Function.update (Function.update X j t.1) e t.2) * Sheet.density b (X j) t.1) :=
    (hf.comp ((continuous_update e).comp (((upd_cont X j).comp continuous_fst).prodMk
      continuous_snd))).mul ((Sheet.density_fixed b _).comp continuous_fst)
  unfold projectLink averageLink
  simp_rw [← integral_mul_const,Function.update_of_ne hn]
  rw [integral_integral_swap (ci c)]
  simp_rw [Function.update_comm hn]

lemma project_zero (e : Edge) (F : Site → ℝ) : projectLink 0 e F = averageLink e F := by
  funext X
  simp [projectLink,averageLink,Sheet.density,Sheet.single_zero]

lemma project_fixed (h : Fixed e F) (b : ℝ) (X : Site) : projectLink b e F X = F X := by
  unfold Fixed at h
  simp only [projectLink,h,integral_const_mul,Sheet.density_integral,mul_one]

lemma average_fixed (e : Edge) (F : Site → ℝ) : Fixed e (averageLink e F) := by
  intro X u
  simp only [averageLink, Function.update_idem]

lemma Fixed.average {j : Edge} (h : Fixed j F) (e : Edge) : Fixed j (averageLink e F) := by
  by_cases n : j = e
  · subst j
    exact average_fixed _ _
  intro X u
  unfold Fixed at h
  simp only [averageLink,Function.update_comm n,h]

lemma average_eigen {j : Edge} (hn : j ≠ e) (hf : Continuous F) {d : ℝ}
    (h : ∀ X, projectLink b j F X = d * F X) (X : Site) :
    projectLink b j (averageLink e F) X = d * averageLink e F X := by
  rw [project_comm b hn hf]
  simp only [averageLink,h,integral_const_mul]

lemma Vanishes.average {j : Edge} (h : Vanishes j F) (hn : j ≠ e) (hf : Continuous F) :
    Vanishes j (averageLink e F) := by
  intro X
  rw [← project_zero,project_comm 0 hn hf,project_zero]
  unfold Vanishes at h
  change (∫ u, averageLink j F (Function.update X e u) ∂su2Haar) = 0
  simp only [h,integral_zero]

lemma Shape.average (h : Shape p q F) (a : e ∈ links p) (b : e ∈ links q) :
    Shape p q (averageLink e F) := by
  refine ⟨average_cont _ h.cont,fun i j => (h.outside i j).average e,?_,?_⟩
  · intro j i k
    exact (h.left i k).average (by rintro rfl; contradiction) h.cont
  intro j i k
  exact (h.right i k).average (by rintro rfl; contradiction) h.cont

lemma average_gauge (e : Edge) (h : ∀ (g : GaugeRect 4 4 4) X, F (gaugeAct g X) = F X)
    (g : GaugeRect 4 4 4) (X : Site) :
    averageLink e F (gaugeAct g X) = averageLink e F X := by
  let l := g e.1
  let r := (g (stepVertexRect e.1 e.2))⁻¹
  have g1 (u : SU2) : Function.update (gaugeAct g X) e (l * u * r) =
      gaugeAct g (Function.update X e u) := by
    funext j
    by_cases n : j = e
    · subst j
      simp only [Function.update_self,gaugeAct,l,r]
    simp only [Function.update_of_ne n,gaugeAct]
  unfold averageLink
  rw [← integral_su2Haar_mul_right r (fun u => F (Function.update (gaugeAct g X) e u)),
    ← integral_su2Haar_mul_left l (fun u => F (Function.update (gaugeAct g X) e (u*r)))]
  simp only [g1,h]

lemma average_inner (e : Edge) (hf : Continuous F) :
    (∫ U, averageLink e F U * F U ∂ν) = ∫ U, averageLink e F U ^ 2 ∂ν := by
  rw [integral_link e (F := fun U => averageLink e F U * F U) ((average_cont _ hf).mul hf)]
  have l := average_fixed e F
  unfold Fixed at l
  simp_rw [l,integral_const_mul, sq]
  rfl

end Results.YMSquareBound.Range.Cubic
