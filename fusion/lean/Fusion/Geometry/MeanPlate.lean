module

public import Fusion.Geometry.CrestContact
public import Fusion.Geometry.CrestDensity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}

def arrival (O : Optic) (j : ℝ) (c : Cell) (x : ℝ) := O.reading j (sampleLabel c O.k x)

def meanGrade (O : Optic) (j : ℝ) (c : Cell) (t : ℝ) :=
  c.incident (fun x => green t (O.arrival j c x))

theorem mean_formula (O : Optic) (j : ℝ) (c : Cell) (y : ℝ) :
    O.benchMean j c y = O.meanGrade j c (O.linear y) := rfl

theorem arrival_mem (O : Optic) (j : ℝ) (c : Cell) (x : ℝ) :
    O.arrival j c x ∈ Icc 0 1 := O.uniform_grade.1.2.2 _

theorem arrival_cont (hj : j ∈ Icc O.lo O.hi) (c : Cell) (t : ℝ) :
    Continuous (fun x => green t (O.arrival j c x)) :=
  (green_continuous t).comp ((reading_cont hj).comp (label_continuous _ _))

theorem mean_cont (hj : j ∈ Icc O.lo O.hi) (c : Cell) : Continuous (O.meanGrade j c) := by
  have hh (t u : ℝ) : -|t-u| ≤ O.meanGrade j c t-O.meanGrade j c u := by
    rw [meanGrade,meanGrade,← c.incident_sub (arrival_cont hj _ _) (arrival_cont hj _ _)]
    exact c.incident_floor ((arrival_cont hj _ _).sub (arrival_cont hj _ _))
      fun x _ => (abs_le.mp (green_displacement (O.arrival_mem j c x) t u)).1
  suffices LipschitzWith 1 (O.meanGrade j c) from this.continuous
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_le.mpr ⟨hh t u,by have := hh u t; rw [abs_sub_comm u] at this; linarith⟩

theorem graded.onto (hg : O.graded ε g) (ht : t ∈ Icc 0 1) :
    ∃ y ∈ O.extent, g y = t :=
  intermediate_value_Icc (by linarith only [O.H.span] : -3*O.H.R ≤ 3*O.H.R)
    hg.1.1.continuousOn (by rwa [hg.2.1,hg.2.2.1] : t ∈ Icc _ _)

theorem mean_peak (hj : j ∈ Icc O.lo O.hi) (c : Cell) :
    ∃ y, O.highest (O.benchMean j c) y := by
  have hh : Continuous (O.benchMean j c) := (mean_cont hj c).comp O.uniform_grade.1.1
  obtain ⟨y,hy,he⟩ := isCompact_Icc.exists_isMaxOn (show O.extent.Nonempty from
    nonempty_Icc.mpr (by linarith only [O.H.span])) hh.continuousOn
  exact ⟨y,hy,he⟩

theorem mean_max (hj : j ∈ Icc O.lo O.hi) (hm : O.highest (O.benchMean j c) y₀) (t : ℝ) :
    O.meanGrade j c t ≤ O.benchMean j c y₀ := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · obtain ⟨y,hy,rfl⟩ := O.uniform_grade.onto ht
    exact hm.2 hy
  rw [mean_formula,meanGrade,meanGrade]
  refine c.incident_compare (arrival_cont hj _ _) (arrival_cont hj _ _) fun x _ => ?_
  have hy := O.arrival_mem j c x
  refine le_trans ?_ (green_range (O.uniform_grade.1.2.2 y₀) hy).1
  unfold green
  rcases le_total t 0 with h|h
  · exact sub_nonpos.mpr ((min_le_left _ _).trans (by nlinarith [hy.2]))
  have hi := le_of_not_ge fun hu => ht ⟨h,hu⟩
  exact sub_nonpos.mpr ((min_le_right _ _).trans (by nlinarith [hy.1]))

end Fusion.Geometry.Optic
