module

public import Fusion.Transport.ContactMarks

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Flux

open Set

variable {S : Cell} {r M : ℝ} {μ ν : Measure (Segment r)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : Segment r → ℝ}

theorem distance_nonneg (F G : Flux S) : 0 ≤ F.distance G :=
  add_nonneg (add_nonneg (add_nonneg tvDist_nonneg tvDist_nonneg) tvDist_nonneg) tvDist_nonneg

theorem distance_comm (F G : Flux S) : F.distance G = G.distance F := by
  unfold distance
  congr 1
  · congr 1
    · congr 1 <;> exact tvDist_comm _ _
    exact tvDist_comm _ _
  exact tvDist_comm _ _

@[simp] theorem distance_self (F : Flux S) : F.distance F = 0 := by
  simp [distance]

theorem distance_triangle (F G H : Flux S) : F.distance H ≤ F.distance G+G.distance H := by
  unfold distance
  refine le_trans (add_le_add (add_le_add (add_le_add
    (tvDist_triangle _ (G.plus : Measure (Segment S.Q)) _)
    (tvDist_triangle _ (G.minus : Measure (Segment S.Q)) _))
    (tvDist_triangle _ (G.high : Measure (Segment S.R)) _))
    (tvDist_triangle _ (G.low : Measure (Segment S.R)) _)) ?_
  exact le_of_eq (by ring)

theorem read_integrable (μ : Measure (Segment r)) [IsFiniteMeasure μ] (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ M) : Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hb x))

private theorem contact_order (h : μ ≤ ν) (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂μ)-∫ x, f x ∂ν| ≤ M*tvDist μ ν := by
  have hi := read_integrable μ hf hb
  have hj := read_integrable ν hf hb
  have hp := integral_mono_measure (f := fun x => M + f x) h
    (ae_of_all _ fun x => neg_le_iff_add_nonneg'.mp (abs_le.mp (hb x)).1)
    ((integrable_const M).add hj)
  have hn := integral_mono_measure (f := fun x => M - f x) h
    (ae_of_all _ fun x => sub_nonneg.mpr (abs_le.mp (hb x)).2)
    ((integrable_const M).sub hj)
  rw [integral_add (integrable_const _) hi,integral_add (integrable_const _) hj,
    integral_const,integral_const,smul_eq_mul,smul_eq_mul] at hp
  rw [integral_sub (integrable_const _) hi,integral_sub (integrable_const _) hj,
    integral_const,integral_const,smul_eq_mul,smul_eq_mul] at hn
  rw [tvDist_of_le h,abs_le]
  constructor <;> linarith

theorem contact_range (μ ν : Measure (Segment r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    |(∫ x, f x ∂μ)-∫ x, f x ∂ν| ≤ M*tvDist μ ν := by
  obtain ⟨E,h⟩ := exists_isHahnDecomposition μ ν
  have hl := contact_order h.le_on hf hb
  have hr := contact_order h.ge_on_compl hf hb
  rw [abs_sub_comm,tvDist_comm] at hr
  rw [← integral_add_compl h.measurableSet (read_integrable μ hf hb),
    ← integral_add_compl h.measurableSet (read_integrable ν hf hb),
    ← tvDist_restrict_add_compl h.measurableSet,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hl hr)

theorem aligned_all (F G : Flux S) : F.aligned G := by
  intro M f g h j _ hf hg hh hj h₁ h₂ h₃ h₄
  have hp := contact_range (F.plus : Measure (Segment S.Q)) G.plus hf h₁
  have hn := contact_range (F.minus : Measure (Segment S.Q)) G.minus hg h₂
  have hu := contact_range (F.high : Measure (Segment S.R)) G.high hh h₃
  have hl := contact_range (F.low : Measure (Segment S.R)) G.low hj h₄
  simp only [read,distance,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hp hn)) hu)) hl)

end Flux

end Fusion.Transport
