module

public import ControlledCurvature.CliffordPlanes
public import ControlledCurvature.FourCircles
public import ControlledCurvature.TorusBound

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

theorem four_bound_iff {C : ℝ} : CliffordBound 2 4 C ↔ Real.sqrt (3/2) < C := by
  refine ⟨fun h => ?_,four_circles⟩
  have hh := clifford_lower (by decide) h
  have hn : baseline 2 ≠ C := by
    intro he
    rw [← he] at h
    exact four_unattained h
  have hr := lt_of_le_of_ne hh hn
  norm_num [baseline] at hr ⊢
  exact hr

theorem separation {C : ℝ} (h : Real.sqrt (3/2) < C) (h' : C < Real.sqrt 2) :
    CliffordBound 2 4 C ∧ ¬ Case3A 2 4 C :=
  ⟨four_circles h,fun hc => h'.not_ge (case_lower hc)⟩

theorem no_same_bound : ¬ SameBound := by
  intro h
  have he : Real.sqrt (3/2) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨C,hl,hr⟩ := exists_between he
  obtain ⟨ht,hn⟩ := separation hl hr
  apply hn
  apply h 2 4 (by decide) (by decide) (by decide) C _ ht
  norm_num [baseline] at hl ⊢
  exact hl.le

theorem no_sharp_transfer : CliffordLimit 2 4 (baseline 2) ∧ ¬ Case3A 2 4 (baseline 2) := by
  refine ⟨four_circle_limit,fun hc => ?_⟩
  have h := case_lower hc
  have he : Real.sqrt (3/2) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num [baseline] at h he
  exact he.not_ge h

theorem no_small_error {Δ : ℕ → ℕ → ℝ}
    (h : Δ 2 4 < Real.sqrt 2 - Real.sqrt (3/2)) : ¬ Conjecture3A Δ :=
  fun hc => h.not_ge (error_lower hc)

theorem no_joint_statement : ¬ JointStatement := by
  rintro ⟨Δ,h,_⟩
  exact no_section_two_a Δ h

theorem no_universal_transfer {Δ : ℕ → ℕ → ℝ} (h : LimitingTwoA Δ) :
    ∃ Δ' : ℕ → ℕ → ℝ, LimitingTwoA Δ' ∧ ¬ Conjecture3A Δ' ∧
      ∀ m q : ℕ, (m,q) ≠ (2,4) → Δ' m q = Δ m q := by
  let Δ' (m q : ℕ) := if (m,q) = (2,4) then 0 else Δ m q
  refine ⟨Δ',⟨⟨?_,?_⟩,?_⟩,?_,fun m q hne => ite_eq_right hne⟩
  · obtain ⟨B,hB⟩ := h.1.1
    refine ⟨B,fun m q hm hq => ?_⟩
    have hb := hB m q hm hq
    unfold Δ'
    split
    · simpa using (abs_nonneg _).trans hb
    exact hb
  · intro m q hq
    unfold Δ'
    split
    · rfl
    exact h.1.2 m q hq
  · intro m q hm hq
    by_cases he : (m,q) = (2,4)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp only [Δ',ite_true,add_zero]
      exact four_circle_limit
    rw [show Δ' m q = Δ m q from ite_eq_right he]
    exact h.2 m q hm hq
  intro hc
  apply no_sharp_transfer.2
  simpa [Δ'] using hc 2 4 (by decide)

end Gromov.Controlled
end
