module

public import ControlledCurvature.Statement
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

def quadratic (a b c s t : ℝ) : ℝ := s^2*a + 2*s*t*b + t^2*c

private lemma strict_det {a b c : ℝ}
    (h : ∀ s t : ℝ, 0 < s^2+t^2 → 0 < quadratic a b c s t) :
    0 < a*c - b^2 := by
  have ha : 0 < a := by simpa [quadratic] using h 1 0 (by norm_num)
  have he := h (-b) a (by positivity)
  have hp : 0 < a * (a*c-b^2) := by
    convert he using 1
    unfold quadratic
    ring
  exact pos_of_mul_pos_right hp ha.le

private lemma weak_det {a b c : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ quadratic a b c s t) :
    0 ≤ a*c - b^2 := by
  have ha : 0 ≤ a := by simpa [quadratic] using h 1 0
  rcases ha.eq_or_lt with he | hp
  · subst a
    have H := h (-(c+1)/(2*b)) 1
    by_cases hz : b = 0
    · simp [hz]
    have hn : quadratic 0 b c (-(c+1)/(2*b)) 1 = -1 := by
      unfold quadratic
      field_simp
      ring
    linarith
  have hh : 0 ≤ a * (a*c-b^2) := by
    convert h (-b) a using 1
    unfold quadratic
    ring
  exact nonneg_of_mul_nonneg_right hh hp

theorem shape_bound {a b c d e f L : ℝ}
    (hG : a*c + d*f = b*b + e*e)
    (hR : ∀ s t, s^2+t^2 ≤ quadratic a b c s t)
    (hK : ∀ s t, quadratic a b c s t ^ 2 + quadratic d e f s t ^ 2 ≤ L * (s^2+t^2)^2) :
    2 ≤ L := by
  by_contra! hL
  have ha : 1 ≤ a := by simpa [quadratic] using hR 1 0
  have hc : 1 ≤ c := by simpa [quadratic] using hR 0 1
  have hdet : 0 ≤ (a-1)*(c-1) - b^2 := by
    apply weak_det
    intro s t
    unfold quadratic at *
    linarith [hR s t]
  have hT (s t : ℝ) (hp : 0 < s^2+t^2) :
      -(s^2+t^2) < quadratic d e f s t ∧ quadratic d e f s t < s^2+t^2 := by
    have hr := hR s t
    have ht : quadratic d e f s t ^ 2 < (s^2+t^2)^2 := by
      linarith [hK s t, mul_lt_mul_of_pos_right hL (sq_pos_of_pos hp),
        pow_le_pow_left₀ hp.le hr 2]
    exact abs_lt.mp ((sq_lt_sq.mp ht).trans_eq (abs_of_pos hp))
  have hm : 0 < (1-d)*(1-f) - (-e)^2 := by
    apply strict_det
    intro s t hp
    have h := (hT s t hp).2
    unfold quadratic at *
    linarith
  have hp : 0 < (1+d)*(1+f) - e^2 := by
    apply strict_det
    intro s t ht
    have h := (hT s t ht).1
    unfold quadratic at *
    linarith
  linarith

theorem normal_frame {u v n : Eucl 4}
    (hu : ⟪u,u⟫_ℝ = 1) (hv : ⟪v,v⟫_ℝ = 1) (hn : ⟪n,n⟫_ℝ = 1)
    (huv : ⟪u,v⟫_ℝ = 0) (hnu : ⟪n,u⟫_ℝ = 0) (hnv : ⟪n,v⟫_ℝ = 0) :
    ∃ t : Eucl 4, ∀ A B : Eucl 4, ⟪A,u⟫_ℝ = 0 → ⟪A,v⟫_ℝ = 0 →
      ⟪A,B⟫_ℝ = ⟪n,A⟫_ℝ * ⟪n,B⟫_ℝ + ⟪t,A⟫_ℝ * ⟪t,B⟫_ℝ := by
  let V : Fin 4 → Eucl 4 := ![u,v,n,0]
  let S : Set (Fin 4) := {i | i ≠ 3}
  have h : Orthonormal ℝ (S.domRestrict V) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    have hvu := (real_inner_comm u v).trans huv
    have hun := (real_inner_comm n u).trans hnu
    have hvn := (real_inner_comm n v).trans hnv
    change i ≠ 3 at hi
    change j ≠ 3 at hj
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    fin_cases i <;> fin_cases j <;> simp_all [V]
  obtain ⟨b,hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have h₀ : b 0 = u := hb 0 (by decide : (0 : Fin 4) ≠ 3)
  have h₁ : b 1 = v := hb 1 (by decide : (1 : Fin 4) ≠ 3)
  have h₂ : b 2 = n := hb 2 (by decide : (2 : Fin 4) ≠ 3)
  refine ⟨b 3,fun A B ha hb' => ?_⟩
  have he := b.sum_inner_mul_inner A B
  rw [Fin.sum_univ_four,h₀,h₁,h₂,ha,hb',real_inner_comm n A,real_inner_comm (b 3) A] at he
  simpa using he.symm

end Gromov.Controlled
end
