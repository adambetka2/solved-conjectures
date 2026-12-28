module

public import ControlledCurvature.Coefficient

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Finset

variable {q : ℕ}

private lemma moment_identity (p r : R q) :
    6 * (∑ i, (p i ^ 2 + r i ^ 2) ^ 2) =
      4 * (∑ i, p i ^ 4) + 4 * (∑ i, r i ^ 4) +
        (∑ i, (p i + r i) ^ 4) + ∑ i, (p i - r i) ^ 4 := by
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma moment_defect {p r : R q}
    (hp : ∑ i, p i ^ 2 = 1) (hr : ∑ i, r i ^ 2 = 1) :
    (∑ i, ((q:ℝ) * (p i ^ 2 + r i ^ 2) - 2)^2) =
      q * ((q:ℝ)*(∑ i, (p i ^ 2 + r i ^ 2)^2) - 4) := by
  calc
    _ = ∑ i, (((q:ℝ)^2 * (p i ^ 2 + r i ^ 2)^2) -
            4*q*(p i ^ 2 + r i ^ 2) + 4) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,hp,hr]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem fourth_moments {p r : R q} {c : ℝ} (hq : 0 < (q:ℝ))
    (hp : ∑ i, p i ^ 2 = 1) (hr : ∑ i, r i ^ 2 = 1)
    (hpr : ∑ i, p i * r i = 0)
    (h : ∀ s t : ℝ, (q:ℝ) * (∑ i, (s*p i+t*r i)^4) ≤
      c * (∑ i, (s*p i+t*r i)^2)^2) :
    3/2 ≤ c ∧ (c ≤ 3/2 →
      (∀ i, (q:ℝ)*(p i ^ 2+r i ^ 2) = 2) ∧ 2*(q:ℝ)*(∑ i, r i ^ 4) = 3) := by
  have ha (s t : ℝ) : ∑ i, (s*p i+t*r i)^2 = s^2+t^2 := by
    calc
      _ = ∑ i, (s^2*p i^2+t^2*r i^2+2*s*t*(p i*r i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by simp only [sum_add_distrib,← mul_sum,hp,hr,hpr]; ring
  have h₁ := h 1 0
  have h₂ := h 0 1
  have h₃ := h 1 1
  have h₄ := h 1 (-1)
  rw [ha] at h₁ h₂ h₃ h₄
  norm_num [← sub_eq_add_neg] at h₁ h₂ h₃ h₄
  have hdef := moment_defect hp hr
  have hn : 0 ≤ ∑ i, ((q:ℝ) * (p i ^ 2 + r i ^ 2) - 2)^2 :=
    sum_nonneg fun i _ => sq_nonneg _
  have hlow : 0 ≤ (q:ℝ)*(∑ i, (p i ^ 2 + r i ^ 2)^2) - 4 :=
    nonneg_of_mul_nonneg_right (hdef ▸ hn) hq
  have hi := congrArg (fun x : ℝ => (q:ℝ)*x) (moment_identity p r)
  constructor
  · linarith only [hi,hlow,h₁,h₂,h₃,h₄]
  intro hc
  constructor
  · have he : (q:ℝ)*(∑ i, (p i ^ 2 + r i ^ 2)^2) - 4 = 0 := by
      linarith only [hi,hlow,h₁,h₂,h₃,h₄,hc]
    rw [he,mul_zero] at hdef
    intro i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hdef i (mem_univ i)))
  linarith only [hi,hlow,h₁,h₂,h₃,h₄,hc]

end Gromov.Controlled
end
