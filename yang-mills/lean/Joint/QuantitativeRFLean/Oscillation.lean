import HeatBath
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Baths
open Filter Topology
variable [Fintype I] (A : Baths I H)

def total (x : H) := ∑ i, A.P i x

theorem reversible (x y : H) : ⟪A.total x,y⟫ = ⟪x,A.total y⟫ := by
  unfold total
  rw [sum_inner,inner_sum]
  simp_rw [A.move]

theorem total_energy (x : H) :
    ⟪x,A.total x⟫ = (Fintype.card I : ℝ)*‖x‖^2 - A.energy x := by
  rw [total,inner_sum,energy]
  simp_rw [P,inner_sub_right,A.test,real_inner_self_eq_norm_sq,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem increase {x : H} {r : ℝ} (_hr : 0 ≤ r)
    (h : r*‖x‖ ≤ ‖A.total x‖) : r*‖A.total x‖ ≤ ‖A.total (A.total x)‖ := by
  by_cases hx : x = 0
  · subst x
    simp [total,P]
  have hh := real_inner_le_norm x (A.total (A.total x))
  rw [← A.reversible,real_inner_self_eq_norm_sq] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith only [hh,mul_le_mul_of_nonneg_right h (norm_nonneg (A.total x)),
    show 0 ≤ r*‖x‖ by positivity]

theorem contraction {x : H} {R K : ℝ} (hr : 0 ≤ R)
    (h : ∀ n : ℕ, ‖A.total^[n] x‖ ≤ R^n*K) :
    ‖A.total x‖ ≤ R*‖x‖ := by
  by_contra! hbad
  have hx : 0 < ‖x‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    subst x
    simp [total,P] at hbad
  let r := ‖A.total x‖/‖x‖
  have hlt : R < r := (lt_div_iff₀ hx).mpr hbad
  have hp := hr.trans_lt hlt
  have grow (n : ℕ) : r^n*‖x‖ ≤ ‖A.total^[n] x‖ ∧
      r*‖A.total^[n] x‖ ≤ ‖A.total (A.total^[n] x)‖ := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply,pow_zero,one_mul]
      exact ⟨le_rfl, (div_mul_cancel₀ _ hx.ne').le⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 hp.le).trans ih.2, A.increase hp.le ih.2⟩
  have lim : Tendsto (fun n : ℕ => (R/r)^n*K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr hp.le) ((div_lt_one hp).mpr hlt)).mul_const K
  have hl : ‖x‖ ≤ (0:ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds lim
    (Eventually.of_forall fun n => by
      change ‖x‖ ≤ (R/r)^n*K
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp n),mul_comm ‖x‖]
      exact (grow n).1.trans (h n))
  exact hx.not_ge hl

theorem dense_gap {γ : ℝ} (hr : 0 ≤ (Fintype.card I : ℝ)-γ)
    (D : Set H) (dense : Dense D)
    (hf : ∀ x ∈ D, ∃ K : ℝ, ∀ n : ℕ, ‖A.total^[n] x‖ ≤
      ((Fintype.card I : ℝ)-γ)^n*K) : A.Gap γ := by
  have closed : IsClosed {x | γ*‖x‖^2 ≤ A.energy x} := by
    have hc (i) : Continuous (A.Q i) := by
      exact ((A.Q i).mkContinuous 1 (fun x => by
        simpa only [one_mul] using (A.contract i x).2)).continuous
    exact isClosed_le (by fun_prop) (by unfold energy; fun_prop)
  have he : D ⊆ {x | γ*‖x‖^2 ≤ A.energy x} := by
    intro x h
    obtain ⟨K,hK⟩ := hf x h
    have hh := (real_inner_le_norm x (A.total x)).trans
      (mul_le_mul_of_nonneg_left (A.contraction hr hK) (norm_nonneg _))
    rw [A.total_energy] at hh
    change γ*‖x‖^2 ≤ _
    linarith only [hh]
  exact fun x => closure_minimal he closed (dense x)

theorem oscillation_gap {C : Type*} (D : Set H) (dense : Dense D)
    (osc : C → H → ℝ) (w : C → ℝ) {γ K : ℝ}
    (hr : 0 ≤ (Fintype.card I : ℝ)-γ)
    (finite : ∀ x ∈ D, ∃ r : ℝ, 0 ≤ r ∧ ∀ j, osc j x ≤ r*w j)
    (control : ∀ x ∈ D, ∀ r : ℝ, 0 ≤ r → (∀ j, osc j x ≤ r*w j) → ‖x‖ ≤ K*r)
    (stable : ∀ x ∈ D, A.total x ∈ D)
    (step : ∀ x ∈ D, ∀ r : ℝ, 0 ≤ r → (∀ j, osc j x ≤ r*w j) →
      ∀ j, osc j (A.total x) ≤ ((Fintype.card I : ℝ)-γ)*r*w j) :
    A.Gap γ := by
  apply A.dense_gap hr D dense
  intro x hx
  obtain ⟨r,hp,h⟩ := finite x hx
  let R := (Fintype.card I : ℝ)-γ
  have it (n : ℕ) : A.total^[n] x ∈ D ∧
      ∀ j, osc j (A.total^[n] x) ≤ (R^n*r)*w j := by
    induction n with
    | zero => simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using And.intro hx h
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact ⟨stable _ ih.1,step _ ih.1 _ (mul_nonneg (pow_nonneg hr _) hp) ih.2⟩
  refine ⟨K*r,fun n => ?_⟩
  have hh := control _ (it n).1 _ (mul_nonneg (pow_nonneg hr _) hp) (it n).2
  linarith only [hh]

end Baths
end QRF

#print axioms QRF.Baths.reversible
#print axioms QRF.Baths.total_energy
#print axioms QRF.Baths.increase
#print axioms QRF.Baths.contraction
#print axioms QRF.Baths.dense_gap
#print axioms QRF.Baths.oscillation_gap
