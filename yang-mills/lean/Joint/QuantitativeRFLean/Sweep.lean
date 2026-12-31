import HeatBath

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Baths
variable (A : Baths I H)

def Influence (c : I → I → ℝ) :=
  ∀ i j x, ‖A.Q i (A.P j x)‖ ≤ ‖A.Q i x‖ + c i j*‖A.Q j x‖

theorem influence_of_conflict (c : I → I → ℝ) (hn : ∀ i j, 0 ≤ c i j)
    (conflict : ∀ i j, ¬ A.Independent i j → 1 ≤ c i j) :
    A.Influence c := by
  intro i j x
  by_cases he : A.Independent i j
  · exact (A.stable he x).trans
      (le_add_of_nonneg_right (mul_nonneg (hn i j) (norm_nonneg _)))
  rw [P,map_sub]
  have h := mul_le_mul_of_nonneg_right (conflict i j he) (norm_nonneg (A.Q j x))
  rw [one_mul] at h
  exact (norm_sub_le _ _).trans (add_le_add_right ((A.contract i _).2.trans h) _)

variable [Fintype I]

theorem partial_sweep {c : I → I → ℝ} (hn : ∀ i j, 0 ≤ c i j)
    (hi : A.Influence c) (x y : H) (s : Finset I)
    (fix : ∀ i ∈ s, A.Q i y = 0) :
    ∃ (z : H) (t : I → ℝ),
      (∀ j, 0 ≤ t j) ∧ (∀ j ∉ s, t j = 0) ∧
      ‖z‖^2 + ∑ j, (t j)^2 = ‖x‖^2 ∧ ⟪z,y⟫ = ⟪x,y⟫ ∧
      (∀ i, ‖A.Q i z‖ ≤ ‖A.Q i x‖ + ∑ j, c i j*t j) ∧
      (∀ i ∈ s, ‖A.Q i z‖ ≤ ∑ j, c i j*t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,fun _ => 0,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨z,t,hpos,hzero,hen,hpair,hw,hs⟩ :=
      ih (fun i h => fix i (mem_insert_of_mem h))
    let u := fun j => t j + if k = j then ‖A.Q k z‖ else 0
    have hu (j) : 0 ≤ u j := add_nonneg (hpos j) (by split <;> simp)
    have hsum (i) : ∑ j, c i j*u j = (∑ j, c i j*t j) + c i k*‖A.Q k z‖ := by
      simp [u,mul_add,sum_add_distrib,mul_ite]
    have hsq (j) : (u j)^2 = (t j)^2 + if k = j then ‖A.Q k z‖^2 else 0 := by
      by_cases hj : k = j
      · subst j; simp [u,hzero k hk]
      · simp [u,hj]
    refine ⟨A.P k z,u,hu,?_,?_,?_,?_,?_⟩
    · intro j hj
      simp only [mem_insert,not_or] at hj
      simp [u,hzero j hj.2,Ne.symm hj.1]
    · simp_rw [hsq,sum_add_distrib]
      simp only [sum_ite_eq,mem_univ,ite_true]
      linarith only [hen,A.split k z]
    · rw [A.move, P,fix k (mem_insert_self _ _), sub_zero,hpair]
    · intro i
      rw [hsum]
      linarith only [hw i,hi i k z]
    · intro i hi'
      rcases mem_insert.mp hi' with he|hm
      · subst i
        rw [A.reset,norm_zero]
        exact sum_nonneg fun j _ => mul_nonneg (hn k j) (hu j)
      · rw [hsum]
        linarith only [hs i hm,hi i k z]

theorem weighted_sq (a t : I → ℝ) (hn : ∀ j, 0 ≤ a j) :
    (∑ j, a j*t j)^2 ≤ (∑ j, a j)*(∑ j, a j*(t j)^2) := by
  let f := fun i j => a i*(a j*(t j)^2)
  have he (i j) : a i*t i*(a j*t j) ≤ (f i j+f j i)/2 := by
    unfold f
    linarith only [mul_nonneg (mul_nonneg (hn i) (hn j)) (sq_nonneg (t i-t j))]
  rw [sq,sum_mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp_rw [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  unfold f
  simp_rw [← mul_sum,← sum_mul]
  linarith

theorem charge (c : I → I → ℝ) {d e : ℝ} (hd : 0 ≤ d)
    (hn : ∀ i j, 0 ≤ c i j) (row : ∀ i, ∑ j, c i j ≤ d)
    (col : ∀ j, ∑ i, c i j ≤ e) (t : I → ℝ) (z : H)
    (h : ∀ i, ‖A.Q i z‖ ≤ ∑ j, c i j*t j) :
    A.energy z ≤ d*e*(∑ j, (t j)^2) := by
  have he (i) : ‖A.Q i z‖^2 ≤ d*∑ j, c i j*(t j)^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans
      ((weighted_sq (c i) t (hn i)).trans
        (mul_le_mul_of_nonneg_right (row i)
          (sum_nonneg fun j _ => mul_nonneg (hn i j) (sq_nonneg _))))
  refine (sum_le_sum (s:=univ) fun i _ => he i).trans ?_
  rw [← mul_sum, mul_assoc d, sum_comm]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

theorem angle {c : I → I → ℝ} {d e γ : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (hg : 0 < γ) (gap : A.Gap γ) (hn : ∀ i j, 0 ≤ c i j)
    (inf : A.Influence c) (row : ∀ i, ∑ j, c i j ≤ d)
    (col : ∀ j, ∑ i, c i j ≤ e) (x y : H)
    (disjoint : ∀ i, A.Q i x = 0 ∨ A.Q i y = 0) :
    (γ+d*e)*⟪x,y⟫^2 ≤ d*e*‖x‖^2*‖y‖^2 := by
  classical
  let s := univ.filter (fun i => A.Q i y = 0)
  obtain ⟨z,t,_,_,hcost,hpair,hw,hs⟩ := A.partial_sweep hn inf x y s
    (fun _ h => (mem_filter.mp h).2)
  have hq (i) : ‖A.Q i z‖ ≤ ∑ j, c i j*t j := by
    by_cases h : i ∈ s
    · exact hs i h
    · have hxy := (disjoint i).resolve_right (fun hy => h (mem_filter.mpr ⟨mem_univ i,hy⟩))
      simpa only [hxy,norm_zero,zero_add] using hw i
  have hnz := (gap z).trans (A.charge c hd hn row col t z hq)
  have hz : (γ+d*e)*‖z‖^2 ≤ d*e*‖x‖^2 := by
    linarith only [hnz,congrArg (fun r => d*e*r) hcost]
  rw [← hpair,← sq_abs]
  have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z y) 2
  rw [mul_pow] at hcs
  rw [mul_assoc (d*e)]
  refine (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ γ+d*e)).trans ?_
  rw [← mul_assoc,← mul_assoc (d*e)]
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

end Baths
end QRF

#print axioms QRF.Baths.influence_of_conflict
#print axioms QRF.Baths.partial_sweep
#print axioms QRF.Baths.weighted_sq
#print axioms QRF.Baths.charge
#print axioms QRF.Baths.angle
