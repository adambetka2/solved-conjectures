import Visible
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Baths (I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  Q : I → H →ₗ[ℝ] H
  idem : ∀ i x, Q i (Q i x) = Q i x
  adj : ∀ i x y, ⟪Q i x,y⟫ = ⟪x,Q i y⟫

namespace Baths
variable (A : Baths I H)

def P (i : I) (x : H) := x - A.Q i x

theorem form (i : I) (x y : H) : ⟪A.Q i x,A.Q i y⟫ = ⟪x,A.Q i y⟫ := by
  rw [A.adj,A.idem]

theorem test (i : I) (x : H) : ⟪x,A.Q i x⟫ = ‖A.Q i x‖^2 := by
  rw [← A.form,real_inner_self_eq_norm_sq]

theorem split (i : I) (x : H) : ‖A.P i x‖^2 + ‖A.Q i x‖^2 = ‖x‖^2 := by
  rw [P,norm_sub_sq_real,A.test]
  ring

theorem contract (i : I) (x : H) : ‖A.P i x‖ ≤ ‖x‖ ∧ ‖A.Q i x‖ ≤ ‖x‖ := by
  constructor <;> nlinarith [A.split i x, norm_nonneg x, sq_nonneg ‖A.Q i x‖,
    sq_nonneg ‖A.P i x‖]

theorem reset (i : I) (x : H) : A.Q i (A.P i x) = 0 := by
  rw [P,map_sub,A.idem,sub_self]

theorem move (i : I) (x y : H) : ⟪A.P i x,y⟫ = ⟪x,A.P i y⟫ := by
  rw [P,P,inner_sub_left,inner_sub_right,A.adj]

def Independent (i j : I) := ∀ x, A.Q i (A.Q j x) = A.Q j (A.Q i x)

theorem compatible {i j : I} (h : A.Independent i j) (x : H) :
    0 ≤ ⟪A.Q i x,A.Q j x⟫ := by
  rw [A.adj,h x,← A.adj,← A.form i,h x,real_inner_comm,A.test]
  exact sq_nonneg _

theorem stable {i j : I} (h : A.Independent i j) (x : H) :
    ‖A.Q i (A.P j x)‖ ≤ ‖A.Q i x‖ := by
  rw [P,map_sub,h x]
  exact (A.contract j _).1

variable [Fintype I]

def gen : H →ₗ[ℝ] H := ∑ i, A.Q i

def energy (x : H) := ∑ i, ‖A.Q i x‖^2

theorem apply (x : H) : A.gen x = ∑ i, A.Q i x := by
  simp [gen,LinearMap.sum_apply]

theorem gen_form (x y : H) : ⟪x,A.gen y⟫ = ∑ i, ⟪A.Q i x,A.Q i y⟫ := by
  rw [A.apply,inner_sum]
  simp_rw [A.form]

theorem energy_eq (x : H) : ⟪x,A.gen x⟫ = A.energy x := by
  rw [gen_form]
  simp [energy]

theorem square (x : H) : ‖A.gen x‖^2 = ∑ i, ∑ j, ⟪A.Q i x,A.Q j x⟫ := by
  rw [← real_inner_self_eq_norm_sq,A.apply,sum_inner]
  simp_rw [inner_sum]

def Centered := ∀ x, (∀ i, A.Q i x = 0) → x = 0

def Gap (g : ℝ) := ∀ x, g * ‖x‖^2 ≤ A.energy x

theorem zero_energy (hc : A.Centered) {x : H} (hx : A.energy x = 0) :
    x = 0 := by
  apply hc
  intro i
  have hh : ‖A.Q i x‖^2 ≤ A.energy x :=
    single_le_sum (f := fun j => ‖A.Q j x‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  apply norm_eq_zero.mp
  nlinarith

theorem full_range [CompleteSpace H] (hc : A.Centered) :
    (LinearMap.range A.gen).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  have hb : (LinearMap.range A.gen)ᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have he := (Submodule.mem_orthogonal _ _).mp hx (A.gen x) ⟨x,rfl⟩
    rw [real_inner_comm,A.energy_eq] at he
    exact A.zero_energy hc he
  simp [hb]

theorem coerce [CompleteSpace H] (hc : A.Centered) {g : ℝ} (hg : 0 < g)
    (bound : ∀ y, g*A.energy y ≤ ‖A.gen y‖^2) : A.Gap g := by
  intro x
  have hclosed : IsClosed {z : H | 2*g*⟪x,z⟫ ≤ A.energy x + g*‖z‖^2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have he : (LinearMap.range A.gen : Set H) ⊆
      {z : H | 2*g*⟪x,z⟫ ≤ A.energy x + g*‖z‖^2} := by
    rintro z ⟨y,rfl⟩
    have h1 : 0 ≤ ∑ i, ‖A.Q i x - g • A.Q i y‖^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right] at h1
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h1
    change 2*g*⟪x,A.gen y⟫ ≤ _
    rw [A.gen_form]
    unfold energy at *
    linarith only [h1,mul_le_mul_of_nonneg_left (bound y) hg.le]
  have hd : x ∈ closure (LinearMap.range A.gen : Set H) := by
    change x ∈ (LinearMap.range A.gen).topologicalClosure
    rw [A.full_range hc]
    trivial
  have hz : 2*g*⟪x,x⟫ ≤ A.energy x + g*‖x‖^2 := closure_minimal he hclosed hd
  rw [real_inner_self_eq_norm_sq] at hz
  linarith only [hz]

end Baths
end QRF

#print axioms QRF.Baths.form
#print axioms QRF.Baths.test
#print axioms QRF.Baths.split
#print axioms QRF.Baths.contract
#print axioms QRF.Baths.reset
#print axioms QRF.Baths.move
#print axioms QRF.Baths.compatible
#print axioms QRF.Baths.stable
#print axioms QRF.Baths.apply
#print axioms QRF.Baths.gen_form
#print axioms QRF.Baths.energy_eq
#print axioms QRF.Baths.square
#print axioms QRF.Baths.zero_energy
#print axioms QRF.Baths.full_range
#print axioms QRF.Baths.coerce
