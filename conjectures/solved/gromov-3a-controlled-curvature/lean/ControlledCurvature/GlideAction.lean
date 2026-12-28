module

public import ControlledCurvature.ContactMetric
public import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

abbrev Index := Fin 5 → ℤ

def parity (a : ℤ) : ℤ := if Even a then 1 else -1

def sign (n : Index) : ℝ := parity (n 0)

def motion (n : Index) (x : Space) : Space :=
  ![x 0+n 0, x 1+n 1,sign n*x 2+n 2,sign n*x 3+n 3,
    sign n*x 4+n 4-(n 2:ℝ)*x 0-(n 3:ℝ)*x 1]

def combine (m n : Index) : Index :=
  ![n 0+m 0,n 1+m 1,parity (m 0)*n 2+m 2,parity (m 0)*n 3+m 3,
    parity (m 0)*n 4+m 4-m 2*n 0-m 3*n 1]

def reverseIndex (n : Index) : Index :=
  ![-n 0,-n 1,-parity (n 0)*n 2,-parity (n 0)*n 3,
    -parity (n 0)*(n 4+n 2*n 0+n 3*n 1)]

lemma parity_neg (a : ℤ) : parity (-a) = parity a := by simp [parity]

lemma parity_sum (a b : ℤ) : parity (a+b) = parity b * parity a := by
  unfold parity
  simp only [Int.even_iff]
  split_ifs <;> first | rfl | omega

lemma sign_cases (n : Index) : sign n = 1 ∨ sign n = -1 := by
  unfold sign parity
  split <;> simp

lemma sign_sq (n : Index) : sign n * sign n = 1 := by
  rcases sign_cases n with h|h <;> rw [h] <;> norm_num

lemma sign_reverse (n : Index) : sign (reverseIndex n) = sign n := by
  simp [sign,reverseIndex,parity_neg]

theorem motion_zero (x : Space) : motion 0 x = x := by
  funext i
  fin_cases i <;> simp [motion,sign,parity]

theorem motion_comp (m n : Index) (x : Space) :
    motion m (motion n x) = motion (combine m n) x := by
  funext i
  fin_cases i <;> simp [motion,sign,combine,parity_sum] <;> ring

lemma combine_left (n : Index) : combine (reverseIndex n) n = 0 := by
  funext i
  fin_cases i <;> simp [combine,reverseIndex,parity_neg]; ring

lemma combine_right (n : Index) : combine n (reverseIndex n) = 0 := by
  have he : parity (n 0) = 1 ∨ parity (n 0) = -1 := by unfold parity; split <;> simp
  funext i
  rcases he with h|h <;> fin_cases i <;> simp [combine,reverseIndex,h] <;> ring

theorem motion_left (n : Index) (x : Space) : motion (reverseIndex n) (motion n x) = x := by
  rw [motion_comp,combine_left,motion_zero]

theorem motion_right (n : Index) (x : Space) : motion n (motion (reverseIndex n) x) = x := by
  rw [motion_comp,combine_right,motion_zero]

def slideLinear (n : Index) : Space →ₗ[ℝ] Space where
  toFun v := ![v 0,v 1,sign n*v 2,sign n*v 3,sign n*v 4-(n 2:ℝ)*v 0-(n 3:ℝ)*v 1]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' t v := by funext i; fin_cases i <;> simp <;> ring

def slide (n : Index) := (slideLinear n).toContinuousLinearMap

lemma slide_eval (n : Index) (v : Space) :
    slide n v = ![v 0,v 1,sign n*v 2,sign n*v 3,sign n*v 4-(n 2:ℝ)*v 0-(n 3:ℝ)*v 1] := rfl

lemma motion_affine (n : Index) : motion n = fun x => slide n x + motion n 0 := by
  funext x i
  fin_cases i <;> simp [motion,slide_eval]; ring

theorem motion_deriv (n : Index) (x : Space) : HasFDerivAt (motion n) (slide n) x := by
  rw [motion_affine n]
  exact ((slide n).hasFDerivAt).add_const _

lemma motion_smooth (n : Index) : ContDiff ℝ ∞ (motion n) := by
  rw [motion_affine n]
  exact (slide n).contDiff.add contDiff_const

def glide (n : Index) : Homeomorph Space Space where
  toFun := motion n
  invFun := motion (reverseIndex n)
  left_inv := motion_left n
  right_inv := motion_right n
  continuous_toFun := (motion_smooth _).continuous
  continuous_invFun := (motion_smooth _).continuous

lemma slide_left (n : Index) (u : Space) : slide (reverseIndex n) (slide n u) = u := by
  have hh := (motion_deriv (reverseIndex n) (motion n 0)).comp 0 (motion_deriv n 0)
  rw [show motion (reverseIndex n) ∘ motion n = id from funext (motion_left n)] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_id 0)) u

lemma slide_injective (n : Index) : Function.Injective (slide n) :=
  Function.LeftInverse.injective (slide_left n)

end Obstruction

end Gromov.Controlled
end
