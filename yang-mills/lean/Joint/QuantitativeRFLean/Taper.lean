import Patch
import Mix

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Baths
variable [Fintype I] [Fintype B] (A : Baths I H)

structure Taper (I B : Type*) [Fintype I] [Fintype B] where
  w : B → I → ℝ
  mask : B → I → ℝ
  M : ℝ
  V : ℝ
  L : ℝ
  positive : 0 < V
  covers : 0 < L
  linear : ∀ i, ∑ b, w b i = M
  quad : ∀ i, ∑ b, (w b i)^2 = V
  support : ∀ b i, w b i ≠ 0 → mask b i ≠ 0
  count : ∀ i, ∑ b, mask b i ≤ L

def Taper.loss (F : Taper I B) (i j : I) := F.V - ∑ b, F.w b i*F.w b j

theorem loss_sq (F : Taper I B) (i j : I) :
    F.loss i j = (∑ b, (F.w b i-F.w b j)^2)/2 := by
  simp_rw [sub_sq, mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,
    ← mul_sum,F.quad,Taper.loss]
  ring

theorem loss_symm (F : Taper I B) (i j : I) : F.loss i j = F.loss j i := by
  unfold Taper.loss
  simp_rw [mul_comm (F.w _ i)]

theorem taper_pair (F : Taper I B) {c : I → I → ℝ}
    (hc : A.Mix c) (hn : ∀ i j, 0 ≤ c i j) (hu : ∀ i j, c i j ≤ 1)
    (x : H) (i j : I) :
    (∑ b, F.w b i*F.w b j)*⟪A.Q i x,A.Q j x⟫ ≤ F.V*⟪A.Q i x,A.Q j x⟫ +
      c i j*F.loss i j*(‖A.Q i x‖^2+‖A.Q j x‖^2)/2 := by
  have hp : 0 ≤ F.loss i j := by rw [loss_sq]; positivity
  have hh := mul_le_mul_of_nonneg_left (A.pair_bound hc hn hu i j x) hp
  unfold Taper.loss at *
  linarith only [hh]

theorem taper_upper (F : Taper I B) {c : I → I → ℝ} (hc : A.Mix c)
    (hn : ∀ i j, 0 ≤ c i j) (hu : ∀ i j, c i j ≤ 1)
    (hs : ∀ i j, c i j = c j i)
    {D : ℝ} (hr : ∀ i, ∑ j, c i j*F.loss i j ≤ D) (x : H) :
    ∑ b, ‖A.localized F.w x b‖^2 ≤ F.V*‖A.gen x‖^2 + D*A.energy x := by
  let f := fun i j => (c i j*F.loss i j) * ‖A.Q i x‖^2
  have row : ∑ i, ∑ j, f i j ≤ D*A.energy x := by
    rw [energy,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have he (i j) : c i j*F.loss i j * (‖A.Q i x‖^2 + ‖A.Q j x‖^2)/2 =
      (f i j + f j i)/2 := by unfold f; rw [hs j i,loss_symm F j i,mul_add]
  rw [A.local_expand,A.square]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    A.taper_pair F hc hn hu x i j).trans ?_
  simp_rw [he,sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  linarith only [row]

theorem taper_gap [CompleteSpace H] (F : Taper I B) (center : A.Centered)
    {c : I → I → ℝ} (hc : A.Mix c) (hn : ∀ i j, 0 ≤ c i j)
    (hu : ∀ i j, c i j ≤ 1) (hs : ∀ i j, c i j = c j i)
    {g D γ : ℝ} (hg : 0 ≤ g) (ht : 0 < γ)
    (hr : ∀ i, ∑ j, c i j*F.loss i j ≤ D)
    (loc : A.PatchGap F.mask g) (budget : F.L*(F.V*γ+D) ≤ g*F.M^2) :
    A.Gap γ := by
  apply A.coerce center ht
  intro x
  have he : 0 ≤ A.energy x := sum_nonneg fun _ _ => sq_nonneg _
  have low := A.local_lower hg F.covers F.linear
    (A.repair_of_local loc F.support F.count) x
  have up := A.taper_upper F hc hn hu hs hr x
  apply le_of_mul_le_mul_left _ (mul_pos F.covers F.positive)
  linarith only [low,mul_le_mul_of_nonneg_left up F.covers.le,
    mul_le_mul_of_nonneg_right budget he]

end Baths
end QRF

#print axioms QRF.Baths.loss_sq
#print axioms QRF.Baths.loss_symm
#print axioms QRF.Baths.taper_pair
#print axioms QRF.Baths.taper_upper
#print axioms QRF.Baths.taper_gap
