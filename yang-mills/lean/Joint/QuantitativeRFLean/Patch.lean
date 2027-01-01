import HeatBath

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
namespace QRF
variable {I B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Baths
variable [Fintype I] [Fintype B]
variable (A : Baths I H)

def localized (w : B → I → ℝ) (x : H) (b : B) : H := ∑ i, w b i • A.Q i x

def Repair (w : B → I → ℝ) (g L : ℝ) := ∀ x : H, ∃ z : B → H,
    (∀ b i, w b i ≠ 0 → A.Q i (z b) = A.Q i x) ∧
    g * ∑ b, ‖z b‖^2 ≤ L * A.energy x

def PatchGap (mask : B → I → ℝ) (g : ℝ) := ∀ (b : B) (x : H), ∃ z : H,
    (∀ i, mask b i ≠ 0 → A.Q i z = A.Q i x) ∧
    g*‖z‖^2 ≤ ∑ i, mask b i * ‖A.Q i x‖^2

theorem repair_of_local {w mask : B → I → ℝ} {g L : ℝ}
    (loc : A.PatchGap mask g)
    (support : ∀ b i, w b i ≠ 0 → mask b i ≠ 0)
    (cover : ∀ i, ∑ b, mask b i ≤ L) : A.Repair w g L := by
  intro x
  choose z hz hb using fun b => loc b x
  refine ⟨z, fun b i h => hz b i (support b i h), ?_⟩
  rw [mul_sum]
  refine (sum_le_sum fun b _ => hb b).trans ?_
  rw [sum_comm,energy,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (cover i) (sq_nonneg _)

theorem local_test {w : B → I → ℝ} {x : H} {z : B → H} {M : ℝ}
    (hw : ∀ i, ∑ b, w b i = M)
    (h : ∀ b i, w b i ≠ 0 → A.Q i (z b) = A.Q i x) :
    ∑ b, ⟪A.localized w x b,z b⟫ = M*A.energy x := by
  have he (b i) : ⟪w b i • A.Q i x,z b⟫ = w b i * ‖A.Q i x‖^2 := by
    rw [real_inner_smul_left,A.adj]
    by_cases h0 : w b i = 0
    · simp [h0]
    · rw [h b i h0,A.test]
  unfold localized energy
  simp_rw [sum_inner,he]
  rw [sum_comm,mul_sum]
  simp_rw [← sum_mul,hw]

theorem local_lower {w : B → I → ℝ} {g L M : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (hw : ∀ i, ∑ b, w b i = M) (rep : A.Repair w g L) (x : H) :
    g*M^2*A.energy x ≤ L * ∑ b, ‖A.localized w x b‖^2 := by
  obtain ⟨z,hz,hb⟩ := rep x
  have hh : 0 ≤ ∑ b, ‖L • A.localized w x b - (g*M) • z b‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hh
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,A.local_test hw hz] at hh
  apply le_of_mul_le_mul_left _ hL
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ g*M^2 by positivity)
  linarith only [hh,hc]

theorem local_expand (w : B → I → ℝ) (x : H) :
    ∑ b, ‖A.localized w x b‖^2 =
    ∑ i, ∑ j, (∑ b, w b i*w b j)*⟪A.Q i x,A.Q j x⟫ := by
  simp_rw [← real_inner_self_eq_norm_sq,localized,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [sum_mul]

omit [Fintype I] in
theorem local_pair {w : B → I → ℝ} {V : ℝ}
    (hV : ∀ i, ∑ b, (w b i)^2 = V)
    (h : I → I → ℝ) (hn : ∀ i j, 0 ≤ h i j)
    (hc : ∀ i j, ¬ A.Independent i j → V - ∑ b, w b i*w b j ≤ h i j)
    (x : H) (i j : I) :
    (∑ b, w b i*w b j)*⟪A.Q i x,A.Q j x⟫ ≤
      V*⟪A.Q i x,A.Q j x⟫ +
      h i j*(‖A.Q i x‖^2+‖A.Q j x‖^2)/2 := by
  have hv : ∑ b, w b i*w b j ≤ V := by
    have hh : 0 ≤ ∑ b, (w b i-w b j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp_rw [sub_sq, mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,
      ← mul_sum,hV] at hh
    linarith only [hh]
  rcases le_total 0 ⟪A.Q i x,A.Q j x⟫ with hp|hp
  · have := hn i j
    exact (mul_le_mul_of_nonneg_right hv hp).trans (le_add_of_nonneg_right (by positivity))
  · by_cases hi : A.Independent i j
    · have he := le_antisymm hp (A.compatible hi x)
      rw [he,mul_zero,mul_zero,zero_add]
      have := hn i j
      positivity
    have hh := sq_nonneg ‖A.Q i x + A.Q j x‖
    rw [norm_add_sq_real] at hh
    linarith only [mul_nonneg (hn i j) hh,
      mul_le_mul_of_nonneg_right (hc i j hi) (neg_nonneg.mpr hp)]

theorem local_upper {w : B → I → ℝ} {V D : ℝ}
    (hV : ∀ i, ∑ b, (w b i)^2 = V)
    (h : I → I → ℝ) (hn : ∀ i j, 0 ≤ h i j)
    (hs : ∀ i j, h i j = h j i)
    (hc : ∀ i j, ¬ A.Independent i j → V - ∑ b, w b i*w b j ≤ h i j)
    (hr : ∀ i, ∑ j, h i j ≤ D) (x : H) :
    ∑ b, ‖A.localized w x b‖^2 ≤ V*‖A.gen x‖^2 + D*A.energy x := by
  let f := fun i j => h i j * ‖A.Q i x‖^2
  have row : ∑ i, ∑ j, f i j ≤ D*A.energy x := by
    rw [energy,mul_sum]
    apply sum_le_sum
    intro i _
    unfold f
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have he (i j) : h i j * (‖A.Q i x‖^2 + ‖A.Q j x‖^2)/2 =
      (f i j + f j i)/2 := by unfold f; rw [hs j i,mul_add]
  rw [A.local_expand,A.square]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => A.local_pair hV h hn hc x i j).trans ?_
  simp_rw [he,sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  linarith only [row]

theorem patch_gap [CompleteSpace H] (center : A.Centered)
    {w mask : B → I → ℝ} {M V g L D γ : ℝ} (hL : 0 < L)
    (hg : 0 ≤ g) (hv : 0 < V) (ht : 0 < γ)
    (budget : L*(V*γ+D) ≤ g*M^2)
    (hw : ∀ i, ∑ b, w b i = M)
    (hV : ∀ i, ∑ b, (w b i)^2 = V)
    (h : I → I → ℝ) (hn : ∀ i j, 0 ≤ h i j)
    (hs : ∀ i j, h i j = h j i)
    (hc : ∀ i j, ¬ A.Independent i j → V - ∑ b, w b i*w b j ≤ h i j)
    (hr : ∀ i, ∑ j, h i j ≤ D)
    (loc : A.PatchGap mask g)
    (support : ∀ b i, w b i ≠ 0 → mask b i ≠ 0)
    (cover : ∀ i, ∑ b, mask b i ≤ L) : A.Gap γ := by
  apply A.coerce center ht
  intro x
  have he : 0 ≤ A.energy x := sum_nonneg fun _ _ => sq_nonneg _
  have low := A.local_lower hg hL hw (A.repair_of_local loc support cover) x
  have up := A.local_upper hV h hn hs hc hr x
  apply le_of_mul_le_mul_left _ (mul_pos hL hv)
  linarith only [low,mul_le_mul_of_nonneg_left up hL.le,
    mul_le_mul_of_nonneg_right budget he]

end Baths
end QRF

#print axioms QRF.Baths.repair_of_local
#print axioms QRF.Baths.local_test
#print axioms QRF.Baths.local_lower
#print axioms QRF.Baths.local_expand
#print axioms QRF.Baths.local_pair
#print axioms QRF.Baths.local_upper
#print axioms QRF.Baths.patch_gap
