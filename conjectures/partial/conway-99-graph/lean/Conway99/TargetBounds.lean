module

public import Conway99.SupportMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {S H : Finset V}

lemma large_degree (h : G.IsSRGWith 99 14 1 2) (sub : H ⊆ S)
    (dense : ∀ i ∈ H, 12 ≤ hit G S i) :
    28 * (H.card : ℤ) ≤ 2 * S.card ^ 2 - 212 * S.card + 6336 := by
  have B (x : V) :
      28 * mark H x ≤ (hit G S x - 8)^2 + mark S x * hit G S x := by
    by_cases e : x ∈ H
    · simp only [mark,ite_eq_left e,ite_eq_left (sub e),one_mul]
      nlinarith [dense x e]
    rw [mark_zero H e]
    have a : 0 ≤ mark S x := by unfold mark; split <;> norm_num
    nlinarith [sq_nonneg (hit G S x - 8),hit_nonneg (G := G) S x]
  have z := sum_le_sum (s := univ) (fun x _ => B x)
  simp_rw [show ∀ x, (hit G S x - 8)^2 =
    hit G S x * hit G S x - 16 * hit G S x + 64 by intro; ring] at z
  rw [← mul_sum,mark_sum,sum_add_distrib,sum_mark,sum_add_distrib,
    sum_sub_distrib,moment h,inter_self,← mul_sum,total h,sum_const,card_univ,h.card] at z
  unfold mass at z
  norm_num at z
  linarith

lemma target_moment (h : G.IsSRGWith 99 14 1 2)
    (dense : ∀ i ∈ H, 12 ≤ hit G S i) (a : ℤ) (ha : 1 ≤ a) :
    (24*a - 22) * H.card - 2 * H.card ^ 2 ≤ a * (a-1) * S.card := by
  have d : 12 * (H.card : ℤ) ≤ mass G S H := by
    rw [mass_symm]
    simpa [mass,mul_comm] using sum_le_sum (s := H) (f := fun _ => (12:ℤ)) dense
  have B (x : V) : 2*(a-1)*(mark S x * hit G H x) + hit G H x - hit G H x * hit G H x ≤
      a*(a-1) * mark S x := by
    unfold mark
    split
    · rcases le_or_gt (hit G H x) (a-1) with t|t <;> nlinarith
    · rcases le_or_gt (hit G H x) 0 with t|t <;> nlinarith
  have z := sum_le_sum (s := univ) (fun x _ => B x)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_mark,total h,moment h,inter_self,
    ← mul_sum,mark_sum] at z
  change 2*(a-1)*mass G S H + _ - _ ≤ _ at z
  nlinarith [mass_nonneg (G := G) H H,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr ha)]

lemma target_quadratic (h : G.IsSRGWith 99 14 1 2) (hp : 0 < (H.card : ℤ))
    (dense : ∀ i ∈ H, 12 ≤ hit G S i) :
    72 * (H.card : ℤ) ≤ S.card * (H.card + (6 : ℤ)) := by
  have d : 12 * (H.card : ℤ) ≤ mass G S H := by
    rw [mass_symm]
    simpa [mass,mul_comm] using sum_le_sum (s := H) (f := fun _ => (12:ℤ)) dense
  have u := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) (hit G H)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  have t : ∑ x ∈ S, hit G H x ^ 2 ≤ 12 * (H.card : ℤ) + 2 * H.card * H.card := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sq_nonneg _)) ?_
    simp only [sq,moment h,inter_self]
    linarith [mass_nonneg (G := G) H H]
  have d2 : (12*(H.card : ℤ))^2 ≤
      S.card * (12 * (H.card : ℤ) + 2 * H.card * H.card) :=
    le_trans (pow_le_pow_left₀ (by positivity) d 2)
      (le_trans u (mul_le_mul_of_nonneg_left t (by positivity)))
  apply le_of_mul_le_mul_right _ hp
  linarith

end Conway99.Transport
