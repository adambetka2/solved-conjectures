module

public import Frankl.MeetBounds
public import Frankl.RowNorms

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Matrix IncidenceAlgebra

theorem included_det (A : Matrix F F ℝ) (h : ∀ i j : F, ¬i ≤ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  rw [det_apply', sum_eq_single (1 : Equiv.Perm F)]
  · simp
  · intro σ _ hn
    obtain ⟨i, hi⟩ : ∃ i : F, ¬σ i ≤ i := by
      by_contra! hle
      have hh : ∃ i : F, (σ i).1.card < i.1.card := by
        by_contra! hge
        apply hn
        ext1 i
        exact Subtype.ext (eq_of_subset_of_card_le (hle i) (hge i))
      obtain ⟨i, hi⟩ := hh
      have hs := sum_lt_sum (s := univ) (f := fun i : F => (σ i).1.card)
        (g := fun i : F => i.1.card) (fun j _ => card_le_card (hle j)) ⟨i, mem_univ _, hi⟩
      exact hs.ne (Equiv.sum_comp σ fun j : F => j.1.card)
    rw [prod_eq_zero (f := fun j => A (σ j) j) (mem_univ i) (h _ _ hi), mul_zero]
  · simp

theorem covering_det (A : Matrix F F ℝ) (h : ∀ i j : F, ¬j ≤ i → A i j = 0) :
    A.det = ∏ i, A i i := by
  rw [← det_transpose]
  exact included_det Aᵀ (fun i j => h j i)

noncomputable def lowerSum (f : F → ℝ) (Y : F) : ℝ :=
  ∑ Z : F, f Z * mu ℝ Z Y

theorem recover_sum (f : F → ℝ) (Y : F) :
    (∑ T : F, if T ≤ Y then lowerSum f T else 0) = f Y := by
  unfold lowerSum
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  have hs (Z : F) : (∑ T : F, if T ≤ Y then f Z * mu ℝ Z T else 0) =
      f Z * (if Z = Y then 1 else 0) := by
    rw [← sum_Icc_mu_right (𝕜 := ℝ) Z Y, mul_sum]
    rw [← sum_filter]
    refine (sum_subset (show Icc Z Y ⊆ univ.filter (· ≤ Y) from ?_) ?_).symm
    · exact fun _ ht => mem_filter.mpr ⟨mem_univ _, (mem_Icc.mp ht).2⟩
    · intro T ht hn
      have hh : ¬ Z ≤ T := fun h => hn (mem_Icc.mpr ⟨h, (mem_filter.mp ht).2⟩)
      rw [apply_eq_zero_of_not_le hh, mul_zero]
  simp_rw [hs]
  simp

def meeting (hc : InfClosed (↑F : Set (Finset α))) (Y X : F) : F :=
  ⟨X.1 ∩ Y.1, hc X.2 Y.2⟩

theorem le_meeting (hc : InfClosed (↑F : Set (Finset α))) (T Y X : F) :
    T ≤ meeting hc Y X ↔ T ≤ X ∧ T ≤ Y := by
  change T.1 ⊆ X.1 ∩ Y.1 ↔ T.1 ⊆ X.1 ∧ T.1 ⊆ Y.1
  exact ⟨fun h => ⟨h.trans inter_subset_left, h.trans inter_subset_right⟩,
    fun h => subset_inter h.1 h.2⟩

noncomputable def meetMatrix (hc : InfClosed (↑F : Set (Finset α))) (f : F → F → ℝ) :
    Matrix F F ℝ := Matrix.of fun Y X => f Y (meeting hc Y X)

theorem meet_determinant (hc : InfClosed (↑F : Set (Finset α))) (f : F → F → ℝ) :
    (meetMatrix hc f).det = ∏ Y : F, lowerSum (f Y) Y := by
  let L : Matrix F F ℝ := Matrix.of fun Y Z => if Z ≤ Y then lowerSum (f Y) Z else 0
  let U : Matrix F F ℝ := Matrix.of fun Z X => if Z ≤ X then 1 else 0
  have he : meetMatrix hc f = L * U := by
    ext Y X
    change f Y (meeting hc Y X) = _
    rw [← recover_sum (f Y) (meeting hc Y X), Matrix.mul_apply]
    apply sum_congr rfl
    intro T _
    simp only [le_meeting, L, U, Matrix.of_apply]
    by_cases h : T ≤ X <;> simp [h]
  rw [he, det_mul, covering_det L (fun i j h => ite_eq_right h),
    included_det U (fun i j h => ite_eq_right h)]
  simp [L, U]

end Frankl
