module

public import Conway99.SeidelMass

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u v : V → ℤ} {a b k : ℤ}

local notation "S" => PrismRank.seidel G


lemma seidel_signed_ker (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) (s : ∑ i, x i = 7 * k) :
    ∃ u v, SeidelSplit G x u v (2 * k) k := by
  apply (seidel_split_iff (a := 2 * k) (b := k) h (by omega : ∑ i, x i = _)).mp
  rw [← residue_overlap_eq h] at p
  exact (le_of_lt (residue_ker_lt h)) (residue_merged_mem.mpr (residue_plus_three p.1))

lemma SeidelSplit.plus_ker (h : G.IsSRGWith 99 14 1 2) (p : SeidelSplit G x u v a b) :
    modSeven u ∈ LinearMap.ker (S).mulVecLin := by
  rw [seidel_kernel_iff]
  intro i
  rw [p.plus, (p.moments h).1]
  exact ⟨u i - a, by ring⟩

lemma SeidelSplit.minus_ker (h : G.IsSRGWith 99 14 1 2) (p : SeidelSplit G x u v a b) :
    modSeven v ∈ LinearMap.ker (S).mulVecLin := by
  rw [seidel_kernel_iff]
  intro i
  rw [p.minus, (p.moments h).2.1]
  exact ⟨-v i - b, by ring⟩

omit [DecidableEq V] in
lemma seidel_length_parity (x : V → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ x - ∑ i, x i := by
  rw [dotProduct, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [show x i * x i - x i = x i * (x i - 1) by ring]
  by_cases t : 2 ∣ x i
  · exact dvd_mul_of_dvd_left t _
  exact dvd_mul_of_dvd_right (by omega) _

theorem seidel_length_seven (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) (s : ∑ i, x i = 7) : 49 ≤ x ⬝ᵥ x := by
  obtain ⟨u, v, t⟩ := seidel_signed_ker (k := 1) h p (by omega)
  obtain ⟨hu, hv, d⟩ := t.moments h
  have lu := seidel_mass_le u
  have lv := seidel_mass_le v
  have mu := seidel_orthogonal p (t.plus_ker h)
  have mv := seidel_orthogonal p (t.minus_ker h)
  rw [t.diff, sub_dotProduct, dotProduct_comm v u] at mu
  rw [t.diff, sub_dotProduct] at mv
  have pu := seidel_length_parity u
  have pv := seidel_length_parity v
  have l := t.length
  omega

lemma seidel_length_short (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) (s : 0 < ∑ i, x i)
    (l : x ⬝ᵥ x ≤ 42) :
    x ⬝ᵥ x = 42 ∧ ∃ u v, SeidelSplit G x u v 4 2 ∧
      (∀ i, u i = 0 ∨ u i = 1) ∧ (∀ i, v i = 0 ∨ v i = 1) := by
  obtain ⟨k, sk⟩ := seidel_mass h p
  have lo : 2 ≤ k := by
    by_contra! r
    have := seidel_length_seven h p (by omega)
    omega
  have hi : k ≤ 5 := by
    by_contra! r
    have a := seidel_mass_le x
    have b := (seidel_binary_iff x).mp (by omega)
    have m : modSeven x ∈ LinearMap.ker (S).mulVecLin := by
      rw [← residue_overlap_eq h] at p
      exact (le_of_lt (residue_ker_lt h)) (residue_merged_mem.mpr (residue_plus_three p.1))
    have n := seidel_signed_mass (a := 1) (b := -3) h
      (fun i => by rw [abs_le]; have := b i; omega) m (by omega)
    omega
  obtain ⟨u, v, t⟩ := seidel_signed_ker h p sk
  obtain ⟨hu, hv, d⟩ := t.moments h
  have lu := seidel_mass_le u
  have lv := seidel_mass_le v
  have e := t.length
  have q : k = 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ 5 - k by omega)]
  subst k
  norm_num at hu hv d t
  exact ⟨by omega, u, v, t, (seidel_binary_iff u).mp (by omega), (seidel_binary_iff v).mp (by omega)⟩

theorem seidel_length (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) (s : (∑ i, x i) ≠ 0) : 42 ≤ x ⬝ᵥ x := by
  by_contra! q
  rcases s.lt_or_gt with a | a
  · have pn : modSeven (-x) ∈ LinearMap.range (S).mulVecLin := by
      rw [show modSeven (-x) = -modSeven x from funext fun _ => Int.cast_neg _]
      exact (LinearMap.range (S).mulVecLin).neg_mem p
    have sn : 0 < ∑ i, (-x) i := by simpa [sum_neg_distrib] using a
    have en : (-x) ⬝ᵥ (-x) = x ⬝ᵥ x := by rw [neg_dotProduct, dotProduct_neg, neg_neg]
    have := (seidel_length_short h pn sn (by omega)).1
    omega
  have := (seidel_length_short h p a q.le).1
  omega

theorem seidel_length_equality (h : G.IsSRGWith 99 14 1 2)
    (p : modSeven x ∈ LinearMap.range (S).mulVecLin) (s : 0 < ∑ i, x i)
    (l : x ⬝ᵥ x = 42) :
    ∃ u v, SeidelSplit G x u v 4 2 ∧
      (∀ i, u i = 0 ∨ u i = 1) ∧ ∀ i, v i = 0 ∨ v i = 1 :=
  (seidel_length_short h p s l.le).2

end Conway99.Correspondence
