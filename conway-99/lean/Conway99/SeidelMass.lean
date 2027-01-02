module

public import Conway99.SeidelSplit

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u v : V → ℤ} {a b k : ℤ}

local notation "S" => PrismRank.seidel G


omit [DecidableEq V] in
lemma SeidelSplit.length (p : SeidelSplit G x u v a b) :
    x ⬝ᵥ x = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
  rw [p.diff, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
  ring

omit [DecidableEq V] in
lemma SeidelSplit.signed (p : SeidelSplit G x u v a b) (t : ∀ i, |x i| ≤ 1) (i : V) :
    0 ≤ u i * v i := by
  have hi := abs_le.mp (t i)
  rw [p.diff, Pi.sub_apply] at hi
  by_cases hu : u i = 0
  · simp [hu]
  by_cases h : 0 < u i
  · exact mul_nonneg h.le (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem seidel_signed_mass (h : G.IsSRGWith 99 14 1 2) (t : ∀ i, |x i| ≤ 1)
    (p : modSeven x ∈ LinearMap.ker (S).mulVecLin) (s : ∑ i, x i = 9 * a - 11 * b) :
    0 ≤ a * b := by
  obtain ⟨u, v, q⟩ := (seidel_split_iff h s).mp p
  rw [← (q.moments h).2.2, dotProduct]
  exact sum_nonneg fun i _ => q.signed t i

theorem seidel_disjoint_iff (h : G.IsSRGWith 99 14 1 2) (s : ∑ i, x i = 0)
    (t : ∀ i, |x i| ≤ 1) :
    modSeven x ∈ LinearMap.ker (S).mulVecLin ↔
      ∃ u v, SeidelSplit G x u v 0 0 ∧ ∀ i, u i * v i = 0 := by
  rw [seidel_split_iff (a := 0) (b := 0) h (by omega : ∑ i, x i = _)]
  constructor
  · rintro ⟨u, v, q⟩
    refine ⟨u, v, q, fun i => ?_⟩
    have d : ∑ j, u j * v j = 0 := (q.moments h).2.2
    exact (sum_eq_zero_iff_of_nonneg fun j _ => q.signed t j).mp d i (mem_univ i)
  · rintro ⟨u, v, q, _⟩
    exact ⟨u, v, q⟩

lemma seidel_mass_point (z : ℤ) : 0 ≤ z * z - z := by
  rw [show z * z - z = z * (z - 1) by ring]
  by_cases h : 0 < z
  · exact mul_nonneg h.le (by omega)
  exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

omit [DecidableEq V] in
lemma seidel_mass_le (x : V → ℤ) : ∑ i, x i ≤ x ⬝ᵥ x :=
  sum_le_sum fun i _ => sub_nonneg.mp (seidel_mass_point (x i))

omit [DecidableEq V] in
lemma seidel_binary_iff (x : V → ℤ) :
    (∑ i, x i) = x ⬝ᵥ x ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  rw [eq_comm, ← sub_eq_zero, dotProduct, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg (fun i _ => seidel_mass_point (x i))]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro i
  rw [show x i * x i - x i = x i * (x i - 1) by ring, mul_eq_zero, sub_eq_zero]

omit [DecidableEq V] in
lemma seidel_twos (t : ∀ i, 0 ≤ x i ∧ x i ≤ 2) :
    x ⬝ᵥ x - (∑ i, x i) = 2 * ((univ.filter fun i => x i = 2).card : ℤ) := by
  rw [dotProduct, ← sum_sub_distrib, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs with h
  · simp [h]
  · have z := t i
    have : x i = 0 ∨ x i = 1 := by omega
    rcases this with e | e <;> simp [e]

lemma seidel_one_ker (h : G.IsSRGWith 99 14 1 2) :
    modSeven (Function.const V 1) ∈ LinearMap.ker (S).mulVecLin := by
  rw [seidel_kernel_iff]
  intro i
  simp only [_root_.SimpleGraph.adjMatrix_mulVec_const_apply_of_regular h.regular,
    Function.const_apply, sum_const,
    card_univ, h.card]
  decide

theorem seidel_ternary (h : G.IsSRGWith 99 14 1 2) (t : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (p : modSeven x ∈ LinearMap.ker (S).mulVecLin) (s : ∑ i, x i = 9 * a + 11 * b)
    (ha : a < 11) : 0 ≤ b ∧ a * b ≤ (univ.filter (fun i => x i = 2)).card := by
  constructor
  · have q : modSeven (x - Function.const V 1) ∈ LinearMap.ker (S).mulVecLin := by
      rw [show modSeven (x - Function.const V 1) = modSeven x - modSeven (Function.const V 1)
        from funext fun i => Int.cast_sub _ _]
      exact (LinearMap.ker (S).mulVecLin).sub_mem p (seidel_one_ker h)
    have r : ∀ i, |(x - Function.const V (1 : ℤ)) i| ≤ 1 := by
      intro i
      rw [Pi.sub_apply, Function.const_apply, abs_le]
      have := t i
      omega
    have f : ∑ i, (x - Function.const V (1 : ℤ)) i = 9 * (a - 11) - 11 * (-b) := by
      simp only [Pi.sub_apply, Function.const_apply, sum_sub_distrib, sum_const, card_univ,
        h.card, nsmul_eq_mul, Nat.cast_ofNat, s]
      ring
    have n := seidel_signed_mass h r q f
    by_contra! hneg
    exact (mul_neg_of_neg_of_pos (by omega : a - 11 < 0) (by omega : 0 < -b)).not_ge n
  · obtain ⟨u, v, q⟩ := (seidel_split_iff (a := a) (b := -b) h (by omega : ∑ i, x i = _)).mp p
    have ⟨hu, hv, d⟩ := q.moments h
    have e := q.length
    rw [d, mul_neg] at e
    have r := seidel_mass_le (-v)
    rw [neg_dotProduct, dotProduct_neg, neg_neg] at r
    simp only [Pi.neg_apply, sum_neg_distrib] at r
    have := seidel_mass_le u
    have m := seidel_twos t
    omega

theorem seidel_semigroup (h : G.IsSRGWith 99 14 1 2) (t : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (p : modSeven x ∈ LinearMap.ker (S).mulVecLin) :
    ∃ a b : ℕ, (∑ i, x i = 9 * (a : ℤ) + 11 * b) ∧ a < 11 ∧
      a * b ≤ (univ.filter (fun i => x i = 2)).card := by
  let m := ∑ i, x i
  let a := 5 * m % 11
  let b := (m - 9 * a) / 11
  have ha : 0 ≤ a ∧ a < 11 := by unfold a; omega
  have s : ∑ i, x i = 9 * a + 11 * b := by
    change m = _
    unfold b a
    omega
  have ⟨hb, d⟩ := seidel_ternary h t p s ha.2
  refine ⟨a.toNat, b.toNat, ?_, by omega, ?_⟩
  · simpa only [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb] using s
  · rw [← Int.ofNat_le, Int.natCast_mul, Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb]
    exact d

theorem seidel_ternary_equality (h : G.IsSRGWith 99 14 1 2) (t : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (p : modSeven x ∈ LinearMap.ker (S).mulVecLin) (s : ∑ i, x i = 9 * a + 11 * b) :
    a * b = (univ.filter (fun i => x i = 2)).card ↔
      ∃ u v, SeidelSplit G x u v a (-b) ∧ (∀ i, u i = 0 ∨ u i = 1) ∧
        ∀ i, v i = 0 ∨ v i = -1 := by
  have basic {u v} (q : SeidelSplit G x u v a (-b)) :
      u ⬝ᵥ u - ∑ i, u i + ((-v) ⬝ᵥ (-v) - ∑ i, (-v) i) =
        2 * (((univ.filter (fun i => x i = 2)).card : ℤ) - a * b) := by
    have ⟨hu, hv, d⟩ := q.moments h
    have e := q.length
    rw [d, mul_neg] at e
    have m := seidel_twos t
    rw [neg_dotProduct, dotProduct_neg, neg_neg]
    simp only [Pi.neg_apply, sum_neg_distrib]
    omega
  constructor
  · intro hm
    obtain ⟨u, v, q⟩ := (seidel_split_iff (a := a) (b := -b) h (by omega : ∑ i, x i = _)).mp p
    have l := seidel_mass_le u
    have r := seidel_mass_le (-v)
    have := basic q
    refine ⟨u, v, q, (seidel_binary_iff u).mp (by omega), ?_⟩
    intro i
    have f := (seidel_binary_iff (-v)).mp (by omega) i
    rw [Pi.neg_apply] at f
    omega
  · rintro ⟨u, v, q, hu, hv⟩
    have g := (seidel_binary_iff u).mpr hu
    have k := (seidel_binary_iff (-v)).mpr (by
      intro i
      rw [Pi.neg_apply]
      have := hv i
      omega)
    have := basic q
    omega

end Conway99.Correspondence
