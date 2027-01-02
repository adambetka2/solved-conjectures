module

public import Conway99.SeidelHole

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x u v : V → ℤ} {a b k : ℤ}

local notation "A" => G.adjMatrix ℤ
local notation "S" => PrismRank.seidel G


variable {i : V}

omit [Fintype V] in
lemma seidel_signs_zero (i : V) : seidelSigns G i i = 0 := by
  simp [seidelSigns]

omit [Fintype V] in
lemma seidel_signs_unit {j : V} (ne : i ≠ j) :
    seidelSigns G i j = 1 ∨ seidelSigns G i j = -1 := by
  simp only [seidelSigns, ite_eq_right ne, _root_.SimpleGraph.adjMatrix_apply]
  split <;> decide

lemma seidel_signs_sum (h : G.IsSRGWith 99 14 1 2) (i : V) :
    ∑ j, seidelSigns G i j = -70 := by
  have d : ∑ j, A i j = 14 := Rigidity.degree h i
  simp only [seidelSigns, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq,
    mem_univ, ite_true, d, sum_const, card_univ, h.card]
  decide

omit [Fintype V] in
lemma seidel_signs_cast (i : V) : modSeven (seidelSigns G i) = (S).col i := by
  funext j
  change _ = S j i
  rw [← PrismRank.seidel_symm, Matrix.transpose_apply]
  simp only [seidelSigns, modSeven, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one, Int.cast_ite, Int.cast_zero]
  rfl

lemma seidel_signs_range (i : V) : modSeven (seidelSigns G i) ∈ LinearMap.range (S).mulVecLin :=
  ⟨Pi.single i 1, by rw [mulVecLin_apply, mulVec_single_one, seidel_signs_cast]⟩

lemma seidel_range_ker (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.range (S).mulVecLin ≤ LinearMap.ker (S).mulVecLin := by
  rw [← residue_overlap_eq h]
  intro y p
  exact (le_of_lt (residue_ker_lt h)) (residue_merged_mem.mpr (residue_plus_three p.1))

lemma seidel_signs_oriented (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1)
    (p : modSeven x ∈ LinearMap.ker (S).mulVecLin)
    (s : ∑ j, x j = 9 * (2 * a) - 11 * (2 * b)) (lo : 0 ≤ a) (hi : a ≤ 5) :
    x = seidelSigns G i := by
  obtain ⟨u, v, q⟩ := (seidel_split_iff h s).mp p
  obtain ⟨e, d⟩ := seidel_hole_charges h z t q lo hi
  have r : ∑ j, A i j * x j = 14 := d
  have pair : seidelSigns G i ⬝ᵥ x = 98 := by
    simp only [seidelSigns, dotProduct, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
      mul_assoc, sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum,
      r, e, z]
    decide
  have f : (x - seidelSigns G i) ⬝ᵥ (x - seidelSigns G i) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x (seidelSigns G i),
      pair, seidel_hole_square h z t,
      seidel_hole_square h (seidel_signs_zero i) (fun _ n => seidel_signs_unit n)]
    decide
  funext j
  have g := (sum_eq_zero_iff_of_nonneg fun l _ =>
    mul_self_nonneg ((x - seidelSigns G i) l)).mp f j (mem_univ j)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp g)

theorem seidel_signs_kernel_iff (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1) :
    modSeven x ∈ LinearMap.ker (S).mulVecLin ↔ x = seidelSigns G i ∨ x = -seidelSigns G i := by
  constructor
  · intro p
    have d := seidel_length_parity x
    rw [seidel_hole_square h z t] at d
    let m := (∑ j, x j) / 2
    let a := (5 * m + 5) % 11 - 5
    let b := (9 * a - m) / 11
    have r : -5 ≤ a ∧ a ≤ 5 := by unfold a; omega
    have s : ∑ j, x j = 9 * (2 * a) - 11 * (2 * b) := by
      unfold b a m
      omega
    rcases le_total 0 a with ha | ha
    · exact Or.inl (seidel_signs_oriented h z t p s ha r.2)
    · right
      have pn : modSeven (-x) ∈ LinearMap.ker (S).mulVecLin := by
        rw [show modSeven (-x) = -modSeven x from funext fun _ => Int.cast_neg _]
        exact (LinearMap.ker (S).mulVecLin).neg_mem p
      apply neg_eq_iff_eq_neg.mp
      apply seidel_signs_oriented (a := -a) (b := -b) h (by simp [z]) _ pn _ (by omega) (by omega)
      · intro j n
        rw [Pi.neg_apply]
        have := t j n
        omega
      · simp only [Pi.neg_apply, sum_neg_distrib]
        omega
  · have q := seidel_range_ker h (seidel_signs_range i)
    rintro (rfl | rfl)
    · exact q
    · rw [show modSeven (-seidelSigns G i) = -modSeven (seidelSigns G i) from
        funext fun _ => Int.cast_neg _]
      exact (LinearMap.ker (S).mulVecLin).neg_mem q

theorem seidel_signs_range_iff (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1) :
    modSeven x ∈ LinearMap.range (S).mulVecLin ↔ x = seidelSigns G i ∨ x = -seidelSigns G i := by
  constructor
  · exact fun p => (seidel_signs_kernel_iff h z t).mp (seidel_range_ker h p)
  · rintro (rfl | rfl)
    · exact seidel_signs_range i
    · rw [show modSeven (-seidelSigns G i) = -modSeven (seidelSigns G i) from
        funext fun _ => Int.cast_neg _]
      exact (LinearMap.range (S).mulVecLin).neg_mem (seidel_signs_range i)

lemma seidel_signed_subset (T : Finset V) (i : V) :
    S *ᵥ modSeven (fun j => if j ∈ T then seidelSigns G i j else 0) =
      ∑ j ∈ T, (S i j) • fun l => S l j := by
  funext k
  have v (j : V) : (seidelSigns G i j : 𝔽) = S i j := by
    have := congrFun (seidel_signs_cast (G := G) i) j
    rw [← PrismRank.seidel_symm, Matrix.transpose_apply]
    exact this
  simp only [mulVec, dotProduct, modSeven, Int.cast_ite, Int.cast_zero, mul_ite, mul_zero,
    v, ← sum_filter, filter_mem_eq_inter, univ_inter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem seidel_minimal_sum (h : G.IsSRGWith 99 14 1 2) (T : Finset V) (e : i ∉ T) :
    (∑ j ∈ T, (S i j) • fun l => S l j) = 0 ↔ T = ∅ ∨ T = univ.erase i := by
  rw [← seidel_signed_subset, ← mulVecLin_apply, ← LinearMap.mem_ker]
  let w : V → ℤ := fun j => if j ∈ T then seidelSigns G i j else 0
  let y := seidelSigns G i - (2 : ℤ) • w
  have k := seidel_range_ker h (seidel_signs_range i)
  constructor
  · intro l
    have q : modSeven y ∈ LinearMap.ker (S).mulVecLin := by
      have f : modSeven y = modSeven (seidelSigns G i) - (2 : 𝔽) • modSeven w := by
        funext j
        simp [y, modSeven]
      rw [f]
      exact (LinearMap.ker (S).mulVecLin).sub_mem k ((LinearMap.ker (S).mulVecLin).smul_mem _ l)
    have z : y i = 0 := by simp [y, w, seidel_signs_zero]
    have t (j : V) (n : i ≠ j) : y j = 1 ∨ y j = -1 := by
      have d := seidel_signs_unit (G := G) n
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
      split <;> omega
    rcases (seidel_signs_kernel_iff h z t).mp q with r | r
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have d := seidel_signs_unit (G := G) (show i ≠ j from fun u => e (u.symm ▸ hj))
      have c := congrFun r j
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w, ite_eq_left hj] at c
      omega
    · right
      ext j
      simp only [mem_erase, mem_univ, and_true]
      constructor
      · exact fun a b => e (b ▸ a)
      intro n
      by_contra ht
      have d := seidel_signs_unit (G := G) n.symm
      have c := congrFun r j
      simp only [y, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        w, ite_eq_right ht] at c
      omega
  · rintro (rfl | rfl)
    · simp [show modSeven (fun _ : V => 0) = 0 from funext fun _ => Int.cast_zero]
    · have f : (fun j => if j ∈ univ.erase i then seidelSigns G i j else 0) = seidelSigns G i := by
        funext j
        by_cases ij : j = i
        · simp [ij, seidel_signs_zero]
        · simp [ij]
      rw [f]
      exact k

theorem seidel_range_ker_iff {H : _root_.SimpleGraph V} [hH : DecidableRel H.Adj]
    (g : G.IsSRGWith 99 14 1 2) (h : H.IsSRGWith 99 14 1 2) :
    LinearMap.range (PrismRank.seidel H).mulVecLin ≤ LinearMap.ker (S).mulVecLin ↔ H = G := by
  constructor
  · intro le
    have r (i : V) : seidelSigns H i = seidelSigns G i := by
      have q := (seidel_signs_kernel_iff g (seidel_signs_zero (G := H) i)
        (fun _ n => seidel_signs_unit n)).mp (le (seidel_signs_range i))
      rcases q with e | e
      · exact e
      have u := seidel_signs_sum h i
      rw [e] at u
      simp only [Pi.neg_apply, sum_neg_distrib, seidel_signs_sum g] at u
      omega
    ext i j
    have d := congrFun (r i) j
    simp only [seidelSigns, _root_.SimpleGraph.adjMatrix_apply] at d
    by_cases p : H.Adj i j <;> by_cases q : G.Adj i j <;> simp [p, q] at d ⊢
  · intro eq
    let gI : DecidableRel G.Adj := inferInstance
    subst H
    have e := Subsingleton.elim hH gI
    subst hH
    exact seidel_range_ker g

end Conway99.Correspondence
