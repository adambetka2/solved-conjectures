module

public import Conway99.SeidelLength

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

def seidelSigns (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i : V) : V → ℤ :=
  fun j => (if i = j then 1 else 0) + 2 * G.adjMatrix ℤ i j - 1

lemma seidel_hole_square (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1) :
    x ⬝ᵥ x = 98 := by
  have sq (j : V) : x j * x j = 1 - (if i = j then 1 else 0) := by
    by_cases q : i = j
    · simp [← q, z]
    rcases t j q with e | e <;> simp [e, q]
  simp only [dotProduct, sq, sum_sub_distrib, sum_const, card_univ, h.card, sum_ite_eq,
    mem_univ, ite_true]
  decide

lemma seidel_hole_parity (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1)
    (p : SeidelSplit G x u v (2 * a) (2 * b)) (j : V) :
    (2 : ℤ) ∣ u j - A i j := by
  have e : (2 : ℤ) ∣ ∑ k ∈ G.neighborFinset j, (x k - (1 - if i = k then 1 else 0)) := by
    apply dvd_sum
    intro k _
    split_ifs with d
    · subst k
      simp [z]
    rcases t k d with f | f <;> rw [f] <;> decide
  simp only [sum_sub_distrib, sum_const, _root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular j, sum_ite_eq, _root_.SimpleGraph.mem_neighborFinset, nsmul_eq_mul, Nat.cast_ofNat] at e
  have q := p.formula j
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply] at q
  rw [_root_.SimpleGraph.adjMatrix_apply]
  by_cases f : G.Adj i j
  · rw [ite_eq_left f.symm] at e
    rw [ite_eq_left f]
    omega
  · rw [ite_eq_right (fun r => f r.symm)] at e
    rw [ite_eq_right f]
    omega

lemma seidel_hole_nonzero (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1)
    (p : SeidelSplit G x u v (2 * a) (2 * b)) : a ≠ 0 := by
  intro ha
  have w (j : V) : |x j| ≤ 1 := by
    by_cases r : i = j
    · simp [← r, z]
    rw [abs_le]
    have := t j r
    omega
  have m : ∑ j, u j * v j = 0 := by
    change u ⬝ᵥ v = 0
    rw [(p.moments h).2.2, ha]
    ring
  have q (j : V) : |u j| ≤ 1 := by
    have d := (sum_eq_zero_iff_of_nonneg fun l _ => p.signed w l).mp m j (mem_univ j)
    rcases mul_eq_zero.mp d with r | r
    · simp [r]
    simpa only [p.diff, Pi.sub_apply, r, sub_zero] using w j
  have f (j : V) (ne : ¬ G.Adj i j) : u j = 0 := by
    have d := seidel_hole_parity h z t p j
    rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_right ne] at d
    have := abs_le.mp (q j)
    omega
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (G.neighborFinset i).card by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular]
    decide)
  have e := (G.mem_neighborFinset i j).mp hj
  have uo := seidel_hole_parity h z t p j
  rw [_root_.SimpleGraph.adjMatrix_apply, ite_eq_left e] at uo
  have c := p.plus j
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, ← sum_subset
    (show Diagonal.common G i j ⊆ G.neighborFinset j from inter_subset_right)
    (by
      intro k hk nk
      exact f k fun a => nk (mem_inter.mpr ⟨(G.mem_neighborFinset i k).mpr a, hk⟩))] at c
  obtain ⟨k, hk⟩ := card_eq_one.mp (Diagonal.one h e)
  rw [hk, sum_singleton] at c
  have := abs_le.mp (q k)
  omega

lemma seidel_odd_cost (z : ℤ) (p : (2 : ℤ) ∣ z - 1) :
    1 ≤ z * z ∧ 4 * z - 3 ≤ z * z := by
  obtain ⟨d, e⟩ := p
  constructor
  · nlinarith [seidel_mass_point (-d)]
  · nlinarith [seidel_mass_point d]

lemma seidel_even_cost (z : ℤ) (p : (2 : ℤ) ∣ z) : 2 * z ≤ z * z := by
  obtain ⟨d, rfl⟩ := p
  nlinarith [seidel_mass_point d]

lemma seidel_hole_bound (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1)
    (p : SeidelSplit G x u v (2 * a) (2 * b)) {m : ℤ} (hm : u i = 2 * m)
    {f : ℤ} (hf : f = 0 ∨ f = 1) :
    m * m + b + 4 * a - 4 * m + f * (9 * b + 3 * m - 42) ≤ a * b := by
  have zv : v i = 2 * m := by
    rw [p.diff, Pi.sub_apply] at z
    omega
  have bound (j : V) :
      8 * m * m * (if i = j then 1 else 0) + (1 - (if i = j then 1 else 0)) +
      2 * (u j - A i j * u j - (if i = j then 2 * m else 0)) +
      2 * (A i j * v j) +
      (4 * f) * (v j - A i j * v j - (if i = j then 2 * m else 0) - 1 + A i j +
        (if i = j then 1 else 0)) ≤ u j * u j + v j * v j := by
    by_cases q : i = j
    · subst j
      simp only [ite_true, _root_.SimpleGraph.adjMatrix_apply, G.loopless.irrefl,
        ite_false, hm, zv]
      exact le_of_eq (by ring)
    have r := seidel_hole_parity h z t p j
    have d := t j q
    rw [p.diff, Pi.sub_apply] at d
    simp only [ite_eq_right q, _root_.SimpleGraph.adjMatrix_apply] at r ⊢
    by_cases e : G.Adj i j
    · simp only [ite_eq_left e] at r ⊢
      linarith [(seidel_odd_cost (u j) r).1, seidel_even_cost (v j) (by omega)]
    · simp only [ite_eq_right e] at r ⊢
      have l := seidel_even_cost (u j) (by omega)
      have k := seidel_odd_cost (v j) (by omega)
      rcases hf with he | he <;> rw [he] <;> linarith [k.1, k.2]
  have e := sum_le_sum (s := univ) (fun j _ => bound j)
  have ⟨hu, hv, d⟩ := p.moments h
  have du : ∑ j, A i j * u j = 3 * u i + 2 * a := p.plus i
  have dv : ∑ j, A i j * v j = -4 * v i + 2 * (2 * b) := p.minus i
  have dg : ∑ j, A i j = 14 := Rigidity.degree h i
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, h.card, nsmul_eq_mul, Nat.cast_ofNat, hu, hv, du, dv, dg, hm, zv] at e
  have l := p.length
  rw [seidel_hole_square h z t, d] at l
  unfold dotProduct at l
  linarith

lemma seidel_hole_charges (h : G.IsSRGWith 99 14 1 2)
    (z : x i = 0) (t : ∀ j, i ≠ j → x j = 1 ∨ x j = -1)
    (p : SeidelSplit G x u v (2 * a) (2 * b)) (lo : 0 ≤ a) (hi : a ≤ 5) :
    (∑ j, x j) = -70 ∧ (A *ᵥ x) i = 14 := by
  have n := seidel_hole_nonzero h z t p
  have par := seidel_hole_parity h z t p i
  simp only [_root_.SimpleGraph.adjMatrix_apply, G.loopless.irrefl, ite_false, sub_zero] at par
  obtain ⟨m, hm⟩ := par
  have c := seidel_hole_bound h z t p hm (f := 0) (Or.inl rfl)
  have d := seidel_hole_bound h z t p hm (f := 1) (Or.inr rfl)
  have hb : b ≤ 4 := by
    by_contra! h5
    nlinarith [mul_nonneg (show 0 ≤ 5 - a by omega) (show 0 ≤ b - 5 by omega),
      seidel_mass_point m]
  have lm : m = 2 := by
    have : (m - 2)^2 ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ a - 1 by omega) (show 0 ≤ 4 - b by omega)]
    nlinarith
  have ax : (A *ᵥ x) i ≤ 14 := by
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    have w := sum_le_card_nsmul (G.neighborFinset i) x 1 fun j hj => by
      have := t j ((G.mem_neighborFinset i j).mp hj).ne
      omega
    simpa only [_root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular i, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one] using w
  have r := p.formula i
  obtain ⟨hu, hv, _⟩ := p.moments h
  have s : ∑ j, x j = ∑ j, u j - ∑ j, v j := by simp [p.diff, sum_sub_distrib]
  omega

end Conway99.Correspondence
