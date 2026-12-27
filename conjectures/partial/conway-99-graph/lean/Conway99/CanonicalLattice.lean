module

public import Conway99.RootBound

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def canonicalVector (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → ℤ) (k : ℤ) (v : V) : ℤ :=
  9 * c v - 3 * neighborSum G c v + k

def IsCongruentEigen (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → ℤ) : Prop :=
  IsEigenvector G z ∧ ∀ u v, (3 : ℤ) ∣ z u - z v

omit [DecidableEq V] in
theorem neighborSum_add (b c : V → ℤ) (v : V) :
    neighborSum G (fun w => b w + c w) v = neighborSum G b v + neighborSum G c v := by
  unfold neighborSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [DecidableEq V] in
theorem neighborSum_smul (b : V → ℤ) (r : ℤ) (v : V) :
    neighborSum G (fun w => r * b w) v = r * neighborSum G b v := by
  unfold neighborSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem canonicalVector_eigen (hG : IsConway99 G) {c : V → ℤ} {k : ℤ} (hk : ∑ v, c v = 3 * k) :
    IsEigenvector G (canonicalVector G c k) := by
  intro v
  have h1 : neighborSum G (canonicalVector G c k) v =
      9 * neighborSum G c v - 3 * neighborSum G (neighborSum G c) v + k * 14 := by
    have h2 : canonicalVector G c k = fun w =>
        (9 * c w + (-3) * neighborSum G c w) + k * 1 := by
      funext w
      unfold canonicalVector
      ring
    rw [h2, neighborSum_add, neighborSum_add, neighborSum_smul, neighborSum_smul,
      neighborSum_smul, neighborSum_one hG]
    ring
  rw [h1, neighborSum_neighborSum hG, hk]
  unfold canonicalVector
  ring

omit [DecidableEq V] in
theorem canonicalVector_mod (c : V → ℤ) (k : ℤ) (u v : V) :
    (3 : ℤ) ∣ canonicalVector G c k u - canonicalVector G c k v :=
  ⟨3 * (c u - c v) - (neighborSum G c u - neighborSum G c v), by unfold canonicalVector; ring⟩

theorem canonicalVector_congruent (hG : IsConway99 G) {c : V → ℤ} {k : ℤ}
    (hk : ∑ v, c v = 3 * k) : IsCongruentEigen G (canonicalVector G c k) :=
  ⟨canonicalVector_eigen hG hk, canonicalVector_mod c k⟩

theorem sum_canonicalVector_mul (hG : IsConway99 G) (c : V → ℤ) (k : ℤ) {z : V → ℤ}
    (hz : IsEigenvector G z) :
    ∑ v, canonicalVector G c k v * z v = 21 * ∑ v, c v * z v := by
  have h1 : ∑ v, neighborSum G c v * z v = -4 * ∑ v, c v * z v := by
    rw [← sum_mul_neighborSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hz v]; ring
  have h2 := hz.sum_eq_zero hG
  have h3 : ∑ v, canonicalVector G c k v * z v =
      9 * ∑ v, c v * z v - 3 * ∑ v, neighborSum G c v * z v + k * ∑ v, z v := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by unfold canonicalVector; ring
  rw [h3, h1, h2]
  ring

omit [DecidableEq V] in
theorem congruent_dvd_inner {c z : V → ℤ} {k : ℤ} (hk : ∑ v, c v = 3 * k)
    (hz : ∀ u v, (3 : ℤ) ∣ z u - z v) [Nonempty V] : (3 : ℤ) ∣ ∑ v, c v * z v := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  choose w hw using fun v => hz v u
  have h1 : ∑ v, c v * z v = z u * ∑ v, c v + 3 * ∑ v, c v * w v := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [show z v = z u + 3 * w v by linarith [hw v]]; ring
  rw [h1, hk]
  exact ⟨z u * k + ∑ v, c v * w v, by ring⟩

theorem canonical_pairs_dual (hG : IsConway99 G) {c z : V → ℤ} {k : ℤ}
    (hk : ∑ v, c v = 3 * k) (hz : IsCongruentEigen G z) :
    (63 : ℤ) ∣ ∑ v, canonicalVector G c k v * z v := by
  have : Nonempty V := by
    have h := hG.card_eq
    exact Fintype.card_pos_iff.mp (by omega)
  rw [sum_canonicalVector_mul hG c k hz.1]
  obtain ⟨m, hm⟩ := congruent_dvd_inner hk hz.2
  exact ⟨m, by rw [hm]; ring⟩

theorem canonical_gram (hG : IsConway99 G) {c c' : V → ℤ} {k k' : ℤ} (hk : ∑ v, c v = 3 * k)
    (hk' : ∑ v, c' v = 3 * k') :
    ∑ v, canonicalVector G c k v * canonicalVector G c' k' v =
      63 * (3 * ∑ v, c v * c' v - ∑ v, c v * neighborSum G c' v + k * k') := by
  rw [sum_canonicalVector_mul hG c k (canonicalVector_eigen hG hk')]
  unfold canonicalVector
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, hk]
  simp only [← mul_assoc, mul_comm (c _) 9, mul_comm (c _) 3]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

omit [DecidableEq V] in
theorem two_dvd_quadratic (c : V → ℤ) : (2 : ℤ) ∣ ∑ v, c v * neighborSum G c v := by
  have h1 : ∑ v, c v * neighborSum G c v = ∑ v, ∑ w, c v * G.adjMatrix ℤ v w * c w := by
    unfold neighborSum
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have h2 : ((∑ v, ∑ w, c v * G.adjMatrix ℤ v w * c w : ℤ) : ZMod 2) = 0 := by
    rw [← Finset.sum_product', Int.cast_sum]
    refine Finset.sum_involution (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x _
      change ((c x.1 * G.adjMatrix ℤ x.1 x.2 * c x.2 : ℤ) : ZMod 2) +
        ((c x.2 * G.adjMatrix ℤ x.2 x.1 * c x.1 : ℤ) : ZMod 2) = 0
      rw [adj_comm_int x.2 x.1, show c x.2 * G.adjMatrix ℤ x.1 x.2 * c x.1 =
        c x.1 * G.adjMatrix ℤ x.1 x.2 * c x.2 by ring]
      exact CharTwo.add_self_eq_zero _
    · intro x _ hx hxx
      apply hx
      have h3 : x.2 = x.1 := congrArg Prod.fst hxx
      change ((c x.1 * G.adjMatrix ℤ x.1 x.2 * c x.2 : ℤ) : ZMod 2) = 0
      rw [h3, SimpleGraph.adjMatrix_apply, ite_eq_right (G.not_adj_self _)]
      simp
    · intro x _
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro x _
      rfl
  rw [h1]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2

theorem canonical_even (hG : IsConway99 G) {c : V → ℤ} {k : ℤ} (hk : ∑ v, c v = 3 * k) :
    (126 : ℤ) ∣ ∑ v, canonicalVector G c k v ^ 2 := by
  have h1 : ∑ v, canonicalVector G c k v ^ 2 =
      ∑ v, canonicalVector G c k v * canonicalVector G c k v :=
    Finset.sum_congr rfl fun v _ => sq _
  rw [h1, canonical_gram hG hk hk]
  obtain ⟨m, hm⟩ := two_dvd_quadratic (G := G) c
  have h2 : (2 : ℤ) ∣ ∑ v, c v * c v - k := by
    have h3 : ((∑ v, c v * c v - ∑ v, c v : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun v _ => ?_
      generalize ((c v : ℤ) : ZMod 2) = a
      revert a
      decide
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h3
    rw [hk] at h4
    obtain ⟨t, ht⟩ := h4
    refine ⟨t + k, ?_⟩
    push_cast at ht
    linarith
  obtain ⟨t, ht⟩ := h2
  refine ⟨3 * t + 2 * k - m + (k * k + k) / 2 - k, ?_⟩
  have h5 : (k * k + k) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one k with h | h <;>
      simp [Int.add_emod, Int.mul_emod, h]
  have h6 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h5)
  linear_combination 189 * ht - 63 * hm - 63 * h6

theorem seven_mul_mem (hG : IsConway99 G) {z : V → ℤ} (hz : IsCongruentEigen G z) :
    ∃ c : V → ℤ, ∃ k : ℤ, ∑ v, c v = 3 * k ∧ ∀ v, canonicalVector G c k v = 7 * z v := by
  have : Nonempty V := by
    have h := hG.card_eq
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  choose w hw using fun v => hz.2 v u
  have hsum := hz.1.sum_eq_zero hG
  have hcard : ∑ _v : V, (1 : ℤ) = 99 := by
    rw [Finset.sum_const, Finset.card_univ, hG.card_eq]
    norm_num
  have hz' : ∀ v, z v = z u + 3 * w v := fun v => by linarith [hw v]
  have hws : ∑ v, w v = -33 * z u := by
    have h1 : ∑ v, z v = z u * ∑ _v : V, (1 : ℤ) + 3 * ∑ v, w v := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [hz' v]; ring
    rw [hsum, hcard] at h1
    linarith
  refine ⟨w, -11 * z u, by rw [hws]; ring, fun v => ?_⟩
  have h1 : neighborSum G w v * 3 = neighborSum G z v - 14 * z u := by
    have h2 : z = fun x => z u * 1 + 3 * w x := by
      funext x
      rw [hz' x]
      ring
    have h3 : neighborSum G z v = z u * 14 + 3 * neighborSum G w v := by
      conv_lhs => rw [h2]
      rw [neighborSum_add, neighborSum_smul, neighborSum_smul, neighborSum_one hG]
    linarith
  unfold canonicalVector
  have h4 := hz.1 v
  have h5 := hz' v
  linarith

theorem dual_congruent (hG : IsConway99 G) {x : V → ℚ}
    (hx : ∀ v, ∑ w, (G.adjMatrix ℚ v w) * x w = -4 * x v)
    (hint : ∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
      ∃ m : ℤ, ∑ v, (canonicalVector G c k v : ℚ) * x v = 63 * m) :
    ∃ z : V → ℤ, IsCongruentEigen G z ∧ ∀ v, x v = z v := by
  have hsumx : ∑ v, x v = 0 := by
    have h1 : ∑ v, ∑ w, G.adjMatrix ℚ v w * x w = 14 * ∑ v, x v := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have h2 := sum_adj hG w
      have h3 : ∑ v, G.adjMatrix ℚ v w = ((∑ v, G.adjMatrix ℤ w v : ℤ) : ℚ) := by
        push_cast
        exact Finset.sum_congr rfl fun v _ => by
          simp only [SimpleGraph.adjMatrix_apply, G.adj_comm v w]
          split_ifs <;> simp
      rw [h3, h2]
      norm_num
    rw [Finset.sum_congr rfl fun v _ => hx v, ← Finset.mul_sum] at h1
    linarith
  have hpair : ∀ (c : V → ℤ) (k : ℤ), ∑ v, (canonicalVector G c k v : ℚ) * x v =
      21 * ∑ v, (c v : ℚ) * x v := by
    intro c k
    have h1 : ∑ v, ((neighborSum G c v : ℤ) : ℚ) * x v = -4 * ∑ v, (c v : ℚ) * x v := by
      have h2 : ∑ v, ((neighborSum G c v : ℤ) : ℚ) * x v =
          ∑ v, (c v : ℚ) * ∑ w, G.adjMatrix ℚ v w * x w := by
        unfold neighborSum
        push_cast
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        simp only [SimpleGraph.adjMatrix_apply, G.adj_comm w v]
        split_ifs <;> simp
      rw [h2, Finset.sum_congr rfl fun v _ => by rw [hx v], Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    unfold canonicalVector
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [h1, hsumx]
    ring
  have hthird : ∀ (c : V → ℤ) (k : ℤ), ∑ v, c v = 3 * k →
      ∃ m : ℤ, ∑ v, (c v : ℚ) * x v = 3 * m := by
    intro c k hk
    obtain ⟨m, hm⟩ := hint c k hk
    exact ⟨m, by rw [hpair] at hm; linarith⟩
  have hint1 : ∀ u, ∃ m : ℤ, x u = m := by
    intro u
    obtain ⟨m, hm⟩ := hthird (fun v => if v = u then 3 else 0) 1 (by simp)
    refine ⟨m, ?_⟩
    have h1 : ∑ v, (((if v = u then 3 else 0 : ℤ)) : ℚ) * x v = 3 * x u := by
      simp
    linarith
  choose z hz using hint1
  have hmod : ∀ u v, (3 : ℤ) ∣ z u - z v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    obtain ⟨m, hm⟩ := hthird (fun w => if w = u then 1 else if w = v then -1 else 0) 0 (by
      rw [Finset.sum_ite, Finset.sum_ite]
      simp [Finset.filter_eq', Finset.filter_ne', Ne.symm huv])
    refine ⟨m, ?_⟩
    have h1 : ∑ w, (((if w = u then 1 else if w = v then -1 else 0 : ℤ)) : ℚ) * x w =
        x u - x v := by
      have h2 : ∀ w, (((if w = u then 1 else if w = v then -1 else 0 : ℤ)) : ℚ) * x w =
          (if w = u then x w else 0) - (if w = v then x w else 0) := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          simp [huv]
        · by_cases hwv : w = v
          · subst hwv
            simp [hwu]
          · simp [hwu, hwv]
      rw [Finset.sum_congr rfl fun w _ => h2 w, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq']
      simp
    rw [h1, hz u, hz v] at hm
    exact_mod_cast hm
  refine ⟨z, ⟨fun v => ?_, hmod⟩, hz⟩
  have h1 := hx v
  have h2 : ((neighborSum G z v : ℤ) : ℚ) = ∑ w, G.adjMatrix ℚ v w * x w := by
    unfold neighborSum
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hz w]
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  rw [← h2, hz v] at h1
  exact_mod_cast h1

theorem dual_minimum (hG : IsConway99 G) {z : V → ℤ} (hz : IsCongruentEigen G z) (h0 : z ≠ 0) :
    126 ≤ ∑ v, z v ^ 2 :=
  norm_ge_of_congruent hG hz.1 h0 hz.2

end Conway99
