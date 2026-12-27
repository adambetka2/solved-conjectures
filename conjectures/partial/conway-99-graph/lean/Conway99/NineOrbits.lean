module

public import Conway99.OrbitChart
public import Conway99.FixedPoints

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section NineSets

def fourSet9 (s t : ZMod 9) : Finset (ZMod 9) := {s, -s, t, -t}

set_option maxRecDepth 1000000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem no_fourSet9 (s t : ZMod 9) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (∀ j : ZMod 9, j ≠ 0 → ((fourSet9 s t).filter fun x => x - j ∈ fourSet9 s t).card ≤
      if j ∈ fourSet9 s t then 1 else 2) → False := by
  revert s t
  decide +kernel

set_option maxRecDepth 1000000 in
theorem card_fourSet9 (s t : ZMod 9) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (fourSet9 s t).card = 4 := by
  revert s t
  decide +kernel

theorem neg_ne_self9 : ∀ t : ZMod 9, t ≠ 0 → -t ≠ t := by decide

theorem even_card_of_neg_closed9 (T : Finset (ZMod 9)) (hneg : ∀ t ∈ T, -t ∈ T)
    (h0 : (0 : ZMod 9) ∉ T) : Even T.card := by
  have hsum : ∑ t ∈ T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _ h
      exact neg_ne_self9 t (fun h' => h0 (h' ▸ ht)) h
    · intro t ht
      exact hneg t ht
    · intro t _
      exact neg_neg t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem no_symmetric_four_set9 (S : Finset (ZMod 9)) (h0 : (0 : ZMod 9) ∉ S)
    (hneg : ∀ t ∈ S, -t ∈ S) (hcard : S.card = 4)
    (h1 : ∀ j : ZMod 9, j ≠ 0 → (S.filter fun x => x - j ∈ S).card ≤ if j ∈ S then 1 else 2) :
    False := by
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  have hs' := hneg s hs
  have hS2 : ((S.erase s).erase (-s)).card = 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hs, hcard]
    exact Finset.mem_erase.mpr ⟨neg_ne_self9 s hs0, hs'⟩
  obtain ⟨t, ht⟩ : ((S.erase s).erase (-s)).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, Finset.mem_erase] at ht
  obtain ⟨hts', hts, htS⟩ := ht
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
  have ht' := hneg t htS
  have hsub : fourSet9 s t ⊆ S := by
    intro x hx
    simp only [fourSet9, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hEq : fourSet9 s t = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_fourSet9 s t hs0 ht0 hts hts'])
  subst hEq
  exact no_fourSet9 s t hs0 ht0 hts hts' h1

end NineSets

section NineOrbits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem sum_card_fixed_pow (σ : SimpleGraph.Aut G) {n : ℕ} (hn : 0 < n) (hσ : σ ^ n = 1) :
    ∃ m : ℕ, ∑ j ∈ Finset.range n, (fixedFinset (σ ^ j)).card = n * m := by
  set P := autMatrix σ with hP
  have hPn : P ^ n = 1 := by
    rw [hP, ← autMatrix_pow, hσ, autMatrix_one]
  set S := ∑ j ∈ Finset.range n, P ^ j with hS
  have hSS : S * S = (n : ℝ) • S := sum_pow_mul_self P n hPn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact ne_of_gt this
  set Q : Matrix V V ℝ := (1 / (n : ℝ)) • S with hQ
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, hSS, smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨m, hm⟩ := exists_nat_trace_of_idempotent Q hQQ
  have htrQ : Q.trace =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, ((fixedFinset (σ ^ j)).card : ℝ) := by
    rw [hQ, Matrix.trace_smul, smul_eq_mul, hS, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP, ← autMatrix_pow]
    exact trace_autMatrix (σ ^ j)
  rw [htrQ] at hm
  refine ⟨m, ?_⟩
  have hsum : (∑ j ∈ Finset.range n, ((fixedFinset (σ ^ j)).card : ℝ)) = (n : ℝ) * m := by
    field_simp at hm
    linarith
  exact_mod_cast hsum

theorem fixedFinset_eq_empty_of_order_nine (hG : IsConway99 G) (σ : SimpleGraph.Aut G)
    (hσ : orderOf σ = 9) : fixedFinset σ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hfix : σ v = v := (Finset.mem_filter.mp hv).2
  have hmem : σ ∈ MulAction.stabilizer (SimpleGraph.Aut G) v :=
    MulAction.mem_stabilizer_iff.mpr hfix
  have hdvd := Subgroup.orderOf_dvd_natCard _ hmem
  rw [hσ] at hdvd
  have h42 := hdvd.trans (card_stabilizer_dvd hG v)
  omega

theorem fixedFinset_pow_nine (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 9)
    (j : ℕ) (hj0 : 0 < j) (hj : j < 9) : fixedFinset (σ ^ j) = ∅ := by
  have hpow : σ ^ 9 = 1 := by
    rw [← hσ]
    exact pow_orderOf_eq_one σ
  have hcop : ∀ i, 0 < i → i < 9 → i ≠ 3 → i ≠ 6 → (fixedFinset (σ ^ i)).card = 0 := by
    intro i hi0 hi h3 h6
    have hord : orderOf (σ ^ i) = 9 := by
      rw [orderOf_pow' σ hi0.ne', hσ]
      interval_cases i <;> first | decide | omega
    rw [fixedFinset_eq_empty_of_order_nine hG (σ ^ i) hord]
    rfl
  have h36 : ∀ i, i = 3 ∨ i = 6 →
      (fixedFinset (σ ^ i)).card = 0 ∨ (fixedFinset (σ ^ i)).card = 3 := by
    intro i hi
    have ho : orderOf (σ ^ i) = 3 := by
      rw [orderOf_pow' σ (by omega), hσ]
      rcases hi with rfl | rfl <;> decide
    have hmem := (fixed_card_exact_of_prime_order hG (σ ^ i)).2.2.2 ho
    have hne : σ ^ i ≠ 1 := fun h => by
      rw [h, orderOf_one] at ho
      omega
    have hle := card_fixedFinset_le_three hG (σ ^ i) hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  have h0 : (fixedFinset (σ ^ 0)).card = 99 := by
    have : fixedFinset (σ ^ 0) = univ := by
      ext v
      simp [fixedFinset]
    rw [this, Finset.card_univ, hG.card_eq]
  obtain ⟨m, hm⟩ := sum_card_fixed_pow σ (n := 9) (by norm_num) hpow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm
  rw [h0, hcop 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcop 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcop 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcop 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcop 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hcop 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at hm
  have h3 := h36 3 (Or.inl rfl)
  have h6 := h36 6 (Or.inr rfl)
  have hz : (fixedFinset (σ ^ 3)).card = 0 ∧ (fixedFinset (σ ^ 6)).card = 0 := by omega
  rw [← Finset.card_eq_zero]
  by_cases hj3 : j = 3
  · rw [hj3]
    exact hz.1
  · by_cases hj6 : j = 6
    · rw [hj6]
      exact hz.2
    · exact hcop j hj0 hj hj3 hj6

theorem exists_chart_nine (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 9) :
    ∃ C : OrbitChart G 11 9, C.ρ = σ ∧ fixedFinset σ = ∅ := by
  have hpow : σ ^ 9 = 1 := by
    rw [← hσ]
    exact pow_orderOf_eq_one σ
  have hfix := fixedFinset_eq_empty_of_order_nine hG σ hσ
  obtain ⟨n, C, hC⟩ := exists_orbitChart (p := 9) σ hpow (fun j hj0 hj v _ h => by
    have hempty := fixedFinset_pow_nine hG σ hσ j hj0 hj
    have hv : v ∈ fixedFinset (σ ^ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
    rw [hempty] at hv
    exact absurd hv (Finset.notMem_empty v))
  have hcount := C.sum_eq (fun _ => 1)
  rw [hC, hfix] at hcount
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_empty, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, hG.card_eq, zero_add] at hcount
  have hn : n = 11 := by omega
  subst hn
  exact ⟨C, hC, hfix⟩

theorem OrbitChart.fixNb_of_empty {n p : ℕ} [NeZero p] (C : OrbitChart G n p)
    (hfix : fixedFinset C.ρ = ∅) (a : Fin n) : C.fixNb a = 0 := by
  unfold OrbitChart.fixNb
  rw [hfix, Finset.filter_empty, Finset.card_empty]

theorem OrbitChart.fixCommon_of_empty {n p : ℕ} [NeZero p] (C : OrbitChart G n p)
    (hfix : fixedFinset C.ρ = ∅) (a b : Fin n) : C.fixCommon a b = 0 := by
  unfold OrbitChart.fixCommon
  rw [hfix, Finset.filter_empty, Finset.card_empty]

omit [Fintype V] [DecidableEq V] in
theorem even_R_self_nine {n : ℕ} (C : OrbitChart G n 9) (a : Fin n) : Even (C.R a a) :=
  even_card_of_neg_closed9 (C.S a a) (fun t ht => (C.mem_S_neg a a t).mp ht) (C.zero_notMem_S a)

theorem diag_nine {n : ℕ} (hG : IsConway99 G) (C : OrbitChart G n 9)
    (hfix : fixedFinset C.ρ = ∅) (a : Fin n) : C.R a a = 0 ∨ C.R a a = 2 := by
  have hq := C.quadratic hG a a
  simp only [↓reduceIte] at hq
  rw [C.fixCommon_of_empty hfix] at hq
  have hle : C.R a a * C.R a a ≤ ∑ c, C.R a c * C.R a c :=
    Finset.single_le_sum (f := fun c => C.R a c * C.R a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have h5 : C.R a a ≤ 5 := by nlinarith
  have h4 : C.R a a ≠ 4 := by
    intro h4
    refine no_symmetric_four_set9 (C.S a a) (C.zero_notMem_S a)
      (fun t ht => (C.mem_S_neg a a t).mp ht) h4 ?_
    intro j hj0
    have hle := C.card_filter_sub_le a j
    by_cases hj : j ∈ C.S a a
    · have hadj : G.Adj (C.Ψ (a, 0)) (C.Ψ (a, j)) := (C.mem_S a a j).mp hj
      rw [hG.card_commonNeighborFinset_adj hadj] at hle
      simpa only [hj, ↓reduceIte] using hle
    · have hnadj : ¬ G.Adj (C.Ψ (a, 0)) (C.Ψ (a, j)) := fun h => hj ((C.mem_S a a j).mpr h)
      have hne : C.Ψ (a, 0) ≠ C.Ψ (a, j) := fun h =>
        hj0 ((Prod.mk.inj (C.inj h)).2).symm
      rw [hG.card_commonNeighborFinset_not_adj hne hnadj] at hle
      simpa only [hj, ↓reduceIte] using hle
  obtain ⟨k, hk⟩ := even_R_self_nine C a
  omega

theorem trace_nine (hG : IsConway99 G) (C : OrbitChart G 11 9) (hρ : orderOf C.ρ = 9)
    (hfix : fixedFinset C.ρ = ∅) : ∑ a : Fin 11, C.R a a = 16 := by
  have h0 : (fixedFinset (C.ρ ^ 0)).card = 99 := by
    have : fixedFinset (C.ρ ^ 0) = univ := by
      ext v
      simp [fixedFinset]
    rw [this, Finset.card_univ, hG.card_eq]
  have hz : ∀ j, 0 < j → j < 9 → (fixedFinset (C.ρ ^ j)).card = 0 := fun j hj0 hj => by
    rw [fixedFinset_pow_nine hG C.ρ hρ j hj0 hj]
    rfl
  obtain ⟨m, hm⟩ := cyclic_trace_identity hG C.ρ (n := 9) (by norm_num) C.pow_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have hfx : ∑ j ∈ Finset.range 9, (fixedFinset (C.ρ ^ j)).card = 99 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h0, hz 1 (by norm_num) (by norm_num), hz 2 (by norm_num) (by norm_num),
      hz 3 (by norm_num) (by norm_num), hz 4 (by norm_num) (by norm_num),
      hz 5 (by norm_num) (by norm_num), hz 6 (by norm_num) (by norm_num),
      hz 7 (by norm_num) (by norm_num), hz 8 (by norm_num) (by norm_num)]
  have hmv : ∑ j ∈ Finset.range 9, (movedToNeighborFinset (C.ρ ^ j)).card =
      9 * ∑ a : Fin 11, C.R a a := by
    calc ∑ j ∈ Finset.range 9, (movedToNeighborFinset (C.ρ ^ j)).card
        = ∑ j ∈ Finset.range 9,
            9 * ∑ a : Fin 11, (if (j : ZMod 9) ∈ C.S a a then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => C.card_moved_pow j
      _ = 9 * ∑ j ∈ Finset.range 9,
            ∑ a : Fin 11, (if (j : ZMod 9) ∈ C.S a a then 1 else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ = 9 * ∑ a : Fin 11,
            ∑ j ∈ Finset.range 9, (if (j : ZMod 9) ∈ C.S a a then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = 9 * ∑ a : Fin 11, C.R a a := by
          rw [Finset.sum_congr rfl fun a _ => OrbitChart.sum_range_mem (C.S a a)]
          rfl
  rw [hfx, hmv] at hm
  have hpow3 : (C.ρ ^ 3) ^ 3 = 1 := by
    rw [← pow_mul]
    exact C.pow_eq
  obtain ⟨m', hm'⟩ := cyclic_trace_identity hG (C.ρ ^ 3) (n := 3) (by norm_num) hpow3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← pow_mul] at hm'
  have hmem0 : ∑ a : Fin 11, (if ((0 : ℕ) : ZMod 9) ∈ C.S a a then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => by
      have := C.zero_notMem_S a
      simp [this]
  have hmem6 : ∑ a : Fin 11, (if ((6 : ℕ) : ZMod 9) ∈ C.S a a then 1 else 0) =
      ∑ a : Fin 11, (if ((3 : ℕ) : ZMod 9) ∈ C.S a a then 1 else 0) :=
    Finset.sum_congr rfl fun a _ => by
      have e : ((6 : ℕ) : ZMod 9) ∈ C.S a a ↔ ((3 : ℕ) : ZMod 9) ∈ C.S a a := by
        rw [C.mem_S_neg a a ((3 : ℕ) : ZMod 9)]
        have h63 : -((3 : ℕ) : ZMod 9) = ((6 : ℕ) : ZMod 9) := by decide
        rw [h63]
      simp only [e]
  have hm3 := C.card_moved_pow 3
  have hm6 := C.card_moved_pow 6
  have hm0 := C.card_moved_pow 0
  rw [hmem0] at hm0
  rw [hmem6] at hm6
  have hdiag := diag_nine hG C hfix
  have hle : 2 * ∑ a : Fin 11, (if ((3 : ℕ) : ZMod 9) ∈ C.S a a then 1 else 0) ≤
      ∑ a : Fin 11, C.R a a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h3 : ((3 : ℕ) : ZMod 9) ∈ C.S a a
    · have hpos : 0 < C.R a a := Finset.card_pos.mpr ⟨_, h3⟩
      rcases hdiag a with h | h <;> simp only [h3, ↓reduceIte] <;> omega
    · simp only [h3, ↓reduceIte]
      omega
  have hupper : ∑ a : Fin 11, C.R a a ≤ 22 := by
    have : ∑ a : Fin 11, C.R a a ≤ ∑ _a : Fin 11, 2 :=
      Finset.sum_le_sum fun a _ => by rcases hdiag a with h | h <;> omega
    simpa using this
  have heven : Even (∑ a : Fin 11, C.R a a) :=
    Finset.even_sum _ fun a _ => even_R_self_nine C a
  obtain ⟨k, hk⟩ := heven
  have h3z := hz 3 (by norm_num) (by norm_num)
  have h6z := hz 6 (by norm_num) (by norm_num)
  simp only [Nat.reduceMul] at hm'
  rw [hm0, hm3, hm6, h0, h3z, h6z] at hm'
  omega

theorem nine_orbit_matrix (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 9) :
    ∃ R : Fin 11 → Fin 11 → ℕ,
      (∀ s t, R s t = R t s) ∧
      (∀ s, ∑ t, R s t = 14) ∧
      (∀ s t, ∑ k, R s k * R t k + R s t = if s = t then 30 else 18) ∧
      (∀ s, R s s = 0 ∨ R s s = 2) ∧
      ∑ s, R s s = 16 := by
  obtain ⟨C, hC, hfix⟩ := exists_chart_nine hG σ hσ
  subst hC
  refine ⟨fun a b => C.R a b, C.R_comm, ?_, ?_, diag_nine hG C hfix, trace_nine hG C hσ hfix⟩
  · intro s
    have h := C.sum_R hG s
    rw [C.fixNb_of_empty hfix] at h
    exact h
  · intro s t
    have h := C.quadratic hG s t
    rw [C.fixCommon_of_empty hfix] at h
    split_ifs at h ⊢ <;> omega

end NineOrbits

end Conway99
