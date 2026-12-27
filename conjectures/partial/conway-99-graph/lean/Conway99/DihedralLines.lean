module

public import Conway99.FixedTriangles

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section AdjacentCase

variable {P M : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ}

theorem le_one_of_sq_add_sq {x y : ℕ} (h : x * x + y * y = x + y) : x ≤ 1 ∧ y ≤ 1 := by
  have hx := Nat.le_mul_self x
  have hy := Nat.le_mul_self y
  constructor
  · by_contra hcon
    have h2 : 2 ≤ x := by omega
    have h3 := Nat.mul_le_mul h2 (le_refl x)
    omega
  · by_contra hcon
    have h2 : 2 ≤ y := by omega
    have h3 := Nat.mul_le_mul h2 (le_refl y)
    omega

theorem PairData.sum_diag_even {E : ℕ} (h : PairData P M T E) :
    ∑ a, P a a = 2 * ∑ a, P a a / 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases h.diagP a with h0 | h2 <;> omega

theorem PairData.t_le_one (h : PairData P M T 1) (a : Fin 16) : T a ≤ 1 := by
  have h1 := h.sumT
  have h2 := h.sqT
  have hle : ∀ c ∈ (univ : Finset (Fin 16)), T c ≤ T c * T c := fun c _ => Nat.le_mul_self (T c)
  have hsum : ∑ c, T c = ∑ c, T c * T c := by omega
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum a (mem_univ a)
  by_contra hcon
  have h2' : 2 ≤ T a := by omega
  have h3 := Nat.mul_le_mul h2' (le_refl (T a))
  omega

theorem PairData.forced_row (h : PairData P M T 1) {a : Fin 16} (hTa : T a = 1)
    (hPa : P a a = 2) :
    (∀ c, c ≠ a → P a c ≤ 1 ∧ M a c ≤ 1 ∧ P a c * M a c = 0) ∧
      (∀ c, c ≠ a → T c = 1 → P a c = 0 ∧ M a c = 0) ∧
      ∀ c, T c = 0 → P a c + M a c = 1 := by
  have hMa : M a a = 1 := by rw [h.diagM, hTa]
  have hrow := h.row a
  have hqP := h.quadP a a
  have hqM := h.quadM a a
  have hcr := h.cross a
  have hsT := h.sumT
  simp only [↓reduceIte, hPa, hMa, hTa] at hrow hqP hqM hcr
  have e1 := Finset.add_sum_erase univ (fun c => P a c + M a c) (mem_univ a)
  have e2 := Finset.add_sum_erase univ (fun c => P a c * P a c + M a c * M a c) (mem_univ a)
  have e3 := Finset.add_sum_erase univ (fun c => P a c * M a c + M a c * P a c) (mem_univ a)
  have e4 := Finset.add_sum_erase univ (fun c => P a c * T c + M a c * T c) (mem_univ a)
  have e5 := Finset.add_sum_erase univ (fun c => T c) (mem_univ a)
  simp only [hPa, hMa, hTa] at e1 e2 e3 e4 e5
  have hS : ∑ c ∈ univ.erase a, (P a c + M a c) =
      ∑ c ∈ univ.erase a, (P a c * P a c + M a c * M a c) := by omega
  have hle : ∀ c ∈ univ.erase a, P a c + M a c ≤ P a c * P a c + M a c * M a c := fun c _ =>
    Nat.add_le_add (Nat.le_mul_self _) (Nat.le_mul_self _)
  have hA := (Finset.sum_eq_sum_iff_of_le hle).mp hS
  have hz3 : ∑ c ∈ univ.erase a, (P a c * M a c + M a c * P a c) = 0 := by omega
  have hB := Finset.sum_eq_zero_iff.mp hz3
  have hz4 : ∑ c ∈ univ.erase a, (P a c * T c + M a c * T c) = 0 := by omega
  have hC := Finset.sum_eq_zero_iff.mp hz4
  have hfirst : ∀ c, c ≠ a → P a c ≤ 1 ∧ M a c ≤ 1 ∧ P a c * M a c = 0 := by
    intro c hc
    have hmem : c ∈ univ.erase a := Finset.mem_erase.mpr ⟨hc, mem_univ c⟩
    obtain ⟨hp, hm⟩ := le_one_of_sq_add_sq (hA c hmem).symm
    have hb := hB c hmem
    exact ⟨hp, hm, by omega⟩
  have hsecond : ∀ c, c ≠ a → T c = 1 → P a c = 0 ∧ M a c = 0 := by
    intro c hc hT
    have hmem : c ∈ univ.erase a := Finset.mem_erase.mpr ⟨hc, mem_univ c⟩
    have hc4 := hC c hmem
    rw [hT] at hc4
    constructor <;> omega
  refine ⟨hfirst, hsecond, ?_⟩
  have hle2 : ∀ c ∈ univ.erase a, P a c + M a c + T c ≤ 1 := by
    intro c hmem
    have hc : c ≠ a := (Finset.mem_erase.mp hmem).1
    have ht := h.t_le_one c
    obtain ⟨hp, hm, hpm⟩ := hfirst c hc
    rcases Nat.lt_or_ge (T c) 1 with h0 | h1
    · rcases Nat.mul_eq_zero.mp hpm with hz | hz <;> omega
    · obtain ⟨hp0, hm0⟩ := hsecond c hc (by omega)
      omega
  have hc15 : ∑ c ∈ (univ : Finset (Fin 16)).erase a, (1 : ℕ) = 15 := by
    simp [Finset.card_erase_of_mem]
  have hS2 : ∑ c ∈ univ.erase a, (P a c + M a c + T c) = ∑ c ∈ univ.erase a, (1 : ℕ) := by
    rw [Finset.sum_add_distrib, hc15]
    omega
  have hD := (Finset.sum_eq_sum_iff_of_le hle2).mp hS2
  intro c hT
  have hc : c ≠ a := by
    intro e
    rw [e, hTa] at hT
    exact absurd hT (by norm_num)
  have hd := hD c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)
  omega

theorem PairData.even_row (h : PairData P M T 1) {b : Fin 16} (hTb : T b = 0)
    (hPb : P b b = 2) :
    (∀ c, c ≠ b → P b c ≤ 1 ∧ M b c ≤ 1) ∧ ∑ c, P b c * M b c = 3 ∧
      ∑ c, (P b c * T c + M b c * T c) = 6 := by
  have hMb : M b b = 0 := by rw [h.diagM, hTb]
  have hrow := h.row b
  have hqP := h.quadP b b
  have hqM := h.quadM b b
  have hcr := h.cross b
  simp only [↓reduceIte, hPb, hMb, hTb] at hrow hqP hqM hcr
  have e1 := Finset.add_sum_erase univ (fun c => P b c + M b c) (mem_univ b)
  have e2 := Finset.add_sum_erase univ (fun c => P b c * P b c + M b c * M b c) (mem_univ b)
  simp only [hPb, hMb] at e1 e2
  have hS : ∑ c ∈ univ.erase b, (P b c + M b c) =
      ∑ c ∈ univ.erase b, (P b c * P b c + M b c * M b c) := by omega
  have hle : ∀ c ∈ univ.erase b, P b c + M b c ≤ P b c * P b c + M b c * M b c := fun c _ =>
    Nat.add_le_add (Nat.le_mul_self _) (Nat.le_mul_self _)
  have hA := (Finset.sum_eq_sum_iff_of_le hle).mp hS
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact le_one_of_sq_add_sq (hA c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)).symm
  · have hcomm : ∑ c, M b c * P b c = ∑ c, P b c * M b c :=
      Finset.sum_congr rfl fun c _ => Nat.mul_comm _ _
    rw [Finset.sum_add_distrib, hcomm] at hqM
    omega
  · omega

theorem PairData.one_false (h : PairData P M T 1)
    (hk : 1 + ∑ a, P a a = 6 ∨ 1 + ∑ a, P a a = 27) : False := by
  have hT1 := h.t_le_one
  have hsumT : ∑ c, T c = 6 := by
    have := h.sumT
    omega
  have hev := h.sum_diag_even
  have hP26 : ∑ a, P a a = 26 := by omega
  have hX : 6 ≤ ∑ c, T c * P c c := by
    have hle : ∑ c, (T c * 2 + P c c) ≤ ∑ c, (T c * P c c + 2) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := hT1 c
      rcases h.diagP c with h0 | h2
      · rw [h0]
        omega
      · rw [h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsumT, hP26] at hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨a, hTa, hPa⟩ : ∃ a, T a = 1 ∧ P a a = 2 := by
    by_contra hcon
    push Not at hcon
    have hz : ∑ c, T c * P c c = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have h1 := hT1 c
      rcases Nat.lt_or_ge (T c) 1 with h0 | h1'
      · have hT : T c = 0 := by omega
        rw [hT, zero_mul]
      · have hT : T c = 1 := by omega
        rcases h.diagP c with h0 | h2
        · rw [h0, mul_zero]
        · exact absurd h2 (hcon c hT)
    omega
  obtain ⟨b, hTb, hPb⟩ : ∃ b, T b = 0 ∧ P b b = 2 := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ c, P c c ≤ ∑ c, T c * 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := hT1 c
      rcases Nat.lt_or_ge (T c) 1 with h0 | h1'
      · have hT : T c = 0 := by omega
        rcases h.diagP c with h0' | h2
        · omega
        · exact absurd h2 (hcon c hT)
      · rcases h.diagP c with h0' | h2 <;> omega
    rw [← Finset.sum_mul, hsumT, hP26] at hle
    omega
  obtain ⟨hA1, -, hA3⟩ := h.forced_row hTa hPa
  obtain ⟨hB1, hB2, hB3⟩ := h.even_row hTb hPb
  have hab : a ≠ b := by
    intro e
    rw [e, hTb] at hTa
    exact absurd hTa (by norm_num)
  have hba : b ≠ a := Ne.symm hab
  have hMaa : M a a = 1 := by rw [h.diagM, hTa]
  have hMbb : M b b = 0 := by rw [h.diagM, hTb]
  have hW : ∑ c, T c * (P b c * M b c) ≤ 1 := by
    have hle : ∑ c, (4 * (T c * (P b c * M b c)) + T c * P c c) ≤
        ∑ c, 2 * (P b c * T c + M b c * T c) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := hT1 c
      rcases Nat.lt_or_ge (T c) 1 with h0 | h1'
      · have hT : T c = 0 := by omega
        rw [hT]
        omega
      · have hT : T c = 1 := by omega
        have hcb : c ≠ b := by
          intro e
          rw [e, hTb] at hT
          exact absurd hT (by norm_num)
        obtain ⟨hp1, hm1⟩ := hB1 c hcb
        have hz1 : P b c * M b c ≤ P b c * 1 := Nat.mul_le_mul_left _ hm1
        have hz2 : P b c * M b c ≤ 1 * M b c := Nat.mul_le_mul_right _ hp1
        rcases h.diagP c with h0' | h2
        · rw [hT, h0']
          omega
        · obtain ⟨hc1, -, hc3⟩ := h.forced_row hT h2
          have hs := hc3 b hTb
          have hz := (hc1 b (Ne.symm hcb)).2.2
          rw [h.symmP c b, h.symmM c b] at hs hz
          rw [hT, h2, hz]
          omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hB3] at hle
    omega
  have hpab := hA3 b hTb
  have hqP := h.quadP a b
  have hqM := h.quadM a b
  simp only [hab, ↓reduceIte, hTa, hTb] at hqP hqM
  have s1 := h.symmP b a
  have s2 := h.symmM b a
  have key : ∀ u v : ℕ,
      ∑ c : Fin 16, ((if c = a then u else 0) + (if c = b then v else 0)) = u + v := by
    intro u v
    rw [Finset.sum_add_distrib]
    simp
  have hXle : ∑ c, (P b c * M b c + ((if c = a then 2 * P a b + M a b else 0) +
      (if c = b then 2 * P a b else 0))) ≤
      ∑ c, (P a c * P b c + M a c * M b c + T c * (P b c * M b c)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hca : c = a
    · rw [hca]
      simp only [↓reduceIte, hab, hPa, hMaa, hTa, s1, s2]
      omega
    · by_cases hcb : c = b
      · rw [hcb]
        simp only [↓reduceIte, hba, hPb, hMbb, hTb]
        omega
      · simp only [hca, hcb, ↓reduceIte]
        have hT0 : T c = 0 ∨ T c = 1 := by
          have := hT1 c
          omega
        rcases hT0 with hT | hT
        · have hs := hA3 c hT
          obtain ⟨hp1, hm1⟩ := hB1 c hcb
          have hz1 : P b c * M b c ≤ P b c * 1 := Nat.mul_le_mul_left _ hm1
          have hz2 : P b c * M b c ≤ 1 * M b c := Nat.mul_le_mul_right _ hp1
          have hcase : (P a c = 1 ∧ M a c = 0) ∨ (P a c = 0 ∧ M a c = 1) := by omega
          rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2, hT]
            omega
          · rw [e1, e2, hT]
            omega
        · rw [hT]
          omega
  have hYle : ∑ c, (P b c * M b c + ((if c = a then 2 * M a b + P a b else 0) +
      (if c = b then 2 * M a b else 0))) ≤
      ∑ c, (P a c * M b c + M a c * P b c + T c * (P b c * M b c)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hca : c = a
    · rw [hca]
      simp only [↓reduceIte, hab, hPa, hMaa, hTa, s1, s2]
      omega
    · by_cases hcb : c = b
      · rw [hcb]
        simp only [↓reduceIte, hba, hPb, hMbb, hTb]
        omega
      · simp only [hca, hcb, ↓reduceIte]
        have hT0 : T c = 0 ∨ T c = 1 := by
          have := hT1 c
          omega
        rcases hT0 with hT | hT
        · have hs := hA3 c hT
          obtain ⟨hp1, hm1⟩ := hB1 c hcb
          have hz1 : P b c * M b c ≤ P b c * 1 := Nat.mul_le_mul_left _ hm1
          have hz2 : P b c * M b c ≤ 1 * M b c := Nat.mul_le_mul_right _ hp1
          have hcase : (P a c = 1 ∧ M a c = 0) ∨ (P a c = 0 ∧ M a c = 1) := by omega
          rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [e1, e2, hT]
            omega
          · rw [e1, e2, hT]
            omega
        · rw [hT]
          omega
  rw [Finset.sum_add_distrib, key, hB2, Finset.sum_add_distrib] at hXle hYle
  omega

end AdjacentCase

section LinesStatement

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exists_pairData_zero (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), PairData P M T 0 ∧ ∑ a, P a a = 6 := by
  obtain ⟨P, M, T, E, hp, hk⟩ := exists_pairData_lines hG a c ha hc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp.leE with rfl | rfl
  · refine ⟨P, M, T, hp, ?_⟩
    have hev := hp.sum_diag_even
    omega
  · exact (hp.one_false hk).elim

theorem not_adj_fixed_of_order_two_three (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) (u : V) (hu : a u = u) : ¬ G.Adj u (c u) := by
  intro hadj
  obtain ⟨C, π, p, hact, hfull, hfixed, h⟩ := exists_dihedralChart hG a c ha hc
  obtain ⟨e, he⟩ := hfixed u hu
  have h1 : (1 : ZMod 3) ∈ C.S p p := by
    have hadj' : G.Adj (C.Ψ (p, e)) (C.Ψ (p, e + 1)) := by
      rw [← C.shift p e 1, hact, threeAct_one, he]
      exact hadj
    have h2 := (C.adj_iff_sub_mem p p e (e + 1)).mp hadj'
    rwa [add_sub_cancel_left] at h2
  have hNpp : C.R p p = 2 := by
    have h3 := card_neg_closed_three_eq (C.S p p) (C.zero_notMem_S p)
      (fun t => C.mem_S_neg p p t)
    simp only [h1, ↓reduceIte] at h3
    exact h3
  have hlines := dihedralChart_sum_diag hG a c ha hc C hact hfull
  obtain ⟨P, M, T, E, hp, htr, hE⟩ := h.pairData_trace
  have hE1 : E = 1 := by omega
  subst hE1
  exact hp.one_false (by omega)

theorem not_adj_fixed_of_involutions (hG : IsConway99 G) (a₁ a₂ : SimpleGraph.Aut G)
    (h₁ : orderOf a₁ = 2) (h₂ : orderOf a₂ = 2) (hne : a₁ ≠ a₂) (u₁ u₂ : V)
    (hu₁ : a₁ u₁ = u₁) (hu₂ : a₂ u₂ = u₂) : ¬ G.Adj u₁ u₂ := by
  have h1sq : a₁ * a₁ = 1 := by
    rw [← pow_two, ← h₁]
    exact pow_orderOf_eq_one a₁
  have h2sq : a₂ * a₂ = 1 := by
    rw [← pow_two, ← h₂]
    exact pow_orderOf_eq_one a₂
  have h11 : ∀ v, a₁ (a₁ v) = v := fun v =>
    congrArg (fun τ : SimpleGraph.Aut G => τ v) h1sq
  have h22 : ∀ v, a₂ (a₂ v) = v := fun v =>
    congrArg (fun τ : SimpleGraph.Aut G => τ v) h2sq
  have hc : orderOf (a₂ * a₁) = 3 := by
    have hmem := orderOf_mem_three hG (a₂ * a₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      apply hne
      calc a₁ = 1 * a₁ := (one_mul a₁).symm
        _ = (a₂ * a₂) * a₁ := by rw [h2sq]
        _ = a₂ * (a₂ * a₁) := mul_assoc _ _ _
        _ = a₂ := by rw [h, mul_one]
    · exfalso
      have hsq : (a₂ * a₁) * (a₂ * a₁) = 1 := by
        rw [← pow_two, ← h]
        exact pow_orderOf_eq_one _
      have hcomm : a₁ * a₂ = a₂ * a₁ := by
        calc a₁ * a₂ = (a₂ * a₂) * (a₁ * a₂) * (a₁ * a₁) := by
              rw [h2sq, h1sq, one_mul, mul_one]
          _ = a₂ * ((a₂ * a₁) * (a₂ * a₁)) * a₁ := by simp only [mul_assoc]
          _ = a₂ * a₁ := by rw [hsq, mul_one]
      exact hne (eq_of_commuting_involutions hG a₁ a₂ h₁ h₂ hcomm)
    · exact h
  have hcube : (a₂ * a₁) ^ 3 = 1 := by
    rw [← hc]
    exact pow_orderOf_eq_one _
  have hx := apply_apply_apply (a₂ * a₁) hcube u₁
  simp only [SimpleGraph.Aut.mul_apply, hu₁] at hx
  have hx2 : a₂ (a₁ (a₂ u₁)) = a₁ (a₂ u₁) := by
    have e1 := congrArg (fun w => a₂ w) hx
    simp only [h22] at e1
    have e2 := congrArg (fun w => a₁ w) e1
    simp only [h11] at e2
    exact e2
  obtain ⟨hfix1, -, -⟩ := involution_fixed_structure hG a₂ h₂
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfix1
  have hm1 : u₂ ∈ fixedFinset a₂ := mem_filter.mpr ⟨mem_univ _, hu₂⟩
  have hm2 : a₁ (a₂ u₁) ∈ fixedFinset a₂ := mem_filter.mpr ⟨mem_univ _, hx2⟩
  rw [hw] at hm1 hm2
  have hu2eq : u₂ = a₁ (a₂ u₁) := (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
  intro hadj
  rw [hu2eq] at hadj
  have h3 := (a₁.map_rel_iff).mpr hadj
  rw [hu₁, h11] at h3
  apply not_adj_fixed_of_order_two_three hG a₁ (a₂ * a₁) h₁ hc u₁ hu₁
  show G.Adj u₁ (a₂ (a₁ u₁))
  rw [hu₁]
  exact h3

theorem card_aut_le_three_of_pairData_zero_false (hG : IsConway99 G)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ),
      PairData P M T 0 → ∑ a, P a a ≠ 6) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have h1 := card_aut_dvd_six hG
  have hle : Nat.card (SimpleGraph.Aut G) ≤ 6 := Nat.le_of_dvd (by norm_num) h1
  have hpos : 0 < Nat.card (SimpleGraph.Aut G) := Nat.card_pos
  have h6 : Nat.card (SimpleGraph.Aut G) ≠ 6 := by
    intro h6
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := SimpleGraph.Aut G) 2 (by rw [h6]; decide)
    obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := SimpleGraph.Aut G) 3 (by rw [h6]; decide)
    obtain ⟨P, M, T, hp, h6'⟩ := exists_pairData_zero hG a c ha hc
    exact hno P M T hp h6'
  have h45 : Nat.card (SimpleGraph.Aut G) ≠ 4 ∧ Nat.card (SimpleGraph.Aut G) ≠ 5 := by
    constructor <;> intro h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  omega

end LinesStatement

end Conway99
