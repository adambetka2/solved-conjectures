module

public import Conway99.DihedralLines

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

structure SumData (R : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ) : Prop where
  symm : ∀ a b, R a b = R b a
  leE : E ≤ 1
  row : ∀ a, ∑ b, R a b + T a = 14
  quad : ∀ a b, ∑ c, R a c * R b c + R a b + 2 * (T a * T b) = 12 + if a = b then 12 else 0
  cross : ∀ a, ∑ c, R a c * T c + (2 * E + 1) * T a = 6
  sumT : ∑ a, T a + E = 7
  sqT : ∑ a, T a * T a + 3 * E = 9
  diag : ∀ a, R a a = T a ∨ R a a = T a + 2

section SumAlgebra

variable {P M R : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} {E : ℕ}

theorem PairData.sumData (h : PairData P M T E) : SumData (fun a b => P a b + M a b) T E := by
  refine
    { symm := fun a b => ?_
      leE := h.leE
      row := fun a => h.row a
      quad := fun a b => ?_
      cross := fun a => ?_
      sumT := h.sumT
      sqT := h.sqT
      diag := fun a => ?_ }
  · show P a b + M a b = P b a + M b a
    rw [h.symmP a b, h.symmM a b]
  · show ∑ c, (P a c + M a c) * (P b c + M b c) + (P a b + M a b) + 2 * (T a * T b) =
      12 + if a = b then 12 else 0
    have e : ∀ c, (P a c + M a c) * (P b c + M b c) =
        (P a c * P b c + M a c * M b c) + (P a c * M b c + M a c * P b c) := fun c => by ring
    rw [Finset.sum_congr rfl (fun c _ => e c), Finset.sum_add_distrib]
    have h1 := h.quadP a b
    have h2 := h.quadM a b
    omega
  · show ∑ c, (P a c + M a c) * T c + (2 * E + 1) * T a = 6
    rw [Finset.sum_congr rfl (fun c _ => add_mul (P a c) (M a c) (T c))]
    exact h.cross a
  · show P a a + M a a = T a ∨ P a a + M a a = T a + 2
    rw [h.diagM a]
    rcases h.diagP a with h0 | h2
    · left
      omega
    · right
      omega

theorem SumData.zero_row (h : SumData R T 0) :
    ∃ z, T z = 2 ∧ R z z = 2 ∧ (∀ c, c ≠ z → T c ≤ 1) ∧ (∀ c, T c = 1 → R z c = 0) ∧
      ∀ c, T c = 0 → R z c = 1 := by
  have hsum := h.sumT
  have hsq := h.sqT
  obtain ⟨z, hz⟩ : ∃ z, 2 ≤ T z := by
    by_contra hcon
    push Not at hcon
    have heq : ∑ c, T c * T c = ∑ c, T c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have h1 := hcon c
      rcases Nat.lt_or_ge (T c) 1 with h0 | h1'
      · have hT : T c = 0 := by omega
        rw [hT]
      · have hT : T c = 1 := by omega
        rw [hT]
    omega
  have e1 := Finset.add_sum_erase univ (fun c => T c) (mem_univ z)
  have e2 := Finset.add_sum_erase univ (fun c => T c * T c) (mem_univ z)
  have hle : ∀ c ∈ univ.erase z, T c ≤ T c * T c := fun c _ => Nat.le_mul_self (T c)
  have hsle := Finset.sum_le_sum hle
  have hq := Nat.mul_le_mul hz (le_refl (T z))
  have hTz : T z = 2 := by omega
  rw [hTz] at e1 e2
  have hS : ∑ c ∈ univ.erase z, T c = ∑ c ∈ univ.erase z, T c * T c := by omega
  have hA := (Finset.sum_eq_sum_iff_of_le hle).mp hS
  have hT1 : ∀ c, c ≠ z → T c ≤ 1 := by
    intro c hc
    have heq := hA c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)
    by_contra hcon
    have h2' : 2 ≤ T c := by omega
    have h3 := Nat.mul_le_mul h2' (le_refl (T c))
    omega
  have hcr := h.cross z
  have e3 := Finset.add_sum_erase univ (fun c => R z c * T c) (mem_univ z)
  simp only [hTz] at hcr e3
  have hRzz : R z z = 2 := by
    rcases h.diag z with hd | hd <;> rw [hTz] at hd <;> omega
  have hz3 : ∑ c ∈ univ.erase z, R z c * T c = 0 := by omega
  have hB := Finset.sum_eq_zero_iff.mp hz3
  have hzero : ∀ c, T c = 1 → R z c = 0 := by
    intro c hT
    have hc : c ≠ z := by
      intro e
      rw [e, hTz] at hT
      exact absurd hT (by norm_num)
    have hb := hB c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)
    rw [hT, mul_one] at hb
    exact hb
  refine ⟨z, hTz, hRzz, hT1, hzero, ?_⟩
  have hrow := h.row z
  have hquad := h.quad z z
  have e4 := Finset.add_sum_erase univ (fun c => R z c) (mem_univ z)
  have e5 := Finset.add_sum_erase univ (fun c => R z c * R z c) (mem_univ z)
  simp only [↓reduceIte, hTz, hRzz] at hrow hquad e4 e5
  have hle2 : ∀ c ∈ univ.erase z, R z c ≤ R z c * R z c := fun c _ => Nat.le_mul_self (R z c)
  have hS2 : ∑ c ∈ univ.erase z, R z c = ∑ c ∈ univ.erase z, R z c * R z c := by omega
  have hC := (Finset.sum_eq_sum_iff_of_le hle2).mp hS2
  have hR1 : ∀ c, c ≠ z → R z c ≤ 1 := by
    intro c hc
    have heq := hC c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)
    by_contra hcon
    have h2' : 2 ≤ R z c := by omega
    have h3 := Nat.mul_le_mul h2' (le_refl (R z c))
    omega
  have hle3 : ∀ c ∈ univ.erase z, R z c + T c ≤ 1 := by
    intro c hmem
    have hc : c ≠ z := (Finset.mem_erase.mp hmem).1
    have ht := hT1 c hc
    have hr := hR1 c hc
    rcases Nat.lt_or_ge (T c) 1 with h0 | h1
    · omega
    · have hz0 := hzero c (by omega)
      omega
  have hc15 : ∑ c ∈ (univ : Finset (Fin 16)).erase z, (1 : ℕ) = 15 := by
    simp [Finset.card_erase_of_mem]
  have hS3 : ∑ c ∈ univ.erase z, (R z c + T c) = ∑ c ∈ univ.erase z, (1 : ℕ) := by
    rw [Finset.sum_add_distrib, hc15]
    omega
  have hD := (Finset.sum_eq_sum_iff_of_le hle3).mp hS3
  intro c hT
  have hc : c ≠ z := by
    intro e
    rw [e, hTz] at hT
    exact absurd hT (by norm_num)
  have hd := hD c (Finset.mem_erase.mpr ⟨hc, mem_univ c⟩)
  omega

end SumAlgebra

section SumStatement

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exists_sumData_zero (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (R : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), SumData R T 0 := by
  obtain ⟨P, M, T, hp, -⟩ := exists_pairData_zero hG a c ha hc
  exact ⟨_, T, hp.sumData⟩

theorem card_aut_le_three_of_sumData_zero_false (hG : IsConway99 G)
    (hno : ∀ (R : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), ¬ SumData R T 0) :
    Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_pairData_zero_false hG fun _ _ T hp _ => hno _ T hp.sumData

end SumStatement

end Conway99
