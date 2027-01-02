module

public import Conway99.DihedralOrbits

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

theorem sum_involution_split (π : Fin 33 → Fin 33) (p : Fin 33) (hinv : ∀ i, π (π i) = i)
    (hfix : ∀ i, π i = i ↔ i = p) :
    ∃ f : Fin 16 → Fin 33, Function.Injective f ∧ (∀ a, f a ≠ p) ∧ (∀ a b, f a ≠ π (f b)) ∧
      ∀ F : Fin 33 → ℕ, ∑ j, F j = F p + ∑ a, (F (f a) + F (π (f a))) := by
  classical
  obtain ⟨S, hmemS⟩ : ∃ S : Finset (Fin 33), ∀ j, j ∈ S ↔ j < π j :=
    ⟨univ.filter fun j => j < π j, fun j => by simp⟩
  have hπp : π p = p := (hfix p).mpr rfl
  have hπinj : Function.Injective π := by
    intro i j h
    have h1 := congrArg π h
    rwa [hinv, hinv] at h1
  have hpS : p ∉ S := by
    intro h
    rw [hmemS, hπp] at h
    exact lt_irrefl _ h
  have hsplit : ∀ F : Fin 33 → ℕ, ∑ j, F j = F p + (∑ j ∈ S, F j + ∑ j ∈ S, F (π j)) := by
    intro F
    have hdisj : Disjoint S (S.image π) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
      rw [hmemS] at hj hi
      rw [hinv] at hj
      exact lt_asymm hi hj
    have hp : p ∉ S ∪ S.image π := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hpS h
      · obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp h
        have h1 : π (π i) = π p := congrArg π hip
        rw [hinv, hπp] at h1
        rw [h1] at hi
        exact hpS hi
    have huniv : (univ : Finset (Fin 33)) = insert p (S ∪ S.image π) := by
      ext j
      simp only [mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, true_iff]
      by_cases hj : j = p
      · exact Or.inl hj
      · right
        have hne : π j ≠ j := fun h => hj ((hfix j).mp h)
        rcases lt_or_gt_of_ne hne with h | h
        · right
          exact ⟨π j, (hmemS _).mpr (by rw [hinv]; exact h), hinv j⟩
        · left
          exact (hmemS j).mpr h
    rw [huniv, Finset.sum_insert hp, Finset.sum_union hdisj,
      Finset.sum_image (fun i _ j _ h => hπinj h)]
  have hcard : S.card = 16 := by
    have h := hsplit (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    omega
  have hmem : ∀ a, S.orderEmbOfFin hcard a ∈ S := fun a => Finset.orderEmbOfFin_mem S hcard a
  have hsum : ∀ g : Fin 33 → ℕ, ∑ j ∈ S, g j = ∑ a, g (S.orderEmbOfFin hcard a) := by
    intro g
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S hcard]
    rw [Finset.sum_map]
    rfl
  refine ⟨S.orderEmbOfFin hcard, (S.orderEmbOfFin hcard).injective, ?_, ?_, ?_⟩
  · intro a h
    have h1 := hmem a
    rw [h] at h1
    exact hpS h1
  · intro a b h
    have h1 := (hmemS _).mp (hmem a)
    have h2 := (hmemS _).mp (hmem b)
    rw [h, hinv] at h1
    exact lt_asymm h1 h2
  · intro F
    rw [hsplit F, hsum F, hsum (fun j => F (π j)), ← Finset.sum_add_distrib]

structure PairData (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ) : Prop where
  symmP : ∀ a b, P a b = P b a
  symmM : ∀ a b, M a b = M b a
  leE : E ≤ 1
  row : ∀ a, ∑ b, (P a b + M a b) + T a = 14
  quadP : ∀ a b, ∑ c, (P a c * P b c + M a c * M b c) + P a b + T a * T b =
    6 + if a = b then 12 else 0
  quadM : ∀ a b, ∑ c, (P a c * M b c + M a c * P b c) + M a b + T a * T b = 6
  cross : ∀ a, ∑ c, (P a c * T c + M a c * T c) + (2 * E + 1) * T a = 6
  sumT : ∑ a, T a + E = 7
  sqT : ∑ a, T a * T a + 3 * E = 9
  diagP : ∀ a, P a a = 0 ∨ P a a = 2
  diagM : ∀ a, M a a = T a

theorem DihedralData.pairData_trace {N : Fin 33 → Fin 33 → ℕ} {π : Fin 33 → Fin 33}
    {p : Fin 33} (h : DihedralData N π p) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E ∧
      ∑ i, N i i = 2 * E + 2 * ∑ a, P a a ∧ N p p = 2 * E := by
  obtain ⟨f, hinj, hfp, hfπ, hsum⟩ := sum_involution_split π p h.invol h.fixed
  have hπp : π p = p := (h.fixed p).mpr rfl
  have hswap : ∀ i j, N (π i) j = N i (π j) := by
    intro i j
    have h1 := h.equiv i (π j)
    rw [h.invol] at h1
    exact h1
  have hNπp : ∀ i, N (π i) p = N i p := by
    intro i
    have h1 := h.equiv i p
    rw [hπp] at h1
    exact h1
  have e1 : ∀ c, N p (f c) = N (f c) p := fun c => h.symm _ _
  have e2 : ∀ c, N p (π (f c)) = N (f c) p := fun c => by rw [h.symm, hNπp]
  obtain ⟨E, hE, hE1⟩ : ∃ E, N p p = 2 * E ∧ E ≤ 1 := by
    rcases h.diag p with h0 | h2
    · exact ⟨0, h0, Nat.zero_le 1⟩
    · exact ⟨1, h2, le_refl 1⟩
  refine ⟨fun a b => N (f a) (f b), fun a b => N (f a) (π (f b)), fun a => N (f a) p, E, ?_, ?_,
    hE⟩
  swap
  · show ∑ i, N i i = 2 * E + 2 * ∑ a, N (f a) (f a)
    rw [hsum, hE]
    simp only [h.equiv, Finset.sum_add_distrib]
    omega
  refine
    { symmP := fun a b => h.symm _ _
      symmM := fun a b => ?_
      leE := hE1
      row := fun a => ?_
      quadP := fun a b => ?_
      quadM := fun a b => ?_
      cross := fun a => ?_
      sumT := ?_
      sqT := ?_
      diagP := fun a => h.diag (f a)
      diagM := fun a => h.flip (f a) }
  · show N (f a) (π (f b)) = N (f b) (π (f a))
    rw [h.symm (f b) (π (f a)), hswap]
  · show ∑ b, (N (f a) (f b) + N (f a) (π (f b))) + N (f a) p = 14
    have h1 := h.row (f a)
    rw [hsum] at h1
    omega
  · show ∑ c, (N (f a) (f c) * N (f b) (f c) + N (f a) (π (f c)) * N (f b) (π (f c))) +
        N (f a) (f b) + N (f a) p * N (f b) p = 6 + if a = b then 12 else 0
    have h1 := h.quad (f a) (f b)
    rw [hsum] at h1
    simp only [hinj.eq_iff] at h1
    omega
  · show ∑ c, (N (f a) (f c) * N (f b) (π (f c)) + N (f a) (π (f c)) * N (f b) (f c)) +
        N (f a) (π (f b)) + N (f a) p * N (f b) p = 6
    have h1 := h.quad (f a) (π (f b))
    rw [hsum] at h1
    simp only [hfπ a b, ↓reduceIte, h.equiv, hNπp, hswap] at h1
    omega
  · show ∑ c, (N (f a) (f c) * N (f c) p + N (f a) (π (f c)) * N (f c) p) +
        (2 * E + 1) * N (f a) p = 6
    have h1 := h.quad (f a) p
    rw [hsum] at h1
    simp only [hfp a, ↓reduceIte, e1, e2] at h1
    rw [hE] at h1
    interval_cases E <;> omega
  · show ∑ a, N (f a) p + E = 7
    have h1 := h.row p
    rw [hsum] at h1
    simp only [e1, e2, Finset.sum_add_distrib] at h1
    omega
  · show ∑ a, N (f a) p * N (f a) p + 3 * E = 9
    have h1 := h.quad p p
    rw [hsum] at h1
    simp only [↓reduceIte, e1, e2, Finset.sum_add_distrib] at h1
    rw [hE] at h1
    interval_cases E <;> omega

theorem DihedralData.pairData {N : Fin 33 → Fin 33 → ℕ} {π : Fin 33 → Fin 33} {p : Fin 33}
    (h : DihedralData N π p) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E := by
  obtain ⟨P, M, T, E, hp, -⟩ := h.pairData_trace
  exact ⟨P, M, T, E, hp⟩

section PairStatement

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem exists_pairData (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E := by
  obtain ⟨N, π, p, h⟩ := exists_dihedralData hG a c ha hc
  exact h.pairData

theorem card_aut_le_three_of_pairData_false (hG : IsConway99 G)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), ¬ PairData P M T E) :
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
    obtain ⟨P, M, T, E, h⟩ := exists_pairData hG a c ha hc
    exact hno P M T E h
  have h45 : Nat.card (SimpleGraph.Aut G) ≠ 4 ∧ Nat.card (SimpleGraph.Aut G) ≠ 5 := by
    constructor <;> intro h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  omega

end PairStatement

end Conway99
