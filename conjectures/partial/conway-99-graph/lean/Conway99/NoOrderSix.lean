module

public import Conway99.SixSort
public import Conway99.SixCases.Rows
public import Conway99.MathlibAutomorphisms
public import Conway99.InvertedThree

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SixSearch

theorem search_false : dfs 16 [] = false := by
  have h1 : dfs 16 [] = ((step []).any fun r => dfs 15 ([] ++ [r])) := rfl
  have h2 : dfs 15 [row0] = ((step [row0]).any fun r => dfs 14 ([row0] ++ [r])) := rfl
  have h3 : dfs 14 [row0, row1] =
      ((step [row0, row1]).any fun r => dfs 13 ([row0, row1] ++ [r])) := rfl
  rw [h1, step_nil]
  simp only [List.any_cons, List.any_nil, Bool.or_false, List.nil_append]
  rw [h2, step_one]
  simp only [List.any_cons, List.any_nil, Bool.or_false, List.cons_append, List.nil_append]
  rw [h3, step_two, List.any_eq_false]
  intro r hr
  simp only [List.cons_append, List.nil_append]
  rw [third_false r hr]
  exact Bool.false_ne_true

end SixSearch

section NoOrderSix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem SixData.false {R : Fin 16 → Fin 16 → ℕ} {B C : Fin 16 → ℕ} (h : SixData R B C) :
    False := by
  obtain ⟨M, hM⟩ := h.exists_canon
  exact SixSearch.not_canon SixSearch.search_false M hM

theorem orderOf_ne_six (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 6 := by
  intro h6
  obtain ⟨R, B, C, h⟩ := exists_sixData hG σ h6
  exact h.false

theorem orderOf_mem_three (hG : IsConway99 G) (σ : SimpleGraph.Aut G) :
    orderOf σ ∈ ({1, 2, 3} : Finset ℕ) := by
  have h := orderOf_mem hG σ
  have h6 := orderOf_ne_six hG σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

theorem not_commute_of_order_two_three (hG : IsConway99 G) (a b : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hb : orderOf b = 3) : ¬ Commute a b := by
  intro hcomm
  have h := hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; decide)
  rw [ha, hb] at h
  exact orderOf_ne_six hG (a * b) h

theorem not_isCyclic_of_card_six (hG : IsConway99 G) (h6 : Nat.card (SimpleGraph.Aut G) = 6) :
    ¬ IsCyclic (SimpleGraph.Aut G) := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := SimpleGraph.Aut G)
  have h := orderOf_eq_card_of_forall_mem_zpowers hg
  rw [h6] at h
  exact orderOf_ne_six hG g h

theorem conj_eq_inv_of_order_two_three (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) : a * c * a⁻¹ = c⁻¹ := by
  classical
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hc3 : c ^ 3 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have h6 : Nat.card (SimpleGraph.Aut G) = 6 := by
    have h1 := card_aut_dvd_six hG
    have h2 : 2 ∣ Nat.card (SimpleGraph.Aut G) := ha ▸ orderOf_dvd_natCard a
    have h3 : 3 ∣ Nat.card (SimpleGraph.Aut G) := hc ▸ orderOf_dvd_natCard c
    have hle : Nat.card (SimpleGraph.Aut G) ≤ 6 := Nat.le_of_dvd (by norm_num) h1
    have hpos : 0 < Nat.card (SimpleGraph.Aut G) := Nat.card_pos
    omega
  have hidx : (Subgroup.zpowers c).index = 2 := by
    have h1 := Subgroup.card_mul_index (Subgroup.zpowers c)
    rw [Nat.card_zpowers, hc, h6] at h1
    omega
  have hcH : c ∈ Subgroup.zpowers c := Subgroup.mem_zpowers c
  obtain ⟨g, hg⟩ := Subgroup.index_eq_two_iff.mp hidx
  have hx : ∀ b, b ∉ Subgroup.zpowers c → b * g ∈ Subgroup.zpowers c := by
    intro b hb
    rcases hg b with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 hb
  have hgn : g ∉ Subgroup.zpowers c := by
    rcases hg 1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact absurd (Subgroup.one_mem _) h2
    · rwa [one_mul] at h2
  have hginv : g⁻¹ ∉ Subgroup.zpowers c := fun h =>
    hgn (by simpa using (Subgroup.zpowers c).inv_mem h)
  have h1 : g⁻¹ * c ∉ Subgroup.zpowers c := fun h =>
    hginv (by
      have h0 := (Subgroup.zpowers c).mul_mem h ((Subgroup.zpowers c).inv_mem hcH)
      simpa [mul_assoc] using h0)
  have h2 : g⁻¹ * c * g ∈ Subgroup.zpowers c := hx _ h1
  have hmem : a * c * a⁻¹ ∈ Subgroup.zpowers c := by
    by_cases haH : a ∈ Subgroup.zpowers c
    · exact (Subgroup.zpowers c).mul_mem ((Subgroup.zpowers c).mul_mem haH hcH)
        ((Subgroup.zpowers c).inv_mem haH)
    · have h3 : a * g ∈ Subgroup.zpowers c := hx a haH
      have h4 : a * c * a⁻¹ = a * g * (g⁻¹ * c * g) * (a * g)⁻¹ := by group
      rw [h4]
      exact (Subgroup.zpowers c).mul_mem ((Subgroup.zpowers c).mul_mem h3 h2)
        ((Subgroup.zpowers c).inv_mem h3)
  rw [mem_zpowers_iff_mem_range_orderOf, hc] at hmem
  obtain ⟨k, hk, hck⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_range] at hk
  have hc1 : c ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hc
    norm_num at hc
  interval_cases k
  · exfalso
    apply hc1
    have h1 : a * c * a⁻¹ = 1 := by rw [← hck, pow_zero]
    have h2 : c = a⁻¹ * (a * c * a⁻¹) * a := by simp [mul_assoc]
    rw [h2, h1]
    simp
  · exfalso
    have h1 : a * c * a⁻¹ = c := by rw [← hck, pow_one]
    have h2 : a * c = c * a := by
      have h0 := congrArg (fun τ => τ * a) h1
      simpa [mul_assoc] using h0
    exact not_commute_of_order_two_three hG a c ha hc h2
  · rw [← hck]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, hc3]

theorem fixedFinset_eq_empty_of_order_two_three (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) : fixedFinset c = ∅ :=
  fixedFinset_eq_empty_of_inverted hG a c ha hc (conj_eq_inv_of_order_two_three hG a c ha hc)

theorem card_aut_eq_three_of_fixed (hG : IsConway99 G) (c : SimpleGraph.Aut G)
    (hc : orderOf c = 3) (v : V) (hv : c v = v) : Nat.card (SimpleGraph.Aut G) = 3 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have h1 := card_aut_dvd_six hG
  have h3 : 3 ∣ Nat.card (SimpleGraph.Aut G) := hc ▸ orderOf_dvd_natCard c
  have hle : Nat.card (SimpleGraph.Aut G) ≤ 6 := Nat.le_of_dvd (by norm_num) h1
  have hpos : 0 < Nat.card (SimpleGraph.Aut G) := Nat.card_pos
  have h2 : ¬ 2 ∣ Nat.card (SimpleGraph.Aut G) := by
    intro h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := SimpleGraph.Aut G) 2 h2
    have hempty := fixedFinset_eq_empty_of_order_two_three hG a c ha hc
    have hmem : v ∈ fixedFinset c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty v)
  omega

theorem card_aut_le_three_of_commutative (hG : IsConway99 G)
    (hcomm : ∀ a b : SimpleGraph.Aut G, a * b = b * a) : Nat.card (SimpleGraph.Aut G) ≤ 3 := by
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
    exact not_commute_of_order_two_three hG a c ha hc (hcomm a c)
  have h45 : Nat.card (SimpleGraph.Aut G) ≠ 4 ∧ Nat.card (SimpleGraph.Aut G) ≠ 5 := by
    constructor <;> intro h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  omega

theorem orderOf_graphAut_ne_six (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ≠ 6 := by
  rw [← MulEquiv.orderOf_eq (autMulEquiv H).symm σ]
  exact orderOf_ne_six (isConway99_ofMathlib H h) _

theorem orderOf_graphAut_mem_three (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [← MulEquiv.orderOf_eq (autMulEquiv H).symm σ]
  exact orderOf_mem_three (isConway99_ofMathlib H h) _

end NoOrderSix

end Conway99
