module

public import BlockingEnergy.Uniform

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical

namespace BlockingEnergy

def grid (a b : ℤ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico a b

lemma mem_grid {a b : ℤ} {x : Site} : x ∈ grid a b ↔ ∀ i, a ≤ x i ∧ x i < b := by
  simp [grid, Fintype.mem_piFinset]

lemma grid_card {a b : ℤ} (h : a ≤ b) : ((grid a b).card : ℝ) = ((b - a : ℤ) : ℝ) ^ 4 := by
  rw [grid, Fintype.card_piFinset]
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 h)

lemma shift_apply (x c : Site) (L : ℕ) (i : Fin 4) : (x + L • c) i = x i + L * c i := by
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]

def period (L : ℕ) (f : Plaq → ℝ) : Prop := ∀ (c : Site) (x : Site) (d : Fin 4 × Fin 4), f (x + L • c, d) = f (x, d)

noncomputable def torusSum (L : ℕ) (f : Plaq → ℝ) : ℝ := ∑ x ∈ grid 0 L, ∑ d, f (x, d)

lemma window_sum {L : ℕ} (hL : 0 < L) {f : Plaq → ℝ} (hf : period L f) {a b : ℤ} (h : a ≤ b) :
    ∑ p ∈ grid (L * a) (L * b) ×ˢ (Finset.univ : Finset (Fin 4 × Fin 4)), f p =
      ((b - a : ℤ) : ℝ) ^ 4 * torusSum L f := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have s : ((b - a : ℤ) : ℝ) ^ 4 * torusSum L f =
      ∑ z ∈ grid a b ×ˢ grid 0 L, ∑ d, f (z.2, d) := by
    rw [← grid_card h, Finset.sum_product, torusSum]
    change _ = ∑ c ∈ grid a b, ∑ y ∈ grid 0 L, ∑ d, f (y, d)
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [s, Finset.sum_product]
  refine Finset.sum_nbij' (fun x => (fun i => x i / L, fun i => x i % L))
    (fun z => z.2 + L • z.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_grid] at hx
    refine Finset.mem_product.2 ⟨mem_grid.2 fun i => ⟨?_, ?_⟩, mem_grid.2 fun i =>
      ⟨Int.emod_nonneg _ hL'.ne', Int.emod_lt_of_pos _ hL'⟩⟩
    · exact (Int.le_ediv_iff_mul_le hL').2 (by linarith [(hx i).1, mul_comm a (L : ℤ)])
    · exact (Int.ediv_lt_iff_lt_mul hL').2 (by linarith [(hx i).2, mul_comm b (L : ℤ)])
  · rintro ⟨c, r⟩ hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hz
    rw [mem_grid] at h₁ h₂ ⊢
    intro i
    have a₁ := h₁ i
    have a₂ := h₂ i
    rw [shift_apply]
    constructor
    · nlinarith
    · nlinarith
  · intro x _
    funext i
    rw [shift_apply]
    exact Int.emod_add_mul_ediv _ _
  · rintro ⟨c, r⟩ hz
    have h₂ := mem_grid.1 (Finset.mem_product.1 hz).2
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change (r + L • c) i / L = c i
      rw [shift_apply, Int.add_mul_ediv_left _ _ hL'.ne', Int.ediv_eq_zero_of_lt (h₂ i).1 (h₂ i).2, zero_add]
    · change (r + L • c) i % L = r i
      rw [shift_apply, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (h₂ i).1 (h₂ i).2]
  · intro x _
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : x = (fun i => x i % L) + L • fun i => x i / L := funext fun i => by
      rw [shift_apply]
      exact (Int.emod_add_mul_ediv _ _).symm
    conv_lhs => rw [e]
    exact hf _ _ _

theorem torus_transfer {M R L J : ℕ} (hM : 2 ≤ M) (hL : 0 < L) {f g : Plaq → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ p, 0 ≤ f p) (pf : period (L * M ^ J) f) (pg : period L g)
    (h : ∀ Λ : Finset Plaq, ∑ p ∈ Λ, g p ≤ A * ∑ p ∈ reach M R J Λ, f p) :
    torusSum L g ≤ A * torusSum (L * M ^ J) f := by
  have hM₀ : 0 < M ^ J := by positivity
  have hP : 0 < L * M ^ J := by positivity
  have hL' : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hM' : (1 : ℤ) ≤ (M : ℤ) ^ J := by exact_mod_cast hM₀
  have t₀ : 0 ≤ torusSum (L * M ^ J) f :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun d _ => hf _
  have key : ∀ k : ℕ, (k : ℝ) ^ 4 * torusSum L g ≤ (k + 2 * R) ^ 4 * (A * torusSum (L * M ^ J) f) := by
    intro k
    have a := h (grid (L * 0) (L * k) ×ˢ Finset.univ)
    rw [window_sum hL pg (Int.natCast_nonneg k)] at a
    have b : reach M R J (grid (L * 0) (L * k) ×ˢ Finset.univ) ⊆
        grid ((L * M ^ J : ℕ) * (-R)) ((L * M ^ J : ℕ) * (k + R)) ×ˢ Finset.univ := by
      intro q hq
      obtain ⟨p, hp, n⟩ := reach_near hM J _ hq
      have hp' := mem_grid.1 (Finset.mem_product.1 hp).1
      refine Finset.mem_product.2 ⟨mem_grid.2 fun i => ?_, Finset.mem_univ _⟩
      obtain ⟨n₁, n₂⟩ := abs_le.1 (n i)
      obtain ⟨p₁, p₂⟩ := hp' i
      have R₀ : (0 : ℤ) ≤ R := Int.natCast_nonneg R
      have u : (M : ℤ) ^ J * p.1 i ≤ M ^ J * (L * k - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have v : 0 ≤ (M : ℤ) ^ J * p.1 i := mul_nonneg (by linarith) (by linarith)
      have w : (R : ℤ) * M ^ J ≤ L * (R * M ^ J) := le_mul_of_one_le_left (by positivity) hL'
      push_cast
      constructor
      · nlinarith
      · nlinarith
    have c := Finset.sum_le_sum_of_subset_of_nonneg (f := f) b fun _ _ _ => hf _
    rw [window_sum hP pf (by linarith [Int.natCast_nonneg R, Int.natCast_nonneg k])] at c
    have d := a.trans (mul_le_mul_of_nonneg_left c hA)
    push_cast at d
    calc (k : ℝ) ^ 4 * torusSum L g = (k - 0) ^ 4 * torusSum L g := by ring
      _ ≤ _ := d
      _ = _ := by ring
  have lim : Filter.Tendsto (fun k : ℕ => (1 + 2 * (R : ℝ) / k) ^ 4 * (A * torusSum (L * M ^ J) f))
      Filter.atTop (nhds ((1 + 0) ^ 4 * (A * torusSum (L * M ^ J) f))) :=
    (((tendsto_const_div_atTop_nhds_zero_nat (2 * (R : ℝ))).const_add 1).pow 4).mul_const _
  rw [add_zero, one_pow, one_mul] at lim
  refine ge_of_tendsto lim (Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 + 2 * (R : ℝ) / k) ^ 4 = (k + 2 * R) ^ 4 / k ^ 4 := by
    rw [← div_pow]; congr 1; field_simp
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [key k]

end BlockingEnergy
