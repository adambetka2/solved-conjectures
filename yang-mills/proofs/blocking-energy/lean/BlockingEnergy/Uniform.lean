module

public import BlockingEnergy.Levels

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical

namespace BlockingEnergy

noncomputable def reach (M R : ℕ) : ℕ → Finset Plaq → Finset Plaq
  | 0, Λ => Λ
  | n + 1, Λ => (reach M R n Λ).biUnion (boxes M R)

lemma reach_near {M R : ℕ} (hM : 2 ≤ M) (n : ℕ) (Λ : Finset Plaq) {q : Plaq} (hq : q ∈ reach M R n Λ) :
    ∃ p ∈ Λ, ∀ i, |q.1 i - (M : ℤ) ^ n * p.1 i| ≤ R * ((M : ℤ) ^ n - 1) := by
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
  induction n generalizing q with
  | zero => exact ⟨q, hq, fun i => by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨p, hp, k⟩ := ih hy
    refine ⟨p, hp, fun i => ?_⟩
    have a := mem_boxes.1 h i
    rw [Pi.smul_apply, nsmul_eq_mul] at a
    have b := k i
    have c : |(M : ℤ) * y.1 i - M ^ (n + 1) * p.1 i| ≤ M * (R * ((M : ℤ) ^ n - 1)) := by
      rw [pow_succ', mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0 : ℤ) ≤ M)]
      exact mul_le_mul_of_nonneg_left b (by linarith)
    have d : |q.1 i - (M : ℤ) ^ (n + 1) * p.1 i| ≤ R + M * (R * ((M : ℤ) ^ n - 1)) := by
      calc _ = |(q.1 i - M * y.1 i) + (M * y.1 i - M ^ (n + 1) * p.1 i)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add a c)
    refine d.trans ?_
    have e : (0 : ℤ) ≤ R := Int.natCast_nonneg R
    rw [pow_succ']
    nlinarith

section Chain
variable {ι G E : Type*} [Fintype ι] [Nonempty ι] [Group G] [NormedRing E] [InnerProductSpace ℝ E]
  {M ℓ : ℕ} (C : Contours ι M ℓ) (ρ : Rep G E) (U : ℕ → Config G)

def bad (M ℓ : ℕ) (δ : ℝ) : ℕ → Plaq → Prop
  | 0, p => δ < mag ρ (U 0) p
  | i + 1, p => δ < mag ρ (U (i + 1)) p ∨ ∃ q ∈ boxes M (ℓ + 2 * M) p, bad M ℓ δ i q

noncomputable def domain (M ℓ J : ℕ) (Λ : Finset Plaq) (i : ℕ) : Finset Plaq :=
  reach M (ℓ + 2 * M) (J - i) Λ

noncomputable def good (M ℓ J : ℕ) (δ : ℝ) (Λ : Finset Plaq) (i : ℕ) : Finset Plaq :=
  (domain M ℓ J Λ i).filter fun p => ¬bad ρ U M ℓ δ i p

def fresh (M ℓ : ℕ) (δ : ℝ) : ℕ → Plaq → Prop
  | 0, p => bad ρ U M ℓ δ 0 p
  | i + 1, p => bad ρ U M ℓ δ (i + 1) p ∧ ∀ q ∈ boxes M (ℓ + 2 * M) p, ¬bad ρ U M ℓ δ i q

noncomputable def births (M ℓ J : ℕ) (δ : ℝ) (Λ : Finset Plaq) (i : ℕ) : Finset Plaq :=
  (domain M ℓ J Λ i).filter (fresh ρ U M ℓ δ i)

variable {ρ U}

lemma mem_births {J i : ℕ} {δ : ℝ} {Λ : Finset Plaq} {p : Plaq} :
    p ∈ births ρ U M ℓ J δ Λ (i + 1) ↔ p ∈ domain M ℓ J Λ (i + 1) ∧ bad ρ U M ℓ δ (i + 1) p ∧
      ∀ q ∈ boxes M (ℓ + 2 * M) p, ¬bad ρ U M ℓ δ i q := by
  rw [births, Finset.mem_filter]
  rfl

lemma domain_step {J i : ℕ} (hi : i < J) {Λ : Finset Plaq} {p : Plaq}
    (hp : p ∈ domain M ℓ J Λ (i + 1)) : boxes M (ℓ + 2 * M) p ⊆ domain M ℓ J Λ i := by
  have e : J - i = J - (i + 1) + 1 := by omega
  rw [domain, e, reach]
  exact Finset.subset_biUnion_of_mem (boxes M (ℓ + 2 * M)) hp

lemma birth_trace (hM : 2 ≤ M) {δ : ℝ} {J : ℕ} {Λ : Finset Plaq} (j : ℕ) (hj : j ≤ J) {p : Plaq}
    (hp : p ∈ domain M ℓ J Λ j) (hb : bad ρ U M ℓ δ j p) :
    ∃ i ≤ j, ∃ z ∈ births ρ U M ℓ J δ Λ i, ∀ k,
      |z.1 k - (M : ℤ) ^ (j - i) * p.1 k| ≤ ((ℓ + 2 * M : ℕ) : ℤ) * ((M : ℤ) ^ (j - i) - 1) := by
  have hM' : (2 : ℤ) ≤ M := by exact_mod_cast hM
  induction j generalizing p with
  | zero => exact ⟨0, le_rfl, p, Finset.mem_filter.2 ⟨hp, hb⟩, fun k => by simp⟩
  | succ j ih =>
    by_cases h : ∀ q ∈ boxes M (ℓ + 2 * M) p, ¬bad ρ U M ℓ δ j q
    · exact ⟨j + 1, le_rfl, p, mem_births.2 ⟨hp, hb, h⟩, fun k => by simp⟩
    · push Not at h
      obtain ⟨q, hq, hq'⟩ := h
      obtain ⟨i, hi, z, hz, a⟩ := ih (by omega) (domain_step (by omega) hp hq) hq'
      refine ⟨i, by omega, z, hz, fun k => ?_⟩
      have b := mem_boxes.1 hq k
      rw [Pi.smul_apply, nsmul_eq_mul] at b
      have c := a k
      have e : j + 1 - i = j - i + 1 := by omega
      have f : (1 : ℤ) ≤ (M : ℤ) ^ (j - i) := one_le_pow₀ (by linarith)
      have g : |(M : ℤ) ^ (j - i) * q.1 k - (M : ℤ) ^ (j + 1 - i) * p.1 k| ≤
          (M : ℤ) ^ (j - i) * ((ℓ + 2 * M : ℕ) : ℤ) := by
        rw [e, pow_succ, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (by linarith :
          (0 : ℤ) ≤ (M : ℤ) ^ (j - i))]
        exact mul_le_mul_of_nonneg_left b (by linarith)
      have h : |z.1 k - (M : ℤ) ^ (j + 1 - i) * p.1 k| ≤ ((ℓ + 2 * M : ℕ) : ℤ) *
          ((M : ℤ) ^ (j - i) - 1) + (M : ℤ) ^ (j - i) * ((ℓ + 2 * M : ℕ) : ℤ) := by
        calc _ = |(z.1 k - (M : ℤ) ^ (j - i) * q.1 k) +
              ((M : ℤ) ^ (j - i) * q.1 k - (M : ℤ) ^ (j + 1 - i) * p.1 k)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add c g)
      refine h.trans ?_
      have m : (0 : ℤ) ≤ ((ℓ + 2 * M : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [e, pow_succ]
      nlinarith [mul_nonneg m (by linarith : (0 : ℤ) ≤ (M : ℤ) ^ (j - i))]

lemma bad_count (hM : 2 ≤ M) {δ : ℝ} {J : ℕ} {Λ : Finset Plaq} :
    (Λ.filter fun p => bad ρ U M ℓ δ J p).card ≤
      crowd M ℓ * ∑ i ∈ Finset.range (J + 1), (births ρ U M ℓ J δ Λ i).card := by
  let f : ℕ → Plaq → Finset Plaq := fun i z => Λ.filter fun p => ∀ k,
    |z.1 k - (M : ℤ) ^ (J - i) * p.1 k| ≤ ((ℓ + 2 * M : ℕ) : ℤ) * ((M : ℤ) ^ (J - i) - 1)
  have a : (Λ.filter fun p => bad ρ U M ℓ δ J p) ⊆
      (Finset.range (J + 1)).biUnion fun i => (births ρ U M ℓ J δ Λ i).biUnion (f i) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, hi, z, hz, h⟩ := birth_trace (J := J) (Λ := Λ) hM J le_rfl
      (by rw [domain, Nat.sub_self]; exact h₁) h₂
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
      Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨h₁, h⟩⟩⟩
  have b : ∀ i z, (f i z).card ≤ crowd M ℓ := fun i z => by
    refine count_near (s := M ^ (J - i)) (R := ℓ + 2 * M) (by positivity) _ z.1 fun p hp k => ?_
    have a := (Finset.mem_filter.1 hp).2 k
    push_cast at a ⊢
    nlinarith [Int.natCast_nonneg ℓ, Int.natCast_nonneg M]
  refine (Finset.card_le_card a).trans (Finset.card_biUnion_le.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => b i z

lemma mag_le (V : Config G) (p : Plaq) : mag ρ V p ≤ 2 * ‖(1 : E)‖ := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  have := ρ.left (plaq V p.1 p.2.1 p.2.2) 1
  rw [mul_one] at this
  rw [this]; ring

noncomputable def growth (M ℓ : ℕ) (K : ℝ) : ℝ :=
  (2 * loss M ℓ K * M ^ 2 + loss M ℓ K ^ 2) * crowd M ℓ

noncomputable def scale (M ℓ : ℕ) (r K : ℝ) : ℝ :=
  1 + 2 * ℓ * M / r + 2 * loss M ℓ K + 320 * growth M ℓ K + 540 * (loss M ℓ K ^ 3 * crowd M ℓ)

variable [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] {C}

theorem chain {r K δ : ℝ} (hM : 3 ≤ M) (hr : 0 < r) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hs : scale M ℓ r K * δ ≤ 1) (hU : ∀ i, Blocks C ρ r K (U i) (U (i + 1))) (J : ℕ)
    (Λ : Finset Plaq) :
    ∑ p ∈ good ρ U M ℓ J δ Λ J, mag ρ (U J) p ^ 2 ≤ (1 + 200 * (growth M ℓ K * δ)) *
        ∑ p ∈ good ρ U M ℓ J δ Λ 0, mag ρ (U 0) p ^ 2 ∧
      δ ^ 2 / 4 * ∑ i ∈ Finset.range J, ((births ρ U M ℓ J δ Λ (i + 1)).card : ℝ) ≤
        2 * ∑ p ∈ good ρ U M ℓ J δ Λ 0, mag ρ (U 0) p ^ 2 := by
  have hL := loss_nonneg (M := M) (ℓ := ℓ) hK
  have hG : 0 ≤ growth M ℓ K := by unfold growth; positivity
  have h₀ : 0 ≤ 2 * ℓ * M / r := by positivity
  have h₁ : 0 ≤ loss M ℓ K ^ 3 * crowd M ℓ := by positivity
  have t₁ : δ ≤ 1 := by unfold scale at hs; nlinarith
  have t₂ : 2 * ℓ * M / r * δ ≤ 1 := by unfold scale at hs; nlinarith
  have t₃ : 2 * loss M ℓ K * δ ≤ 1 := by unfold scale at hs; nlinarith
  have t₄ : 320 * (growth M ℓ K * δ) ≤ 1 := by unfold scale at hs; nlinarith
  have t₅ : 540 * (loss M ℓ K ^ 3 * crowd M ℓ) * δ ≤ 1 := by unfold scale at hs; nlinarith
  have t₆ : 2 * (ℓ * (M * δ)) ≤ r := by
    rw [div_mul_eq_mul_div, div_le_one hr] at t₂
    linarith
  have t₇ : 6 * loss M ℓ K ^ 3 * crowd M ℓ * δ ^ 3 ≤ 1 / 90 := by
    have a : δ ^ 3 ≤ δ := by nlinarith [mul_nonneg hδ hδ]
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) h₁)
    linarith
  have hgood : ∀ i, ∀ p ∈ good ρ U M ℓ J δ Λ i, mag ρ (U i) p ≤ δ := fun i p hp => by
    have h := (Finset.mem_filter.1 hp).2
    cases i with
    | zero => exact not_lt.1 h
    | succ i => exact not_lt.1 fun k => h (Or.inl k)
  have hstep : ∀ i < J, ∃ D : ℝ, 0 ≤ D ∧ _ := fun i hi => level (C := C) (ρ := ρ) hM hK (hU i) hδ t₁ t₆ t₃
    (Ω := good ρ U M ℓ J δ Λ i) (Λ := good ρ U M ℓ J δ Λ (i + 1)) (B := births ρ U M ℓ J δ Λ (i + 1))
    (fun p hp q hq => Finset.mem_filter.2 ⟨domain_step hi (Finset.mem_filter.1 hp).1 hq,
      fun k => (Finset.mem_filter.1 hp).2 (Or.inr ⟨q, hq, k⟩)⟩)
    (fun p hp q hq => Finset.mem_filter.2 ⟨domain_step hi (mem_births.1 hp).1 hq,
      (mem_births.1 hp).2.2 q hq⟩)
    (Finset.disjoint_left.2 fun p h k => (Finset.mem_filter.1 h).2 (mem_births.1 k).2.1)
    (hgood i) (fun p hp => by
      obtain ⟨-, a, b⟩ := mem_births.1 hp
      rcases a with a | ⟨q, hq, a⟩
      · exact a
      · exact absurd a (b q hq))
  choose! D hD using hstep
  have main := descent (X := fun i => ∑ p ∈ good ρ U M ℓ J δ Λ i, mag ρ (U i) p ^ 2)
    (T := fun i => ∑ p ∈ good ρ U M ℓ J δ Λ i, mag ρ (U i) p ^ 3) (D := D) (J := J) hG hδ
    (fun i => Finset.sum_nonneg fun p _ => sq_nonneg _)
    (fun i => Finset.sum_nonneg fun p _ => pow_nonneg (mag_nonneg _ _ _) 3)
    (fun i => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have a := mul_le_mul_of_nonneg_right (hgood i p hp) (sq_nonneg (mag ρ (U i) p))
      calc mag ρ (U i) p ^ 3 = mag ρ (U i) p * mag ρ (U i) p ^ 2 := by ring
        _ ≤ _ := a)
    (fun i hi => (hD i hi).1) (fun i hi => (hD i hi).2.1) (fun i hi => (hD i hi).2.2.2) t₇ t₄
  refine ⟨main.1, ?_⟩
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => (hD i (Finset.mem_range.1 hi)).2.2.1).trans main.2

theorem regular {r K δ : ℝ} (hM : 3 ≤ M) (hr : 0 < r) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hs : scale M ℓ r K * δ ≤ 1) (hU : ∀ i, Blocks C ρ r K (U i) (U (i + 1))) (J : ℕ)
    (Λ : Finset Plaq) (h : ∀ i ≤ J, ∀ p ∈ domain M ℓ J Λ i, mag ρ (U i) p ≤ δ) :
    ∑ p ∈ Λ, mag ρ (U J) p ^ 2 ≤ (1 + 200 * (growth M ℓ K * δ)) *
      ∑ p ∈ reach M (ℓ + 2 * M) J Λ, mag ρ (U 0) p ^ 2 := by
  have a : ∀ i ≤ J, ∀ p ∈ domain M ℓ J Λ i, ¬bad ρ U M ℓ δ i p := by
    intro i
    induction i with
    | zero => exact fun hi p hp => not_lt.2 (h 0 hi p hp)
    | succ i ih =>
      rintro hi p hp (b | ⟨q, hq, b⟩)
      · exact absurd b (not_lt.2 (h _ hi p hp))
      · exact ih (by omega) q (domain_step (by omega) hp hq) b
  have b : ∀ i ≤ J, good ρ U M ℓ J δ Λ i = domain M ℓ J Λ i := fun i hi =>
    Finset.filter_true_of_mem (a i hi)
  have c := (chain hM hr hK hδ hs hU J Λ).1
  rw [b J le_rfl, b 0 (Nat.zero_le _)] at c
  simpa only [domain, Nat.sub_self, Nat.sub_zero, reach] using c

noncomputable def bound (E : Type*) [NormedRing E] (M ℓ : ℕ) (r K : ℝ) : ℝ :=
  2 + 36 * ‖(1 : E)‖ ^ 2 * crowd M ℓ * scale M ℓ r K ^ 2

theorem compact_bound {r K : ℝ} (hM : 3 ≤ M) (hr : 0 < r) (hK : 0 ≤ K)
    (hU : ∀ i, Blocks C ρ r K (U i) (U (i + 1))) (J : ℕ) (Λ : Finset Plaq) :
    ∑ p ∈ Λ, mag ρ (U J) p ^ 2 ≤
      bound E M ℓ r K * ∑ p ∈ reach M (ℓ + 2 * M) J Λ, mag ρ (U 0) p ^ 2 := by
  have hL := loss_nonneg (M := M) (ℓ := ℓ) hK
  have hG : 0 ≤ growth M ℓ K := by unfold growth; positivity
  have hS : 0 < scale M ℓ r K := by unfold scale; positivity
  set δ := (scale M ℓ r K)⁻¹
  have hδ : 0 < δ := inv_pos.2 hS
  have hs : scale M ℓ r K * δ ≤ 1 := (mul_inv_cancel₀ hS.ne').le
  obtain ⟨a, b⟩ := chain hM hr hK hδ.le hs hU J Λ
  set S := ∑ p ∈ reach M (ℓ + 2 * M) J Λ, mag ρ (U 0) p ^ 2
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e₀ : domain M ℓ J Λ 0 = reach M (ℓ + 2 * M) J Λ := by rw [domain, Nat.sub_zero]
  have e₁ : domain M ℓ J Λ J = Λ := by rw [domain, Nat.sub_self, reach]
  have c : ∑ p ∈ good ρ U M ℓ J δ Λ 0, mag ρ (U 0) p ^ 2 ≤ S := by
    rw [good, e₀]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have d : δ ^ 2 * ((births ρ U M ℓ J δ Λ 0).card : ℝ) ≤ S := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum (g := fun p => mag ρ (U 0) p ^ 2) fun p hp =>
      pow_le_pow_left₀ hδ.le (le_of_lt (Finset.mem_filter.1 hp).2) 2).trans ?_
    have s : births ρ U M ℓ J δ Λ 0 ⊆ reach M (ℓ + 2 * M) J Λ := by
      rw [← e₀]; exact Finset.filter_subset _ _
    exact Finset.sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _
  have f : δ ^ 2 * ∑ i ∈ Finset.range (J + 1), ((births ρ U M ℓ J δ Λ i).card : ℝ) ≤ 9 * S := by
    rw [Finset.sum_range_succ']
    linarith
  have g : ((Λ.filter fun p => bad ρ U M ℓ δ J p).card : ℝ) ≤
      crowd M ℓ * ∑ i ∈ Finset.range (J + 1), ((births ρ U M ℓ J δ Λ i).card : ℝ) := by
    exact_mod_cast bad_count (by omega : 2 ≤ M)
  have k : ∑ p ∈ Λ.filter (fun p => bad ρ U M ℓ δ J p), mag ρ (U J) p ^ 2 ≤
      (2 * ‖(1 : E)‖) ^ 2 * (Λ.filter fun p => bad ρ U M ℓ δ J p).card := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (mag_nonneg _ _ _) (mag_le _ _) 2
  have l : ∑ p ∈ Λ.filter (fun p => ¬bad ρ U M ℓ δ J p), mag ρ (U J) p ^ 2 ≤ 2 * S := by
    have h := a
    rw [good, e₁] at h
    have t : 1 + 200 * (growth M ℓ K * δ) ≤ 2 := by
      have h₀ : 0 ≤ 2 * ℓ * M / r := by positivity
      have h₁ : 0 ≤ loss M ℓ K ^ 3 * crowd M ℓ := by positivity
      unfold scale at hs
      nlinarith
    refine h.trans ((mul_le_mul_of_nonneg_right t (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans ?_)
    linarith
  have m : ((Λ.filter fun p => bad ρ U M ℓ δ J p).card : ℝ) ≤ crowd M ℓ * (scale M ℓ r K ^ 2 * (9 * S)) := by
    refine g.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have n := mul_le_mul_of_nonneg_left f (sq_nonneg (scale M ℓ r K))
    rwa [← mul_assoc, ← mul_pow, show scale M ℓ r K * δ = 1 from mul_inv_cancel₀ hS.ne', one_pow,
      one_mul] at n
  rw [← Finset.sum_filter_add_sum_filter_not Λ (fun p => bad ρ U M ℓ δ J p)]
  have o := k.trans (mul_le_mul_of_nonneg_left m (sq_nonneg _))
  rw [bound]
  linarith

end Chain
end BlockingEnergy
