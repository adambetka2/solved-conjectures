module

public import BlockingEnergy.Step
public import BlockingEnergy.Defect
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Int.Interval

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators Classical

namespace BlockingEnergy

abbrev Plaq := Site × Fin 4 × Fin 4

noncomputable def boxes (M R : ℕ) (p : Plaq) : Finset Plaq :=
  (Finset.Icc (M • p.1 - fun _ => (R : ℤ)) (M • p.1 + fun _ => (R : ℤ))) ×ˢ Finset.univ

lemma mem_boxes {M R : ℕ} {p q : Plaq} : q ∈ boxes M R p ↔ near R (M • p.1) q.1 := by
  simp only [boxes, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, near, Pi.le_def,
    Pi.sub_apply, Pi.add_apply, abs_le]
  constructor
  · rintro ⟨a, b⟩ i; constructor <;> linarith [a i, b i]
  · intro h; exact ⟨fun i => by linarith [(h i).1], fun i => by linarith [(h i).2]⟩

lemma count_near {s R : ℕ} (hs : 0 < s) (Λ : Finset Plaq) (z : Site)
    (h : ∀ p ∈ Λ, ∀ i, |z i - s * p.1 i| ≤ R * s) : Λ.card ≤ 16 * (4 * R + 1) ^ 4 := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp
  have hb : Λ ⊆ (Finset.Icc (o.1 - fun _ => (2 * R : ℤ)) (o.1 + fun _ => (2 * R : ℤ))) ×ˢ
      (Finset.univ : Finset (Fin 4 × Fin 4)) := by
    intro p hp
    have hs' : (0 : ℤ) < s := by exact_mod_cast hs
    have k : ∀ i, |p.1 i - o.1 i| ≤ 2 * R := fun i => by
      have a := h p hp i
      have b := h o ho i
      have c : |p.1 i - o.1 i| * s ≤ 2 * R * s := by
        rw [← abs_of_pos hs', ← abs_mul, abs_of_pos hs']
        calc |(p.1 i - o.1 i) * s| = |(z i - s * o.1 i) - (z i - s * p.1 i)| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (by linarith)
      exact le_of_mul_le_mul_right c hs'
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, Pi.le_def,
      Pi.sub_apply, Pi.add_apply]
    exact ⟨fun i => by linarith [(abs_le.1 (k i)).1], fun i => by linarith [(abs_le.1 (k i)).2]⟩
  refine (Finset.card_le_card hb).trans (le_of_eq ?_)
  rw [Finset.card_product, Pi.card_Icc]
  have e : ∀ i : Fin 4, (Finset.Icc ((o.1 - fun _ => (2 * R : ℤ) : Site) i)
      ((o.1 + fun _ => (2 * R : ℤ) : Site) i)).card = 4 * R + 1 := fun i => by
    rw [Int.card_Icc]
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  rw [Finset.prod_congr rfl fun i _ => e i]
  simp
  ring

section Level
variable {ι G E : Type*} [Fintype ι] [Nonempty ι] [Group G] [NormedRing E] [InnerProductSpace ℝ E]
  {M ℓ : ℕ} (C : Contours ι M ℓ) (ρ : Rep G E) (U V : Config G)

noncomputable def mag (p : Plaq) : ℝ := curv ρ U p.1 p.2.1 p.2.2

noncomputable def lin (p : Plaq) : E := linear C ρ U p.1 p.2.1 p.2.2

def slots (ι : Type*) [Fintype ι] (M : ℕ) : Finset (ι × ℕ × ℕ) :=
  Finset.univ ×ˢ (Finset.range M ×ˢ Finset.range M)

def spot (p : Plaq) (i : ι × ℕ × ℕ) : Plaq := (place C i.1 p.1 p.2.1 p.2.2 i.2.1 i.2.2, p.2)

def part (p : Plaq) (i : ι × ℕ × ℕ) : E := piece C ρ U i.1 p.1 p.2.1 p.2.2 i.2.1 i.2.2

noncomputable def mass (ι : Type*) [Fintype ι] (M : ℕ) : ℝ := (M : ℝ) ^ 2 / Fintype.card ι

omit [Nonempty ι] in
lemma slots_card : (slots ι M).card = Fintype.card ι * M ^ 2 := by
  simp [slots, sq]

lemma mass_slots : mass ι M * (slots ι M).card = (M : ℝ) ^ 4 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [slots_card, mass]
  push_cast
  field_simp

lemma lin_centre (hM : 0 < M) (p : Plaq) :
    lin C ρ U p = (M : ℝ) ^ 2 • centre (slots ι M) (part C ρ U p) := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [centre, smul_smul, lin, linear, avg, slots_card]
  congr 1
  · push_cast; field_simp
  · rw [slots, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product]
    rfl

lemma part_norm (p : Plaq) (i : ι × ℕ × ℕ) : ‖part C ρ U p i‖ = mag ρ U (spot C p i) := by
  rw [part, piece_norm]; rfl

lemma spot_mem {p : Plaq} {i : ι × ℕ × ℕ} (hi : i ∈ slots ι M) :
    spot C p i ∈ boxes M (ℓ + 2 * M) p := by
  simp only [slots, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hi
  exact mem_boxes.2 (place_near C hi.1 hi.2)

lemma multiplicity (hM : 0 < M) (Λ : Finset Plaq) (y : Plaq) :
    mass ι M * ((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).card ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have a : M ^ 4 * ((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).card ≤
      M ^ 2 * Fintype.card ι := by
    have hmaps : ∀ z ∈ (Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y,
        z.2.2 ∈ Finset.range M ×ˢ Finset.range M := fun z hz => by
      have := (Finset.mem_product.1 (Finset.mem_filter.1 hz).1).2
      exact (Finset.mem_product.1 this).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.mul_sum]
    have b : ∀ c ∈ Finset.range M ×ˢ Finset.range M,
        M ^ 4 * (((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).filter
          fun z => z.2.2 = c).card ≤ Fintype.card ι := by
      rintro ⟨a, b⟩ _
      rw [← C.even (y.1 - a • unit y.2.1 - b • unit y.2.2)]
      refine Nat.mul_le_mul_left _ ?_
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun z => z.2.1) ?_ ?_ (Set.toFinite _)
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hz
        obtain ⟨⟨_, h₁⟩, h₂⟩ := hz
        refine ⟨z.1.1, ?_⟩
        rw [← h₁]
        simp only [spot, place, cell, h₂]
        abel
      · intro z hz u hu h
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hz hu
        obtain ⟨⟨_, h₁⟩, h₂⟩ := hz
        obtain ⟨⟨_, k₁⟩, k₂⟩ := hu
        have e := h₁.trans k₁.symm
        have e₂ : z.1.2 = u.1.2 := (Prod.ext_iff.1 e).2
        have e₁ := (Prod.ext_iff.1 e).1
        simp only [spot, place, cell, h₂, k₂, e₂] at e₁
        have h' : z.2.1 = u.2.1 := h
        rw [h'] at e₁
        have e₃ : M • z.1.1 = M • u.1.1 := by simpa using e₁
        have e₄ : z.1.1 = u.1.1 := smul_right_injective _ hM.ne' e₃
        exact Prod.ext (Prod.ext e₄ e₂) (Prod.ext h' (h₂.trans k₂.symm))
    refine (Finset.sum_le_sum b).trans (le_of_eq ?_)
    simp [sq]
  rw [mass, div_mul_eq_mul_div, div_le_one hc]
  have b : (M : ℝ) ^ 4 * ((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).card ≤
      (M : ℝ) ^ 2 * Fintype.card ι := by exact_mod_cast a
  have d : (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 * ((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).card) ≤
      (M : ℝ) ^ 2 * Fintype.card ι := by
    calc _ = (M : ℝ) ^ 4 * ((Λ ×ˢ slots ι M).filter fun z => spot C z.1 z.2 = y).card := by ring
      _ ≤ _ := b
  exact le_of_mul_le_mul_left d (by positivity)

lemma magnitude (p : Plaq) : mag ρ V p = ‖ρ.hom (V p.1 p.2.1 * V (p.1 + unit p.2.1) p.2.2) -
    ρ.hom (V p.1 p.2.2 * V (p.1 + unit p.2.2) p.2.1)‖ := curv_eq _ _ _ _ _

lemma mag_nonneg (p : Plaq) : 0 ≤ mag ρ U p := curv_nonneg _ _ _ _ _

noncomputable def loss (M ℓ : ℕ) (K : ℝ) : ℝ :=
  4 * K * (2 * ℓ * M) ^ 2 + 2 * (2 * ℓ * M) ^ 2 + M ^ 4

def crowd (M ℓ : ℕ) : ℕ := 16 * (4 * (ℓ + 2 * M) + 1) ^ 4

lemma loss_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ loss M ℓ K := by unfold loss; positivity

variable {C ρ U V}

lemma lin_square (hM : 0 < M) (p : Plaq) :
    mass ι M * (slots ι M).card * ‖centre (slots ι M) (part C ρ U p)‖ ^ 2 = ‖lin C ρ U p‖ ^ 2 := by
  rw [lin_centre C ρ U hM, norm_smul, Real.norm_of_nonneg (by positivity), mass_slots]; ring

lemma lin_cube (hM : 3 ≤ M) (p : Plaq) :
    4 * (mass ι M * (slots ι M).card) * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3 ≤
      4 / 9 * ‖lin C ρ U p‖ ^ 3 := by
  have h : (3 : ℝ) ≤ M := by exact_mod_cast hM
  rw [lin_centre C ρ U (by omega), norm_smul, Real.norm_of_nonneg (by positivity), mass_slots]
  have a : (0 : ℝ) ≤ M ^ 4 * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3 := by positivity
  have b : (9 : ℝ) ≤ M ^ 2 := by nlinarith
  calc 4 * (M : ℝ) ^ 4 * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3
      = 4 / 9 * (9 * (M ^ 4 * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3)) := by ring
    _ ≤ 4 / 9 * (M ^ 2 * (M ^ 4 * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3)) := by gcongr
    _ = _ := by ring

lemma peak (p : Plaq) : ∃ q ∈ boxes M (ℓ + 2 * M) p,
    small ρ U (ℓ + 2 * M) (mag ρ U q) (M • p.1) := by
  obtain ⟨q, hq, h⟩ := Finset.exists_max_image (boxes M (ℓ + 2 * M) p) (mag ρ U)
    ⟨(M • p.1, p.2), mem_boxes.2 (near_refl _ _)⟩
  exact ⟨q, hq, fun y hy μ ν => h (y, μ, ν) (mem_boxes.2 hy)⟩

variable [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

lemma compare {r K δ : ℝ} (hV : Blocks C ρ r K U V)
    (hr : 2 * (ℓ * (M * δ)) ≤ r) {p q : Plaq} (hq : mag ρ U q ≤ δ)
    (h : small ρ U (ℓ + 2 * M) (mag ρ U q) (M • p.1)) :
    mag ρ V p ≤ ‖lin C ρ U p‖ + loss M ℓ K * mag ρ U q ^ 2 ∧
    ‖lin C ρ U p‖ ≤ mag ρ V p + loss M ℓ K * mag ρ U q ^ 2 ∧
    ‖lin C ρ U p‖ ≤ M ^ 2 * mag ρ U q := by
  have a := step C hV h (le_trans (by gcongr) hr) p.2.1 p.2.2
  have b := abs_norm_sub_norm_le (ρ.hom (V p.1 p.2.1 * V (p.1 + unit p.2.1) p.2.2) -
    ρ.hom (V p.1 p.2.2 * V (p.1 + unit p.2.2) p.2.1)) (linear C ρ U p.1 p.2.1 p.2.2)
  rw [← magnitude] at b
  have c := abs_le.1 (b.trans a)
  refine ⟨?_, ?_, ?_⟩
  · change _ ≤ ‖linear C ρ U p.1 p.2.1 p.2.2‖ + _
    unfold loss
    linarith [c.2]
  · change ‖linear C ρ U p.1 p.2.1 p.2.2‖ ≤ _
    unfold loss
    linarith [c.1]
  · refine avg_norm fun i => (norm_sum_le _ _).trans ?_
    have d : ∀ a ∈ Finset.range M, ‖∑ b ∈ Finset.range M, piece C ρ U i p.1 p.2.1 p.2.2 a b‖ ≤
        M * mag ρ U q := fun a ha => by
      refine (norm_sum_le _ _).trans ?_
      have e : ∀ b ∈ Finset.range M, ‖piece C ρ U i p.1 p.2.1 p.2.2 a b‖ ≤ mag ρ U q := fun b hb => by
        rw [piece_norm]
        exact h _ (place_near C (Finset.mem_range.1 ha) (Finset.mem_range.1 hb)) _ _
      refine (Finset.sum_le_sum e).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum d).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

lemma gather {Λ Ω : Finset Plaq} (hM : 0 < M) {q : Plaq → Plaq}
    (hq : ∀ p ∈ Λ, q p ∈ boxes M (ℓ + 2 * M) p) (hΩ : ∀ p ∈ Λ, boxes M (ℓ + 2 * M) p ⊆ Ω)
    {f : Plaq → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ∑ p ∈ Λ, f (q p) ≤ crowd M ℓ * ∑ y ∈ Ω, f y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := q) fun p hp => hΩ p hp (hq p hp), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2], Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf y)
  exact_mod_cast count_near hM _ y.1 fun p hp i => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 hp
    have a := mem_boxes.1 (hq p h₁) i
    rw [h₂, Pi.smul_apply, nsmul_eq_mul] at a
    refine a.trans ?_
    have : (1 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith [Int.natCast_nonneg (ℓ + 2 * M)]

theorem level {r K δ : ℝ} (hM : 3 ≤ M) (hK : 0 ≤ K) (hV : Blocks C ρ r K U V) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1) (hr : 2 * (ℓ * (M * δ)) ≤ r) (hs : 2 * loss M ℓ K * δ ≤ 1) {Ω Λ B : Finset Plaq}
    (hΛ : ∀ p ∈ Λ, boxes M (ℓ + 2 * M) p ⊆ Ω) (hB : ∀ p ∈ B, boxes M (ℓ + 2 * M) p ⊆ Ω)
    (hd : Disjoint Λ B) (he : ∀ y ∈ Ω, mag ρ U y ≤ δ) (hb : ∀ p ∈ B, δ < mag ρ V p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∑ p ∈ Λ, mag ρ V p ^ 2 + D ≤ ∑ y ∈ Ω, mag ρ U y ^ 2 +
        (2 * loss M ℓ K * M ^ 2 + loss M ℓ K ^ 2) * crowd M ℓ * ∑ y ∈ Ω, mag ρ U y ^ 3 ∧
      δ ^ 2 / 4 * B.card ≤ D ∧
      ∑ y ∈ Ω, mag ρ U y ^ 3 ≤ 8 / 9 * ∑ p ∈ Λ, mag ρ V p ^ 3 +
        6 * loss M ℓ K ^ 3 * crowd M ℓ * δ ^ 3 * ∑ y ∈ Ω, mag ρ U y ^ 3 + 8 * δ * D := by
  have hM₀ : 0 < M := by omega
  have hι := Fintype.card_pos (α := ι)
  have hI : (slots ι M).Nonempty := by
    rw [← Finset.card_pos, slots_card]; positivity
  have hw : 0 ≤ mass ι M := by unfold mass; positivity
  have hL := loss_nonneg (M := M) (ℓ := ℓ) hK
  choose q hq hp using fun p => peak (M := M) (ℓ := ℓ) (ρ := ρ) (U := U) p
  set L := loss M ℓ K
  have hδq : ∀ p ∈ Λ ∪ B, mag ρ U (q p) ≤ δ := fun p h => by
    rcases Finset.mem_union.1 h with h | h
    · exact he _ (hΛ p h (hq p))
    · exact he _ (hB p h (hq p))
  have hc : ∀ p ∈ Λ ∪ B, _ := fun p h => compare hV hr (hδq p h) (hp p)
  have cube := gather (ℓ := ℓ) hM₀ (fun p _ => hq p) hΛ (f := fun y => mag ρ U y ^ 3)
    fun y => pow_nonneg (mag_nonneg ρ U y) 3
  have sq₁ := square_le (q := spot C) (e := mag ρ U) (v := part C ρ U) hw
    (fun y _ => multiplicity C hM₀ (Λ ∪ B) y) hI (Ω := Ω)
    (fun p h i hi => by
      rcases Finset.mem_union.1 h with h | h
      · exact hΛ p h (spot_mem C hi)
      · exact hB p h (spot_mem C hi)) fun p _ i _ => part_norm C ρ U p i
  have cb := cube_transfer (q := spot C) (e := mag ρ U) (v := part C ρ U) hw
    (fun y _ => multiplicity C hM₀ Λ y) hI (Ω := Ω) (fun p h i hi => hΛ p h (spot_mem C hi))
    (fun p _ i _ => part_norm C ρ U p i) (fun y _ => mag_nonneg ρ U y) he
  simp only [lin_square hM₀] at sq₁ cb
  rw [Finset.sum_union hd] at sq₁
  have born : δ ^ 2 / 4 * B.card ≤ ∑ p ∈ B, ‖lin C ρ U p‖ ^ 2 := by
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p h => ?_
    have h' := Finset.mem_union_right Λ h
    have a := (hc p h').1
    have b := hb p h
    have c := hδq p h'
    have d := mag_nonneg ρ U (q p)
    have e : L * mag ρ U (q p) ^ 2 ≤ δ / 2 := by
      calc L * mag ρ U (q p) ^ 2 ≤ L * δ ^ 2 := by gcongr
        _ = (2 * L * δ) * δ / 2 := by ring
        _ ≤ 1 * δ / 2 := by gcongr
        _ = δ / 2 := by ring
    have f : δ / 2 ≤ ‖lin C ρ U p‖ := by linarith
    calc δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨∑ y ∈ Ω, mag ρ U y ^ 2 - ∑ p ∈ Λ, ‖lin C ρ U p‖ ^ 2, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ ∑ p ∈ B, ‖lin C ρ U p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · have a : ∑ p ∈ Λ, mag ρ V p ^ 2 ≤ ∑ p ∈ Λ, ‖lin C ρ U p‖ ^ 2 +
        (2 * L * M ^ 2 + L ^ 2) * ∑ p ∈ Λ, mag ρ U (q p) ^ 3 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p h => ?_
      have h' := Finset.mem_union_left B h
      obtain ⟨a, -, b⟩ := hc p h'
      have c := hδq p h'
      have d := mag_nonneg ρ U (q p)
      have f := mag_nonneg ρ V p
      have g := norm_nonneg (lin C ρ U p)
      have k : mag ρ U (q p) ^ 4 ≤ mag ρ U (q p) ^ 3 := pow_le_pow_of_le_one d (c.trans hδ') (by norm_num)
      have l := pow_le_pow_left₀ f a 2
      have m := mul_le_mul_of_nonneg_right b (mul_nonneg hL (sq_nonneg (mag ρ U (q p))))
      have n := mul_le_mul_of_nonneg_left k (sq_nonneg L)
      nlinarith
    have b : (2 * L * M ^ 2 + L ^ 2) * ∑ p ∈ Λ, mag ρ U (q p) ^ 3 ≤
        (2 * L * M ^ 2 + L ^ 2) * (crowd M ℓ * ∑ y ∈ Ω, mag ρ U y ^ 3) :=
      mul_le_mul_of_nonneg_left cube (by positivity)
    linarith
  · linarith
  · have a : ∑ p ∈ Λ, 4 * (mass ι M * (slots ι M).card) * ‖centre (slots ι M) (part C ρ U p)‖ ^ 3 ≤
        8 / 9 * ∑ p ∈ Λ, mag ρ V p ^ 3 + 6 * L ^ 3 * δ ^ 3 * ∑ p ∈ Λ, mag ρ U (q p) ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p h => (lin_cube hM p).trans ?_
      have h' := Finset.mem_union_left B h
      obtain ⟨-, a, -⟩ := hc p h'
      have c := hδq p h'
      have d := mag_nonneg ρ U (q p)
      have f := mag_nonneg ρ V p
      have g := (pow_le_pow_left₀ (norm_nonneg _) a 3).trans
        (cube_add_sharp f (mul_nonneg hL (sq_nonneg (mag ρ U (q p)))))
      have k : (L * mag ρ U (q p) ^ 2) ^ 3 ≤ L ^ 3 * δ ^ 3 * mag ρ U (q p) ^ 3 := by
        calc (L * mag ρ U (q p) ^ 2) ^ 3 = L ^ 3 * mag ρ U (q p) ^ 3 * mag ρ U (q p) ^ 3 := by ring
          _ ≤ L ^ 3 * δ ^ 3 * mag ρ U (q p) ^ 3 := by gcongr
      have m : 0 ≤ L ^ 3 * δ ^ 3 * mag ρ U (q p) ^ 3 := by positivity
      nlinarith
    have b : 6 * L ^ 3 * δ ^ 3 * ∑ p ∈ Λ, mag ρ U (q p) ^ 3 ≤
        6 * L ^ 3 * δ ^ 3 * (crowd M ℓ * ∑ y ∈ Ω, mag ρ U y ^ 3) :=
      mul_le_mul_of_nonneg_left cube (by positivity)
    have e : 6 * L ^ 3 * crowd M ℓ * δ ^ 3 * ∑ y ∈ Ω, mag ρ U y ^ 3 =
      6 * L ^ 3 * δ ^ 3 * (crowd M ℓ * ∑ y ∈ Ω, mag ρ U y ^ 3) := by ring
    rw [e]
    linarith

end Level
end BlockingEnergy
