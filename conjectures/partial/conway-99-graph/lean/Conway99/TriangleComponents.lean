module

public import Conway99.ExteriorRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def subGraph (U : Finset (Face G)) : _root_.SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ L ∈ U, x ∈ L.val ∧ y ∈ L.val
  symm := ⟨fun _ _ ⟨hne, L, hL, hx, hy⟩ => ⟨hne.symm, L, hL, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

def vertexUnion (U : Finset (Face G)) : Finset V :=
  U.biUnion fun L => L.val

lemma mass_upper (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    9 * mass G S S ≤ 27 * (S.card : ℤ) + (S.card : ℤ) ^ 2 := by
  have hsq : 0 ≤ ∑ v : V, (9 * hit G S v - 27 * mark S v - (S.card : ℤ)) ^ 2 :=
    sum_nonneg fun v _ => sq_nonneg _
  have h1 : ∑ v : V, hit G S v ^ 2 = 12 * (S.card : ℤ) + 2 * (S.card : ℤ) ^ 2 - mass G S S := by
    have hm := moment h S S
    rw [inter_self] at hm
    simp only [sq]
    linarith
  have h2 : ∑ v : V, mark S v ^ 2 = (S.card : ℤ) := by
    have : ∀ v : V, mark S v ^ 2 = mark S v := fun v => by
      unfold mark; split <;> norm_num
    rw [sum_congr rfl fun v _ => this v, mark_sum]
  have h3 : ∑ v : V, hit G S v * mark S v = mass G S S := by
    have : ∀ v : V, hit G S v * mark S v = if v ∈ S then hit G S v else 0 := fun v => by
      unfold mark; split <;> simp
    rw [sum_congr rfl fun v _ => this v, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rfl
  have hexp : ∑ v : V, (9 * hit G S v - 27 * mark S v - (S.card : ℤ)) ^ 2 =
      81 * (∑ v : V, hit G S v ^ 2) + 729 * (∑ v : V, mark S v ^ 2) +
      (∑ _v : V, ((S.card : ℤ) ^ 2)) - 486 * (∑ v : V, hit G S v * mark S v) -
      18 * (S.card : ℤ) * (∑ v : V, hit G S v) + 54 * (S.card : ℤ) * (∑ v : V, mark S v) := by
    have hpt : ∀ v : V, (9 * hit G S v - 27 * mark S v - (S.card : ℤ)) ^ 2 =
        81 * hit G S v ^ 2 + 729 * mark S v ^ 2 + (S.card : ℤ) ^ 2 -
        486 * (hit G S v * mark S v) - 18 * (S.card : ℤ) * hit G S v +
        54 * (S.card : ℤ) * mark S v := fun v => by ring
    simp_rw [hpt]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexp, h1, h2, h3, total h S, mark_sum, sum_const, card_univ, h.card, nsmul_eq_mul] at hsq
  norm_num at hsq
  linarith

lemma mass_lower_compl (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    28 * (S.card : ℤ) - 1386 ≤ mass G S S := by
  have h1 := sum_add_sum_compl S (hit G S)
  rw [total h S] at h1
  have h2 := sum_add_sum_compl S (hit G Sᶜ)
  rw [total h Sᶜ, card_compl, h.card, Nat.cast_sub (h.card ▸ card_le_univ S)] at h2
  have hsym : mass G S Sᶜ = mass G Sᶜ S := mass_symm S Sᶜ
  have hnn : 0 ≤ mass G Sᶜ Sᶜ := mass_nonneg Sᶜ Sᶜ
  change mass G S S + mass G Sᶜ S = 14 * (S.card : ℤ) at h1
  change mass G S Sᶜ + mass G Sᶜ Sᶜ = 14 * ((99 : ℤ) - (S.card : ℤ)) at h2
  linarith

section Components

open scoped Classical

noncomputable def comp (U : Finset (Face G)) (x : V) : Finset V :=
  (vertexUnion U).filter fun y => (subGraph U).Reachable x y

noncomputable def comps (U : Finset (Face G)) : Finset (Finset V) :=
  (vertexUnion U).image (comp U)

noncomputable def facesIn (U : Finset (Face G)) (K : Finset V) : Finset (Face G) :=
  U.filter fun L => L.val ⊆ K

lemma mem_comp_self {U : Finset (Face G)} {x : V} (hx : x ∈ vertexUnion U) : x ∈ comp U x :=
  mem_filter.mpr ⟨hx, _root_.SimpleGraph.Reachable.refl x⟩

lemma comp_eq_of_mem {U : Finset (Face G)} {x y : V} (hy : y ∈ comp U x) :
    comp U y = comp U x := by
  have hr : (subGraph U).Reachable x y := (mem_filter.mp hy).2
  ext z
  simp only [comp, mem_filter]
  exact ⟨fun ⟨hz, hrz⟩ => ⟨hz, hr.trans hrz⟩, fun ⟨hz, hrz⟩ => ⟨hz, hr.symm.trans hrz⟩⟩

lemma comps_pairwiseDisjoint (U : Finset (Face G)) :
    (comps U : Set (Finset V)).PairwiseDisjoint id := by
  intro K₁ hK₁ K₂ hK₂ hne
  obtain ⟨x₁, _, rfl⟩ := mem_image.mp hK₁
  obtain ⟨x₂, _, rfl⟩ := mem_image.mp hK₂
  change Disjoint _ _
  rw [disjoint_left]
  intro z hz₁ hz₂
  apply hne
  rw [← comp_eq_of_mem hz₁, comp_eq_of_mem hz₂]

lemma comps_biUnion_eq (U : Finset (Face G)) : (comps U).biUnion id = vertexUnion U := by
  ext x
  simp only [mem_biUnion, id_eq]
  constructor
  · rintro ⟨K, hK, hx⟩
    obtain ⟨y, _, rfl⟩ := mem_image.mp hK
    exact (mem_filter.mp hx).1
  · intro hx
    exact ⟨comp U x, mem_image_of_mem _ hx, mem_comp_self hx⟩

lemma face_subset_comp {U : Finset (Face G)} {L : Face G} (hL : L ∈ U) {x : V} (hx : x ∈ L.val) :
    L.val ⊆ comp U x := by
  intro y hy
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨L, hL, hy⟩, ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact _root_.SimpleGraph.Reachable.refl x
  · exact _root_.SimpleGraph.Adj.reachable ⟨hxy, L, hL, hx, hy⟩

lemma face_subset_comp_iff {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U)
    {L : Face G} (hL : L ∈ U) : L.val ⊆ K ↔ ∃ x ∈ L.val, x ∈ K := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hK
  constructor
  · intro hsub
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(triangle_face L).card_eq]; decide : 0 < L.val.card)
    exact ⟨x, hx, hsub hx⟩
  · rintro ⟨x, hxL, hxK⟩
    rw [← comp_eq_of_mem hxK]
    exact face_subset_comp hL hxL

lemma facesIn_biUnion (U : Finset (Face G)) : (comps U).biUnion (facesIn U) = U := by
  ext L
  simp only [mem_biUnion, facesIn, mem_filter]
  constructor
  · rintro ⟨_, _, hL, _⟩; exact hL
  · intro hL
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(triangle_face L).card_eq]; decide : 0 < L.val.card)
    have hxv : x ∈ vertexUnion U := mem_biUnion.mpr ⟨L, hL, hx⟩
    exact ⟨comp U x, mem_image_of_mem _ hxv, hL, face_subset_comp hL hx⟩

lemma facesIn_pairwiseDisjoint (U : Finset (Face G)) :
    (comps U : Set (Finset V)).PairwiseDisjoint (facesIn U) := by
  intro K₁ hK₁ K₂ hK₂ hne
  change Disjoint _ _
  rw [disjoint_left]
  intro L hL₁ hL₂
  have h1 := (mem_filter.mp hL₁).2
  have h2 := (mem_filter.mp hL₂).2
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [(triangle_face L).card_eq]; decide : 0 < L.val.card)
  exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (h1 hx) (h2 hx)

lemma sum_facesIn_card (U : Finset (Face G)) :
    ∑ K ∈ comps U, (facesIn U K).card = U.card := by
  rw [← card_biUnion (facesIn_pairwiseDisjoint U), facesIn_biUnion]

lemma sum_comps_card (U : Finset (Face G)) :
    ∑ K ∈ comps U, K.card = (vertexUnion U).card := by
  have := card_biUnion (comps_pairwiseDisjoint U)
  rw [comps_biUnion_eq] at this
  exact this.symm

lemma comp_card_ge_three {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U) :
    3 ≤ K.card ∧ 1 ≤ (facesIn U K).card := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hK
  obtain ⟨L, hL, hvL⟩ := mem_biUnion.mp hv
  have hsub : L.val ⊆ comp U v := face_subset_comp hL hvL
  have h3 : 3 ≤ (comp U v).card := by
    rw [← (triangle_face L).card_eq]
    exact card_le_card hsub
  have h1 : 1 ≤ (facesIn U (comp U v)).card :=
    card_pos.mpr ⟨L, mem_filter.mpr ⟨hL, hsub⟩⟩
  exact ⟨h3, h1⟩

lemma facesIn_mass_lower (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V} :
    6 * ((facesIn U K).card : ℤ) ≤ mass G K K := by
  have hcov : ∀ x ∈ K, ∀ y ∈ K,
      ∑ L ∈ facesIn U K, singleTriangle L.val x y ≤ edge G x y := by
    intro x _ y _
    rw [← faces_cover h x y]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun L _ _ => ?_
    unfold singleTriangle
    split <;> norm_num
  have hsum : ∑ L ∈ facesIn U K, ∑ x ∈ K, ∑ y ∈ K, singleTriangle L.val x y ≤ mass G K K := by
    rw [sum_comm]
    simp_rw [sum_comm (s := facesIn U K)]
    unfold mass hit
    exact sum_le_sum fun x hx => sum_le_sum fun y hy => hcov x hx y hy
  have heq : ∑ L ∈ facesIn U K, ∑ x ∈ K, ∑ y ∈ K, singleTriangle L.val x y =
      6 * ((facesIn U K).card : ℤ) := by
    have hL : ∀ L ∈ facesIn U K, ∑ x ∈ K, ∑ y ∈ K, singleTriangle L.val x y = 6 := by
      intro L hLm
      have hsub : L.val ⊆ K := (mem_filter.mp hLm).2
      have h6 := single_load (triangle_face L).card_eq
      unfold loadAt at h6
      rw [← h6]
      have hout : ∀ x : V, ∑ y ∈ K, singleTriangle L.val x y = ∑ y : V, singleTriangle L.val x y := by
        intro x
        refine (sum_subset (subset_univ K) fun y _ hy => ?_)
        unfold singleTriangle
        exact ite_eq_right fun p => hy (hsub p.2.1)
      simp_rw [hout]
      refine sum_subset (subset_univ K) fun x _ hx => ?_
      refine sum_eq_zero fun y _ => ?_
      unfold singleTriangle
      exact ite_eq_right fun p => hx (hsub p.1)
    rw [sum_congr rfl hL, sum_const, nsmul_eq_mul, mul_comm]
  linarith

lemma facesIn_le_choose_two (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V} :
    3 * (facesIn U K).card ≤ K.card.choose 2 := by
  have hm := facesIn_mass_lower h (U := U) (K := K)
  have hup : mass G K K ≤ (K.card : ℤ) * ((K.card : ℤ) - 1) := by
    unfold mass hit
    calc ∑ x ∈ K, ∑ y ∈ K, edge G x y
        = ∑ x ∈ K, ∑ y ∈ K.erase x, edge G x y := by
          refine sum_congr rfl fun x hx => ?_
          rw [← add_sum_erase _ _ hx, show edge G x x = 0 by simp [edge], zero_add]
      _ ≤ ∑ x ∈ K, ∑ _y ∈ K.erase x, (1 : ℤ) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          unfold edge; split <;> norm_num
      _ = (K.card : ℤ) * ((K.card : ℤ) - 1) := by
          have hpt : ∀ x ∈ K, ∑ _y ∈ K.erase x, (1 : ℤ) = (K.card : ℤ) - 1 := fun x hx => by
            rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one,
              Nat.cast_sub (card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
          rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
  have hch : 2 * (K.card.choose 2 : ℤ) = (K.card : ℤ) * ((K.card : ℤ) - 1) := by
    have := Nat.choose_two_right K.card
    have hk : K.card.choose 2 * 2 = K.card * (K.card - 1) := by
      rw [this, Nat.div_mul_cancel (Nat.even_mul_pred_self K.card).two_dvd]
    by_cases h0 : K.card = 0
    · simp [h0]
    · have : 1 ≤ K.card := Nat.pos_of_ne_zero h0
      have hk' : (K.card.choose 2 : ℤ) * 2 = (K.card : ℤ) * ((K.card - 1 : ℕ) : ℤ) := by
        exact_mod_cast hk
      rw [Nat.cast_sub this, Nat.cast_one] at hk'
      linarith
  omega

lemma facesIn_card_four (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK4 : K.card = 4) : (facesIn U K).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := one_lt_card.mp hgt
  have hs₁ : L₁.val ⊆ K := (mem_filter.mp hL₁).2
  have hs₂ : L₂.val ⊆ K := (mem_filter.mp hL₂).2
  have hu : (L₁.val ∪ L₂.val).card ≤ 4 := hK4 ▸ card_le_card (union_subset hs₁ hs₂)
  have hi := card_union_add_card_inter L₁.val L₂.val
  rw [(triangle_face L₁).card_eq, (triangle_face L₂).card_eq] at hi
  have h2 : 1 < (L₁.val ∩ L₂.val).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
  obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
  obtain ⟨u, xu, yu, E₁⟩ := Diagonal.line_triple (triangle_face L₁) hx₁ hy₁ hxy
  obtain ⟨v, xv, yv, E₂⟩ := Diagonal.line_triple (triangle_face L₂) hx₂ hy₂ hxy
  have e : G.Adj x y := side_mem hx₁ hy₁ hxy
  exact hne (Subtype.ext (by rw [E₁, E₂, Diagonal.unique h e xu yu xv yv]))

noncomputable def pairsIn (U : Finset (Face G)) : Finset (Finset V) :=
  (comps U).biUnion fun K => K.powersetCard 2

lemma pairsIn_card (U : Finset (Face G)) :
    (pairsIn U).card = ∑ K ∈ comps U, K.card.choose 2 := by
  rw [pairsIn, card_biUnion]
  · exact sum_congr rfl fun K _ => card_powersetCard 2 K
  · intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro P hP₁ hP₂
    obtain ⟨h1, hc1⟩ := mem_powersetCard.mp hP₁
    obtain ⟨h2, _⟩ := mem_powersetCard.mp hP₂
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < P.card)
    exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (h1 hx) (h2 hx)

noncomputable def quadsSame (U : Finset (Face G)) : Finset (Finset V) :=
  (comps U).biUnion fun K => K.powersetCard 4

noncomputable def quadsSplit (U : Finset (Face G)) : Finset (Finset V) :=
  (comps U).offDiag.biUnion fun p =>
    (p.1.powersetCard 2 ×ˢ p.2.powersetCard 2).image fun q => q.1 ∪ q.2

noncomputable def quads (U : Finset (Face G)) : Finset (Finset V) :=
  quadsSame U ∪ quadsSplit U

lemma quadsSame_card (U : Finset (Face G)) :
    (quadsSame U).card = ∑ K ∈ comps U, K.card.choose 4 := by
  rw [quadsSame, card_biUnion]
  · exact sum_congr rfl fun K _ => card_powersetCard 4 K
  · intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro S hS₁ hS₂
    obtain ⟨h1, hc1⟩ := mem_powersetCard.mp hS₁
    obtain ⟨h2, _⟩ := mem_powersetCard.mp hS₂
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
    exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (h1 hx) (h2 hx)

lemma mem_quadsSplit_iff {U : Finset (Face G)} {S : Finset V} :
    S ∈ quadsSplit U ↔ ∃ K₁ ∈ comps U, ∃ K₂ ∈ comps U, K₁ ≠ K₂ ∧
      ∃ P₁ ∈ K₁.powersetCard 2, ∃ P₂ ∈ K₂.powersetCard 2, S = P₁ ∪ P₂ := by
  simp only [quadsSplit, mem_biUnion, mem_offDiag, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨K₁, K₂, ⟨h₁, h₂, hne⟩, P₁, P₂, ⟨hP₁, hP₂⟩, rfl⟩
    exact ⟨K₁, h₁, K₂, h₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩
  · rintro ⟨K₁, h₁, K₂, h₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩
    exact ⟨K₁, K₂, ⟨h₁, h₂, hne⟩, P₁, P₂, ⟨hP₁, hP₂⟩, rfl⟩

lemma quads_disjoint (U : Finset (Face G)) : Disjoint (quadsSame U) (quadsSplit U) := by
  rw [disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨K, hK, hSK⟩ := mem_biUnion.mp hS₁
  obtain ⟨hSKsub, _⟩ := mem_powersetCard.mp hSK
  obtain ⟨K₁, hK₁, K₂, hK₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩ := mem_quadsSplit_iff.mp hS₂
  obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp hP₁
  obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp hP₂
  obtain ⟨x₁, hx₁⟩ := card_pos.mp (by omega : 0 < P₁.card)
  obtain ⟨x₂, hx₂⟩ := card_pos.mp (by omega : 0 < P₂.card)
  have heq₁ : K = K₁ := by
    by_contra h
    exact disjoint_left.mp (comps_pairwiseDisjoint U hK hK₁ h) (hSKsub (mem_union_left P₂ hx₁)) (h1sub hx₁)
  have heq₂ : K = K₂ := by
    by_contra h
    exact disjoint_left.mp (comps_pairwiseDisjoint U hK hK₂ h) (hSKsub (mem_union_right P₁ hx₂)) (h2sub hx₂)
  exact hne (heq₁.symm.trans heq₂)

lemma quads_card_eq_four {U : Finset (Face G)} {S : Finset V} (hS : S ∈ quads U) :
    S.card = 4 := by
  rcases mem_union.mp hS with h1 | h2
  · obtain ⟨K, _, hSK⟩ := mem_biUnion.mp h1
    exact (mem_powersetCard.mp hSK).2
  · obtain ⟨K₁, hK₁, K₂, hK₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩ := mem_quadsSplit_iff.mp h2
    obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp hP₁
    obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp hP₂
    have hd : Disjoint P₁ P₂ :=
      (comps_pairwiseDisjoint U hK₁ hK₂ hne).mono h1sub h2sub
    rw [card_union_of_disjoint hd, h1c, h2c]

lemma quadsSplit_card (U : Finset (Face G)) :
    2 * (quadsSplit U).card =
      ∑ p ∈ (comps U).offDiag, p.1.card.choose 2 * p.2.card.choose 2 := by
  let f (p : Finset V × Finset V) : Finset (Finset V) :=
    (p.1.powersetCard 2 ×ˢ p.2.powersetCard 2).image fun q => q.1 ∪ q.2
  have hf_card : ∀ p ∈ (comps U).offDiag, (f p).card = p.1.card.choose 2 * p.2.card.choose 2 := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    have hdK : Disjoint p.1 p.2 := comps_pairwiseDisjoint U h1 h2 hne
    rw [card_image_of_injOn, card_product, card_powersetCard, card_powersetCard]
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, _⟩ := mem_powersetCard.mp (mem_product.mp hq₁).1
    obtain ⟨h1b, _⟩ := mem_powersetCard.mp (mem_product.mp hq₁).2
    obtain ⟨h2a, _⟩ := mem_powersetCard.mp (mem_product.mp hq₂).1
    obtain ⟨h2b, _⟩ := mem_powersetCard.mp (mem_product.mp hq₂).2
    have hL : q₁.1 = q₂.1 := by
      have := congrArg (· ∩ p.1) heq
      simpa [union_inter_distrib_right, inter_eq_left.mpr h1a, inter_eq_left.mpr h2a,
        disjoint_iff_inter_eq_empty.mp (hdK.symm.mono_left h1b),
        disjoint_iff_inter_eq_empty.mp (hdK.symm.mono_left h2b)] using this
    have hR : q₁.2 = q₂.2 := by
      have := congrArg (· ∩ p.2) heq
      simpa [union_inter_distrib_right, inter_eq_left.mpr h1b, inter_eq_left.mpr h2b,
        disjoint_iff_inter_eq_empty.mp (hdK.mono_left h1a),
        disjoint_iff_inter_eq_empty.mp (hdK.mono_left h2a)] using this
    exact Prod.ext hL hR
  have hS_deg : ∀ S ∈ quadsSplit U,
      ((comps U).offDiag.filter fun p => S ∈ f p).card = 2 := by
    intro S hS
    obtain ⟨K₁, hK₁, K₂, hK₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩ := mem_quadsSplit_iff.mp hS
    obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp hP₁
    obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp hP₂
    have heq : (comps U).offDiag.filter (fun p => P₁ ∪ P₂ ∈ f p) = {(K₁, K₂), (K₂, K₁)} := by
      ext ⟨A, B⟩
      simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hA, hB, hAB⟩, hmem⟩
        obtain ⟨⟨Q₁, Q₂⟩, hQ, hEq⟩ := mem_image.mp hmem
        obtain ⟨hQ1s, hQ1c⟩ := mem_powersetCard.mp (mem_product.mp hQ).1
        obtain ⟨hQ2s, hQ2c⟩ := mem_powersetCard.mp (mem_product.mp hQ).2
        obtain ⟨x, hx⟩ := card_pos.mp (by rw [hQ1c]; decide : 0 < Q₁.card)
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [hQ2c]; decide : 0 < Q₂.card)
        have hxP : x ∈ P₁ ∪ P₂ := hEq ▸ mem_union_left Q₂ hx
        have hyP : y ∈ P₁ ∪ P₂ := hEq ▸ mem_union_right Q₁ hy
        have hA_eq : A = K₁ ∨ A = K₂ := by
          rcases mem_union.mp hxP with hx₁ | hx₂
          · left; by_contra h
            exact disjoint_left.mp (comps_pairwiseDisjoint U hA hK₁ h) (hQ1s hx) (h1sub hx₁)
          · right; by_contra h
            exact disjoint_left.mp (comps_pairwiseDisjoint U hA hK₂ h) (hQ1s hx) (h2sub hx₂)
        have hB_eq : B = K₁ ∨ B = K₂ := by
          rcases mem_union.mp hyP with hy₁ | hy₂
          · left; by_contra h
            exact disjoint_left.mp (comps_pairwiseDisjoint U hB hK₁ h) (hQ2s hy) (h1sub hy₁)
          · right; by_contra h
            exact disjoint_left.mp (comps_pairwiseDisjoint U hB hK₂ h) (hQ2s hy) (h2sub hy₂)
        rcases hA_eq with rfl | rfl <;> rcases hB_eq with rfl | rfl
        · exact (hAB rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hAB rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hK₁, hK₂, hne⟩, mem_image.mpr ⟨(P₁, P₂), mem_product.mpr ⟨hP₁, hP₂⟩, rfl⟩⟩
        · exact ⟨⟨hK₂, hK₁, hne.symm⟩,
            mem_image.mpr ⟨(P₂, P₁), mem_product.mpr ⟨hP₂, hP₁⟩, union_comm P₂ P₁⟩⟩
    rw [heq, card_pair (by intro h; exact hne (congrArg Prod.fst h))]
  have hdbl : ∑ S ∈ quadsSplit U, ((comps U).offDiag.filter fun p => S ∈ f p).card =
      ∑ p ∈ (comps U).offDiag, (f p).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_filter, show (quadsSplit U).filter (· ∈ f p) = f p by
      ext S; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hS => mem_biUnion.mpr ⟨p, hp, hS⟩]
  rw [sum_congr rfl hS_deg, sum_const, smul_eq_mul, mul_comm] at hdbl
  rw [hdbl, sum_congr rfl hf_card]

lemma quads_card_identity (U : Finset (Face G)) :
    2 * ((quads U).card : ℤ) +
      ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) =
      ((pairsIn U).card : ℤ) ^ 2 := by
  have hq : (quads U).card = (quadsSame U).card + (quadsSplit U).card :=
    card_union_of_disjoint (quads_disjoint U)
  have hsq : ((pairsIn U).card : ℤ) ^ 2 =
      (∑ K ∈ comps U, (K.card.choose 2 : ℤ) ^ 2) +
      ∑ p ∈ (comps U).offDiag, (p.1.card.choose 2 : ℤ) * (p.2.card.choose 2 : ℤ) := by
    rw [pairsIn_card, Nat.cast_sum, sq, sum_mul_sum, ← sum_product',
      ← diag_union_offDiag (comps U), sum_union (disjoint_diag_offDiag (comps U))]
    congr 1
    simp [Finset.diag, sq]
  have hsp : 2 * ((quadsSplit U).card : ℤ) =
      ∑ p ∈ (comps U).offDiag, (p.1.card.choose 2 : ℤ) * (p.2.card.choose 2 : ℤ) := by
    exact_mod_cast quadsSplit_card U
  have hsa : ((quadsSame U).card : ℤ) = ∑ K ∈ comps U, (K.card.choose 4 : ℤ) := by
    exact_mod_cast quadsSame_card U
  have hqZ : ((quads U).card : ℤ) = (quadsSame U).card + (quadsSplit U).card := by
    exact_mod_cast hq
  rw [sum_sub_distrib, ← mul_sum]
  linarith

noncomputable def quadsInj (U : Finset (Face G)) : Finset (Finset V) :=
  (quads U).filter fun S => ∃ x ∈ S, 2 ≤ hit G S x

noncomputable def crossDir (U : Finset (Face G)) : Finset (V × V) :=
  (vertexUnion U ×ˢ vertexUnion U).filter fun p => G.Adj p.1 p.2 ∧ comp U p.1 ≠ comp U p.2

lemma crossDir_card (U : Finset (Face G)) :
    ((crossDir U).card : ℤ) =
      mass G (vertexUnion U) (vertexUnion U) - ∑ K ∈ comps U, mass G K K := by
  have htot : mass G (vertexUnion U) (vertexUnion U) =
      ∑ p ∈ vertexUnion U ×ˢ vertexUnion U, edge G p.1 p.2 := by
    unfold mass hit
    rw [sum_product]
  have hint : ∑ K ∈ comps U, mass G K K =
      ∑ p ∈ (vertexUnion U ×ˢ vertexUnion U).filter (fun p => comp U p.1 = comp U p.2),
        edge G p.1 p.2 := by
    have hpart : (vertexUnion U ×ˢ vertexUnion U).filter (fun p => comp U p.1 = comp U p.2) =
        (comps U).biUnion (fun K => K ×ˢ K) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_biUnion]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨comp U x, mem_image_of_mem _ hx, mem_comp_self hx, hxy ▸ mem_comp_self hy⟩
      · rintro ⟨K, hK, hx, hy⟩
        obtain ⟨v, _, rfl⟩ := mem_image.mp hK
        exact ⟨⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1⟩,
          (comp_eq_of_mem hx).trans (comp_eq_of_mem hy).symm⟩
    rw [hpart, sum_biUnion]
    · refine sum_congr rfl fun K _ => ?_
      unfold mass hit
      rw [sum_product]
    · intro K₁ hK₁ K₂ hK₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p hp₁ hp₂
      exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne)
        (mem_product.mp hp₁).1 (mem_product.mp hp₂).1
  have hsplit := sum_filter_add_sum_filter_not (vertexUnion U ×ˢ vertexUnion U)
    (fun p : V × V => comp U p.1 = comp U p.2) (fun p => edge G p.1 p.2)
  have hcr : ((crossDir U).card : ℤ) =
      ∑ p ∈ (vertexUnion U ×ˢ vertexUnion U).filter (fun p => ¬ comp U p.1 = comp U p.2),
        edge G p.1 p.2 := by
    unfold crossDir
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hc : comp U p.1 = comp U p.2 <;> by_cases ha : G.Adj p.1 p.2 <;>
      simp [hc, ha, edge]
  linarith

lemma choose_two_int (s : ℕ) (hs : 3 ≤ s) :
    2 * (s.choose 2 : ℤ) = (s : ℤ) * ((s : ℤ) - 1) := by
  have hk : s.choose 2 * 2 = s * (s - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self s).two_dvd]
  have hk' : (s.choose 2 : ℤ) * 2 = (s : ℤ) * ((s - 1 : ℕ) : ℤ) := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one] at hk'
  linarith

lemma choose_four_int (s : ℕ) (hs : 3 ≤ s) :
    24 * (s.choose 4 : ℤ) = (s : ℤ) * ((s : ℤ) - 1) * ((s : ℤ) - 2) * ((s : ℤ) - 3) := by
  have hk : s.choose 4 * 24 = s * (s - 1) * (s - 2) * (s - 3) := by
    have h4 := Nat.descFactorial_eq_factorial_mul_choose s 4
    have hd : s.descFactorial 4 = s * (s - 1) * (s - 2) * (s - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hd, show Nat.factorial 4 = 24 by decide] at h4
    linarith
  have hk' : (s.choose 4 : ℤ) * 24 =
      (s : ℤ) * ((s - 1 : ℕ) : ℤ) * ((s - 2 : ℕ) : ℤ) * ((s - 3 : ℕ) : ℤ) := by
    exact_mod_cast hk
  rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (by omega : 2 ≤ s),
    Nat.cast_sub (by omega : 3 ≤ s)] at hk'
  push_cast at hk'
  linarith

lemma face_inter_le_one (h : G.IsSRGWith 99 14 1 2) {L₁ L₂ : Face G} (hne : L₁ ≠ L₂) :
    (L₁.val ∩ L₂.val).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
  obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
  obtain ⟨u, xu, yu, E₁⟩ := Diagonal.line_triple (triangle_face L₁) hx₁ hy₁ hxy
  obtain ⟨v, xv, yv, E₂⟩ := Diagonal.line_triple (triangle_face L₂) hx₂ hy₂ hxy
  have e : G.Adj x y := side_mem hx₁ hy₁ hxy
  exact hne (Subtype.ext (by rw [E₁, E₂, Diagonal.unique h e xu yu xv yv]))

lemma facesIn_biUnion_val {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U) :
    (facesIn U K).biUnion (fun L => L.val) = K := by
  ext x
  simp only [mem_biUnion, facesIn, mem_filter]
  constructor
  · rintro ⟨L, ⟨_, hsub⟩, hxL⟩
    exact hsub hxL
  · intro hxK
    obtain ⟨v, _, rfl⟩ := mem_image.mp hK
    have hxU : x ∈ vertexUnion U := (mem_filter.mp hxK).1
    obtain ⟨L, hLU, hxL⟩ := mem_biUnion.mp hxU
    exact ⟨L, ⟨hLU, (face_subset_comp_iff (mem_image_of_mem _ (by
      obtain ⟨L', hL', hvL'⟩ := mem_biUnion.mp (mem_filter.mp hxK).1
      exact (mem_filter.mp hxK).1)) hLU).mpr ⟨x, hxL, by
        rw [comp_eq_of_mem hxK]; exact hxK⟩ |> fun hsub => by
        rw [comp_eq_of_mem hxK] at hsub; exact hsub⟩, hxL⟩

lemma walk_exit {U : Finset (Face G)} {S : Finset V} {x y : V}
    (p : (subGraph U).Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ w ∉ S, (subGraph U).Adj u w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a, hx, b, hb, hab⟩

lemma comp_card_le_two_mul_faces_add_one {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U) :
    K.card ≤ 2 * (facesIn U K).card + 1 := by
  let F := facesIn U K
  have hF_union : F.biUnion (fun L => L.val) = K := facesIn_biUnion_val hK
  have hstep : ∀ d : ℕ, ∀ A : Finset (Face G), A ⊆ F → A.Nonempty → (F \ A).card = d →
      (A.biUnion (fun L => L.val)).card ≤ 2 * A.card + 1 →
      K.card ≤ 2 * F.card + 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro A hAF hAne hd hbound
      let S := A.biUnion (fun L => L.val)
      change S.card ≤ 2 * A.card + 1 at hbound
      have hSK : S ⊆ K := by
        rw [← hF_union]
        exact biUnion_subset_biUnion_of_subset_left (fun L : Face G => L.val) hAF
      by_cases hEq : S = K
      · rw [← hEq]
        have hA_le : A.card ≤ F.card := card_le_card hAF
        omega
      · have hne_sdiff : (K \ S).Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty, ne_eq, sdiff_eq_empty_iff_subset]
          intro hKS
          exact hEq (Subset.antisymm hSK hKS)
        obtain ⟨y, hy⟩ := hne_sdiff
        obtain ⟨hyK, hyS⟩ := mem_sdiff.mp hy
        obtain ⟨L₀, hL₀A⟩ := hAne
        obtain ⟨x, hxL₀⟩ := card_pos.mp (by rw [(triangle_face L₀).card_eq]; decide : 0 < L₀.val.card)
        have hxS : x ∈ S := mem_biUnion.mpr ⟨L₀, hL₀A, hxL₀⟩
        have hxK : x ∈ K := hSK hxS
        obtain ⟨v, _, hKv⟩ := mem_image.mp hK
        have hr : (subGraph U).Reachable x y := by
          rw [← hKv] at hxK hyK
          exact (mem_filter.mp hxK).2.symm.trans (mem_filter.mp hyK).2
        obtain ⟨p⟩ := hr
        obtain ⟨u, huS, w, hwS, huw⟩ := walk_exit p hxS hyS
        obtain ⟨_, L, hLU, huL, hwL⟩ := huw
        have hLF : L ∈ F := mem_filter.mpr ⟨hLU, (face_subset_comp_iff hK hLU).mpr ⟨u, huL, hSK huS⟩⟩
        have hLnotA : L ∉ A := fun hLA => hwS (mem_biUnion.mpr ⟨L, hLA, hwL⟩)
        let A' := insert L A
        have hA'F : A' ⊆ F := insert_subset hLF hAF
        have hA'ne : A'.Nonempty := ⟨L, mem_insert_self L A⟩
        have hd' : (F \ A').card < d := by
          have h1 := card_sdiff_add_card_eq_card hAF
          have h2 := card_sdiff_add_card_eq_card hA'F
          rw [card_insert_of_notMem hLnotA] at h2
          omega
        have hS' : A'.biUnion (fun M => M.val) = L.val ∪ S := biUnion_insert
        have hinter : 1 ≤ (L.val ∩ S).card := card_pos.mpr ⟨u, mem_inter.mpr ⟨huL, huS⟩⟩
        have hbound' : (A'.biUnion (fun M => M.val)).card ≤ 2 * A'.card + 1 := by
          rw [hS', card_insert_of_notMem hLnotA]
          have hu := card_union_add_card_inter L.val S
          rw [(triangle_face L).card_eq] at hu
          omega
        exact ih (F \ A').card hd' A' hA'F hA'ne rfl hbound'
  have hFpos : 0 < F.card := by
    have h1 := (comp_card_ge_three hK).2
    change 1 ≤ F.card at h1
    omega
  obtain ⟨L₀, hL₀⟩ := card_pos.mp hFpos
  refine hstep (F \ {L₀}).card {L₀} (singleton_subset_iff.mpr hL₀) (singleton_nonempty L₀) rfl ?_
  rw [singleton_biUnion, (triangle_face L₀).card_eq, card_singleton]

lemma comp_card_ne_four (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) : K.card ≠ 4 := by
  intro h4
  have h1 := comp_card_le_two_mul_faces_add_one hK
  have h2 := facesIn_card_four (U := U) h h4
  omega

lemma no_three_triangles_on_six (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK6 : K.card = 6) : (facesIn U K).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hT3⟩ := exists_subset_card_eq (by omega : 3 ≤ (facesIn U K).card)
  obtain ⟨L₁, L₂, L₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hT3
  have hL₁ : L₁ ∈ facesIn U K := hTsub (by simp)
  have hL₂ : L₂ ∈ facesIn U K := hTsub (by simp)
  have hL₃ : L₃ ∈ facesIn U K := hTsub (by simp)
  have hs₁ : L₁.val ⊆ K := (mem_filter.mp hL₁).2
  have hs₂ : L₂.val ⊆ K := (mem_filter.mp hL₂).2
  have hs₃ : L₃.val ⊆ K := (mem_filter.mp hL₃).2
  have hi12 : (L₁.val ∩ L₂.val).card ≤ 1 := face_inter_le_one h h12
  have hi13 : (L₁.val ∩ L₃.val).card ≤ 1 := face_inter_le_one h h13
  have hi23 : (L₂.val ∩ L₃.val).card ≤ 1 := face_inter_le_one h h23
  have hu3 : ((L₁.val ∪ L₂.val) ∪ L₃.val).card ≤ 6 :=
    hK6 ▸ card_le_card (union_subset (union_subset hs₁ hs₂) hs₃)
  have heq1 := card_union_add_card_inter L₁.val L₂.val
  have heq2 := card_union_add_card_inter (L₁.val ∪ L₂.val) L₃.val
  have heq3 := card_union_add_card_inter (L₁.val ∩ L₃.val) (L₂.val ∩ L₃.val)
  have hdist : (L₁.val ∪ L₂.val) ∩ L₃.val = (L₁.val ∩ L₃.val) ∪ (L₂.val ∩ L₃.val) :=
    union_inter_distrib_right L₁.val L₂.val L₃.val
  have htri : (L₁.val ∩ L₃.val) ∩ (L₂.val ∩ L₃.val) = L₁.val ∩ L₂.val ∩ L₃.val := by
    ext x; simp only [mem_inter]; tauto
  rw [(triangle_face L₁).card_eq, (triangle_face L₂).card_eq] at heq1
  rw [(triangle_face L₃).card_eq, hdist] at heq2
  rw [htri] at heq3
  have h12eq : (L₁.val ∩ L₂.val).card = 1 := by omega
  have h13eq : (L₁.val ∩ L₃.val).card = 1 := by omega
  have h23eq : (L₂.val ∩ L₃.val).card = 1 := by omega
  have h123eq : (L₁.val ∩ L₂.val ∩ L₃.val).card = 0 := by omega
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (L₁.val ∩ L₃.val).card)
  obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (L₁.val ∩ L₂.val).card)
  obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (L₂.val ∩ L₃.val).card)
  obtain ⟨ha₁, ha₃⟩ := mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inter.mp hb
  obtain ⟨hc₂, hc₃⟩ := mem_inter.mp hc
  have h123empty : L₁.val ∩ L₂.val ∩ L₃.val = ∅ := card_eq_zero.mp h123eq
  have hc_not1 : c ∉ L₁.val := fun hc₁ => by
    have : c ∈ L₁.val ∩ L₂.val ∩ L₃.val := mem_inter.mpr ⟨mem_inter.mpr ⟨hc₁, hc₂⟩, hc₃⟩
    rw [h123empty] at this
    exact notMem_empty c this
  have hab : a ≠ b := fun e => by
    subst e
    have : a ∈ L₁.val ∩ L₂.val ∩ L₃.val := mem_inter.mpr ⟨mem_inter.mpr ⟨ha₁, hb₂⟩, ha₃⟩
    rw [h123empty] at this
    exact notMem_empty a this
  have hca : G.Adj c a := side_mem hc₃ ha₃ (fun e => hc_not1 (e ▸ ha₁))
  have hcb : G.Adj c b := side_mem hc₂ hb₂ (fun e => hc_not1 (e ▸ hb₁))
  exact hab (lone_contact h hc_not1 ha₁ hb₁ hca hcb)

lemma comp_card_ne_six (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) : K.card ≠ 6 := by
  intro h6
  have h1 := comp_card_le_two_mul_faces_add_one hK
  have h2 := no_three_triangles_on_six (U := U) h h6
  omega

lemma facesIn_degree_moment (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V} :
    18 * (facesIn U K).card ≤ K.card * (K.card + 3) := by
  let F := facesIn U K
  let adjF (x y : V) : Prop := x ≠ y ∧ ∃ L ∈ F, x ∈ L.val ∧ y ∈ L.val
  let nbrF (v : V) : Finset V := K.filter (adjF v)
  let fv (v : V) : ℕ := (F.filter fun L => v ∈ L.val).card
  have hnbr_eq : ∀ v ∈ K, nbrF v = (F.filter fun L => v ∈ L.val).biUnion fun L => L.val.erase v := by
    intro v _
    ext y
    simp only [nbrF, adjF, mem_filter, mem_biUnion, mem_erase]
    constructor
    · rintro ⟨_, hne, L, hLF, hvL, hyL⟩
      exact ⟨L, ⟨hLF, hvL⟩, hne.symm, hyL⟩
    · rintro ⟨L, ⟨hLF, hvL⟩, hyne, hyL⟩
      exact ⟨(mem_filter.mp hLF).2 hyL, hyne.symm, L, hLF, hvL, hyL⟩
  have hnbr_card : ∀ v ∈ K, (nbrF v).card = 2 * fv v := by
    intro v hv
    rw [hnbr_eq v hv, card_biUnion]
    · have hpt : ∀ L ∈ F.filter (fun L => v ∈ L.val), (L.val.erase v).card = 2 := fun L hL => by
        rw [card_erase_of_mem (mem_filter.mp hL).2, (triangle_face L).card_eq]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    · intro L₁ hL₁ L₂ hL₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro y hy₁ hy₂
      have hv1 : v ∈ L₁.val := (mem_filter.mp hL₁).2
      have hv2 : v ∈ L₂.val := (mem_filter.mp hL₂).2
      have hsub : ({v, y} : Finset V) ⊆ L₁.val ∩ L₂.val := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hv1, hv2⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_of_mem_erase hy₁, mem_of_mem_erase hy₂⟩
      have hc := card_le_card hsub
      rw [card_pair (ne_of_mem_erase hy₁).symm] at hc
      have h1 := face_inter_le_one h hne
      omega
  have hsum_fv : ∑ v ∈ K, fv v = 3 * F.card := by
    simp only [fv, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    have hpt : ∀ L ∈ F, ∑ v ∈ K, (if v ∈ L.val then 1 else 0) = 3 := by
      intro L hL
      rw [← sum_filter]
      have hfeq : K.filter (fun v => v ∈ L.val) = L.val := by
        ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => (mem_filter.mp hL).2 hv
      rw [hfeq, sum_const, smul_eq_mul, mul_one, (triangle_face L).card_eq]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm, card_eq_sum_ones]
  let P : Finset (V × (V × V)) :=
    (K ×ˢ K.offDiag).filter fun t => adjF t.1 t.2.1 ∧ adjF t.1 t.2.2
  have hP_lo : (30 * (F.card : ℤ) - 8 * (K.card : ℤ)) ≤ (P.card : ℤ) := by
    have hbyv : P.card = ∑ v ∈ K, ((nbrF v).offDiag).card := by
      have hbij : P.card = ∑ v ∈ K, (K.offDiag.filter fun p => adjF v p.1 ∧ adjF v p.2).card := by
        simp only [P, card_eq_sum_ones, sum_filter, sum_product]
      rw [hbij]
      refine sum_congr rfl fun v hv => ?_
      congr 1
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag, nbrF]
      tauto
    have hterm : ∀ v ∈ K, 10 * (fv v : ℤ) - 8 ≤ (((nbrF v).offDiag).card : ℤ) := by
      intro v hv
      have hco : ((nbrF v).offDiag).card = (nbrF v).card * (nbrF v).card - (nbrF v).card :=
        offDiag_card (s := nbrF v)
      rw [hnbr_card v hv] at hco
      have hle : 2 * fv v ≤ 2 * fv v * (2 * fv v) := by
        rcases eq_or_ne (fv v) 0 with h0 | hne
        · simp [h0]
        · nlinarith
      have hZ : (((nbrF v).offDiag).card : ℤ) = (2 * (fv v : ℤ)) * (2 * (fv v : ℤ)) - 2 * (fv v : ℤ) := by
        have h1 : (((nbrF v).offDiag).card : ℤ) = ((2 * fv v * (2 * fv v) - 2 * fv v : ℕ) : ℤ) :=
          by exact_mod_cast hco
        rw [Nat.cast_sub hle] at h1
        push_cast at h1
        exact h1
      rw [hZ]
      rcases le_or_gt (fv v) 1 with h1 | h1
      · have : (fv v : ℤ) = 0 ∨ (fv v : ℤ) = 1 := by omega
        rcases this with h' | h' <;> rw [h'] <;> norm_num
      · have : (2 : ℤ) ≤ fv v := by exact_mod_cast h1
        nlinarith
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hfvZ : (∑ v ∈ K, (fv v : ℤ)) = 3 * (F.card : ℤ) := by exact_mod_cast hsum_fv
    have hPZ : (P.card : ℤ) = ∑ v ∈ K, (((nbrF v).offDiag).card : ℤ) := by exact_mod_cast hbyv
    linarith
  have hP_hi : (P.card : ℤ) ≤ 2 * (K.card : ℤ) * ((K.card : ℤ) - 1) - 6 * (F.card : ℤ) := by
    have hbyp : P.card = ∑ p ∈ K.offDiag, (K.filter fun v => adjF v p.1 ∧ adjF v p.2).card := by
      simp only [P, card_eq_sum_ones, sum_filter, sum_product]
      rw [sum_comm]
    let Eset : Finset (V × V) := K.offDiag.filter fun p => adjF p.1 p.2
    have hEcard : Eset.card = 6 * F.card := by
      have hbi : Eset = F.biUnion fun L => L.val.offDiag := by
        ext ⟨x, y⟩
        simp only [Eset, mem_filter, mem_offDiag, adjF, mem_biUnion]
        constructor
        · rintro ⟨⟨_, _, hne⟩, _, L, hLF, hxL, hyL⟩
          exact ⟨L, hLF, hxL, hyL, hne⟩
        · rintro ⟨L, hLF, hxL, hyL, hne⟩
          have hsub := (mem_filter.mp hLF).2
          exact ⟨⟨hsub hxL, hsub hyL, hne⟩, hne, L, hLF, hxL, hyL⟩
      rw [hbi, card_biUnion]
      · have hpt : ∀ L ∈ F, L.val.offDiag.card = 6 := fun L _ => by
          rw [offDiag_card, (triangle_face L).card_eq]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
      · intro L₁ hL₁ L₂ hL₂ hne
        change Disjoint _ _
        rw [disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        obtain ⟨hx1, hy1, hxy⟩ := mem_offDiag.mp h1
        obtain ⟨hx2, hy2, _⟩ := mem_offDiag.mp h2
        have hsub : ({x, y} : Finset V) ⊆ L₁.val ∩ L₂.val := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨hx1, hx2⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hy1, hy2⟩
        have hc := card_le_card hsub
        rw [card_pair hxy] at hc
        have hle := face_inter_le_one h hne
        omega
    have hpt_hi : ∀ p ∈ K.offDiag,
        (K.filter fun v => adjF v p.1 ∧ adjF v p.2).card ≤ if p ∈ Eset then 1 else 2 := by
      intro p hp
      obtain ⟨_, _, hne⟩ := mem_offDiag.mp hp
      have hsub : (K.filter fun v => adjF v p.1 ∧ adjF v p.2) ⊆
          (G.commonNeighbors p.1 p.2).toFinset := by
        intro v hv
        obtain ⟨_, ⟨hvp1, L₁, _, hv1, hp1⟩, ⟨hvp2, L₂, _, hv2, hp2⟩⟩ := mem_filter.mp hv
        rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors]
        exact ⟨side_mem hp1 hv1 hvp1.symm, side_mem hp2 hv2 hvp2.symm⟩
      have hc := card_le_card hsub
      rw [Set.toFinset_card] at hc
      by_cases hpE : p ∈ Eset
      · rw [ite_eq_left hpE]
        obtain ⟨_, _, L, _, hp1, hp2⟩ := mem_filter.mp hpE
        have hadj : G.Adj p.1 p.2 := side_mem hp1 hp2 hne
        rw [h.of_adj p.1 p.2 hadj] at hc
        exact hc
      · rw [ite_eq_right hpE]
        by_cases hadj : G.Adj p.1 p.2
        · rw [h.of_adj p.1 p.2 hadj] at hc; omega
        · rw [h.of_not_adj hne hadj] at hc; exact hc
    have hsum := sum_le_sum hpt_hi
    rw [← hbyp] at hsum
    have hsplit : ∑ p ∈ K.offDiag, (if p ∈ Eset then 1 else 2) =
        2 * K.offDiag.card - Eset.card := by
      have h1 : ∑ p ∈ K.offDiag, (if p ∈ Eset then 1 else 2) + Eset.card = 2 * K.offDiag.card := by
        have hEsub : Eset ⊆ K.offDiag := filter_subset _ _
        have heq : ∑ p ∈ K.offDiag, (if p ∈ Eset then 1 else 2) + ∑ p ∈ K.offDiag, (if p ∈ Eset then 1 else 0) =
            ∑ _p ∈ K.offDiag, 2 := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun p _ => by split <;> norm_num
        have hEsum : ∑ p ∈ K.offDiag, (if p ∈ Eset then 1 else 0) = Eset.card := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hEsub, sum_const, smul_eq_mul, mul_one]
        rw [hEsum, sum_const, smul_eq_mul, mul_comm] at heq
        exact heq
      omega
    have hKoff : (K.offDiag.card : ℤ) = (K.card : ℤ) * ((K.card : ℤ) - 1) := by
      have hco := offDiag_card (s := K)
      by_cases h0 : K.card = 0
      · simp [h0, hco]
      · have hle : K.card ≤ K.card * K.card := by nlinarith
        have h1 : (K.offDiag.card : ℤ) = ((K.card * K.card - K.card : ℕ) : ℤ) := by exact_mod_cast hco
        rw [Nat.cast_sub hle] at h1
        push_cast at h1
        linarith
    have hEsub : Eset ⊆ K.offDiag := filter_subset _ _
    have hEle : Eset.card ≤ 2 * K.offDiag.card := (card_le_card hEsub).trans (by omega)
    have hP_le : P.card ≤ 2 * K.offDiag.card - Eset.card := hsplit ▸ hsum
    have hPZ : (P.card : ℤ) ≤ 2 * (K.offDiag.card : ℤ) - (Eset.card : ℤ) := by
      have h1 : (P.card : ℤ) ≤ ((2 * K.offDiag.card - Eset.card : ℕ) : ℤ) := by exact_mod_cast hP_le
      rw [Nat.cast_sub hEle] at h1
      push_cast at h1
      exact h1
    have hEZ : (Eset.card : ℤ) = 6 * (F.card : ℤ) := by exact_mod_cast hEcard
    linarith
  have hfinal : 18 * (F.card : ℤ) ≤ (K.card : ℤ) * ((K.card : ℤ) + 3) := by linarith
  exact_mod_cast hfinal

end Components

end Conway99.Transport
