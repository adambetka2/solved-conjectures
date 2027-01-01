module

public import Conway99.TriangleComponents

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

section Density

open scoped Classical

def intInj2 (s t : ℕ) : ℤ :=
  max 0 (((s - 2).choose 2 : ℤ) * (3 * (t : ℤ)) - 2 * (s.choose 4 : ℤ))

def ValidComp (s t : ℕ) : Prop :=
  3 ≤ s ∧ 1 ≤ t ∧ s ≤ 2 * t + 1 ∧ s ≠ 4 ∧ s ≠ 6 ∧
  54 * (t : ℤ) ≤ 27 * (s : ℤ) + (s : ℤ) ^ 2 ∧
  18 * t ≤ s * (s + 3)

lemma validComp_of_mem (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) : ValidComp K.card (facesIn U K).card := by
  refine ⟨(comp_card_ge_three hK).1, (comp_card_ge_three hK).2,
    comp_card_le_two_mul_faces_add_one hK, comp_card_ne_four h hK, comp_card_ne_six h hK, ?_,
    facesIn_degree_moment h⟩
  have h1 := facesIn_mass_lower h (U := U) (K := K)
  have h2 := mass_upper h K
  linarith

lemma validComp_le_seven {s t : ℕ} (hv : ValidComp s t) (h7 : s ≤ 7) :
    (s = 3 ∧ t = 1) ∨ (s = 5 ∧ t = 2) ∨ (s = 7 ∧ t = 3) := by
  obtain ⟨hs3, ht1, hle, hne4, hne6, _, hdeg⟩ := hv
  have hs : s = 3 ∨ s = 5 ∨ s = 7 := by omega
  rcases hs with rfl | rfl | rfl
  · left; exact ⟨rfl, by omega⟩
  · right; left; exact ⟨rfl, by omega⟩
  · right; right; exact ⟨rfl, by omega⟩

lemma validComp_eight_nine {s t : ℕ} (hv : ValidComp s t) (h8 : 8 ≤ s) (h9 : s ≤ 9) :
    (s = 8 ∧ t = 4) ∨ (s = 9 ∧ t = 4) ∨ (s = 9 ∧ t = 5) ∨ (s = 9 ∧ t = 6) := by
  obtain ⟨_, _, hle, _, _, _, hdeg⟩ := hv
  have hs : s = 8 ∨ s = 9 := by omega
  rcases hs with rfl | rfl
  · left; exact ⟨rfl, by omega⟩
  · have ht : t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases ht with rfl | rfl | rfl
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; exact ⟨rfl, rfl⟩

lemma edges_in_four_le_four (h : G.IsSRGWith 99 14 1 2) {S : Finset V} (hS : S.card = 4) :
    ((S.powersetCard 2).filter fun e => ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y).card ≤ 4 := by
  let E : Finset (Finset V) := (S.powersetCard 2).filter fun e => ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y
  by_contra hgt
  push Not at hgt
  change 4 < E.card at hgt
  have hPcard : (S.powersetCard 2).card = 6 := by rw [card_powersetCard, hS]; decide
  have hEsub : E ⊆ S.powersetCard 2 := filter_subset _ _
  have hdiff_le : (S.powersetCard 2 \ E).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hEsub
    omega
  have hP0_ex : ∃ P₀ ∈ S.powersetCard 2, S.powersetCard 2 \ E ⊆ {P₀} := by
    by_cases hne : (S.powersetCard 2 \ E).Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      refine ⟨P₀, (mem_sdiff.mp hP₀).1, fun Q hQ => mem_singleton.mpr ?_⟩
      exact card_le_one.mp hdiff_le Q hQ P₀ hP₀
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨P₀, hP₀⟩ := card_pos.mp (by omega : 0 < (S.powersetCard 2).card)
      exact ⟨P₀, hP₀, by rw [hne]; exact empty_subset _⟩
  obtain ⟨P₀, hP₀, hdiff_sub⟩ := hP0_ex
  obtain ⟨hP₀sub, hP₀c⟩ := mem_powersetCard.mp hP₀
  obtain ⟨u, v, huv, hP₀eq⟩ := card_eq_two.mp hP₀c
  have hRcard : (S \ P₀).card = 2 := by
    have := card_sdiff_add_card_eq_card hP₀sub
    omega
  obtain ⟨x, y, hxy, hReq⟩ := card_eq_two.mp hRcard
  have huS : u ∈ S := hP₀sub (by rw [hP₀eq]; simp)
  have hvS : v ∈ S := hP₀sub (by rw [hP₀eq]; simp)
  have hxR : x ∈ S \ P₀ := by rw [hReq]; simp
  have hyR : y ∈ S \ P₀ := by rw [hReq]; simp
  have hxS : x ∈ S := (mem_sdiff.mp hxR).1
  have hyS : y ∈ S := (mem_sdiff.mp hyR).1
  have hxnot : x ∉ P₀ := (mem_sdiff.mp hxR).2
  have hynot : y ∉ P₀ := (mem_sdiff.mp hyR).2
  have hAdj_of_ne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ({a, b} : Finset V) ≠ P₀ → G.Adj a b := by
    intro a ha b hb hab hneP
    have hmemP : ({a, b} : Finset V) ∈ S.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨?_, card_pair hab⟩
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact ha
      · rw [mem_singleton.mp hz']; exact hb
    have hmemE : ({a, b} : Finset V) ∈ E := by
      by_contra hnotE
      have := hdiff_sub (mem_sdiff.mpr ⟨hmemP, hnotE⟩)
      exact hneP (mem_singleton.mp this)
    exact (mem_filter.mp hmemE).2 a (by simp) b (by simp) hab
  have hxu_ne : x ≠ u := fun e => hxnot (by rw [hP₀eq, e]; simp)
  have hxv_ne : x ≠ v := fun e => hxnot (by rw [hP₀eq, e]; simp)
  have hyu_ne : y ≠ u := fun e => hynot (by rw [hP₀eq, e]; simp)
  have hyv_ne : y ≠ v := fun e => hynot (by rw [hP₀eq, e]; simp)
  have hadj_xy : G.Adj x y := hAdj_of_ne x hxS y hyS hxy (fun e => hxnot (e ▸ by simp))
  have hadj_xu : G.Adj x u := hAdj_of_ne x hxS u huS hxu_ne (fun e => hxnot (e ▸ by simp))
  have hadj_yu : G.Adj y u := hAdj_of_ne y hyS u huS hyu_ne (fun e => hynot (e ▸ by simp))
  have hadj_xv : G.Adj x v := hAdj_of_ne x hxS v hvS hxv_ne (fun e => hxnot (e ▸ by simp))
  have hadj_yv : G.Adj y v := hAdj_of_ne y hyS v hvS hyv_ne (fun e => hynot (e ▸ by simp))
  exact huv (Diagonal.unique h hadj_xy hadj_xu hadj_yu hadj_xv hadj_yv)

lemma internal_inj_lower (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G)) :
    ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card ≤
      2 * ((quadsInj U ∩ quadsSame U).card : ℤ) := by
  have hpart : quadsInj U ∩ quadsSame U = (comps U).biUnion fun K => quadsInj U ∩ K.powersetCard 4 := by
    ext S
    simp only [mem_inter, quadsSame, mem_biUnion]
    constructor
    · rintro ⟨h1, K, hK, hS⟩; exact ⟨K, hK, h1, hS⟩
    · rintro ⟨K, hK, h1, hS⟩; exact ⟨h1, K, hK, hS⟩
  have hpw : (comps U : Set (Finset V)).PairwiseDisjoint fun K => quadsInj U ∩ K.powersetCard 4 := by
    intro K₁ hK₁ K₂ hK₂ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp (mem_inter.mp h1).2
    obtain ⟨h2s, _⟩ := mem_powersetCard.mp (mem_inter.mp h2).2
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
    exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (h1s hx) (h2s hx)
  rw [hpart, card_biUnion hpw, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun K hK => ?_
  by_cases h4 : K.card < 4
  · have hch4 : K.card.choose 4 = 0 := Nat.choose_eq_zero_of_lt h4
    have hch2 : (K.card - 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h0 : intInj2 K.card (facesIn U K).card = 0 := by
      simp [intInj2, hch4, hch2]
    rw [h0]
    positivity
  · push Not at h4
    let F := facesIn U K
    let EF : Finset (Finset V) := F.biUnion fun L => L.val.powersetCard 2
    have hEF_card : EF.card = 3 * F.card := by
      rw [card_biUnion]
      · have hpt : ∀ L ∈ F, (L.val.powersetCard 2).card = 3 := fun L _ => by
          rw [card_powersetCard, (triangle_face L).card_eq]; decide
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
      · intro L₁ _ L₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro e he₁ he₂
        obtain ⟨h1s, h1c⟩ := mem_powersetCard.mp he₁
        obtain ⟨h2s, _⟩ := mem_powersetCard.mp he₂
        have hc := card_le_card (subset_inter h1s h2s)
        have hle := inter_card_le_one_of_ne h hne
        omega
    have hEF_sub : ∀ e ∈ EF, e ⊆ K ∧ e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y := by
      intro e he
      obtain ⟨L, hLF, heL⟩ := mem_biUnion.mp he
      obtain ⟨heLs, hec⟩ := mem_powersetCard.mp heL
      refine ⟨heLs.trans (mem_filter.mp hLF).2, hec, fun x hx y hy hxy =>
        side_mem (heLs hx) (heLs hy) hxy⟩
    let P : Finset (Finset V × Finset V) :=
      (EF ×ˢ K.powersetCard 4).filter fun p => p.1 ⊆ p.2
    have hP_left : P.card = (K.card - 2).choose 2 * (3 * F.card) := by
      have h1 : P.card = ∑ e ∈ EF, ((K.powersetCard 4).filter fun S => e ⊆ S).card := by
        simp only [P, card_eq_sum_ones, sum_filter, sum_product]
      rw [h1]
      have hpt : ∀ e ∈ EF, ((K.powersetCard 4).filter fun S => e ⊆ S).card = (K.card - 2).choose 2 := by
        intro e he
        obtain ⟨heK, hec, _⟩ := hEF_sub e he
        have hbij : (K.powersetCard 4).filter (fun S => e ⊆ S) =
            ((K \ e).powersetCard 2).image fun T => e ∪ T := by
          ext S
          simp only [mem_filter, mem_powersetCard, mem_image]
          constructor
          · rintro ⟨⟨hSK, hS4⟩, heS⟩
            refine ⟨S \ e, ⟨fun z hz => mem_sdiff.mpr ⟨hSK (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, ?_⟩,
              union_sdiff_of_subset heS⟩
            have := card_sdiff_add_card_eq_card heS
            omega
          · rintro ⟨T, ⟨hTK, hT2⟩, rfl⟩
            have hd : Disjoint e T := disjoint_left.mpr fun z hze hzT => (mem_sdiff.mp (hTK hzT)).2 hze
            refine ⟨⟨union_subset heK (hTK.trans sdiff_subset), ?_⟩, subset_union_left⟩
            rw [card_union_of_disjoint hd, hec, hT2]
        rw [hbij, card_image_of_injOn]
        · rw [card_powersetCard]
          have := card_sdiff_add_card_eq_card heK
          rw [show (K \ e).card = K.card - 2 by omega]
        · intro T₁ hT₁ T₂ hT₂ heq
          have h1s := (mem_powersetCard.mp hT₁).1
          have h2s := (mem_powersetCard.mp hT₂).1
          have hd1 : Disjoint e T₁ := disjoint_left.mpr fun z hze hz => (mem_sdiff.mp (h1s hz)).2 hze
          have hd2 : Disjoint e T₂ := disjoint_left.mpr fun z hze hz => (mem_sdiff.mp (h2s hz)).2 hze
          have := congrArg (· \ e) heq
          simpa [union_sdiff_cancel_left hd1, union_sdiff_cancel_left hd2] using this
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hEF_card, mul_comm]
    have hP_right : P.card ≤ 2 * K.card.choose 4 + 2 * (quadsInj U ∩ K.powersetCard 4).card := by
      have h1 : P.card = ∑ S ∈ K.powersetCard 4, (EF.filter fun e => e ⊆ S).card := by
        simp only [P, card_eq_sum_ones, sum_filter, sum_product]
        rw [sum_comm]
      rw [h1]
      have hpt : ∀ S ∈ K.powersetCard 4,
          (EF.filter fun e => e ⊆ S).card ≤ 2 + if S ∈ quadsInj U then 2 else 0 := by
        intro S hS
        obtain ⟨hSK, hS4⟩ := mem_powersetCard.mp hS
        let ES : Finset (Finset V) :=
          (S.powersetCard 2).filter fun e => ∀ x ∈ e, ∀ y ∈ e, x ≠ y → G.Adj x y
        have hsubE : EF.filter (fun e => e ⊆ S) ⊆ ES := by
          intro e he
          obtain ⟨heF, heS⟩ := mem_filter.mp he
          obtain ⟨_, hec, hadj⟩ := hEF_sub e heF
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨heS, hec⟩, hadj⟩
        have hleES : (EF.filter fun e => e ⊆ S).card ≤ ES.card := card_le_card hsubE
        by_cases hSinj : S ∈ quadsInj U
        · rw [ite_eq_left hSinj]
          exact hleES.trans (edges_in_four_le_four h hS4)
        · rw [ite_eq_right hSinj, add_zero]
          have hSqu : S ∈ quads U := mem_union_left _ (mem_biUnion.mpr ⟨K, hK, hS⟩)
          have hhit_le1 : ∀ x ∈ S, hit G S x ≤ 1 := by
            intro x hx
            by_contra h2
            push Not at h2
            exact hSinj (mem_filter.mpr ⟨hSqu, x, hx, by omega⟩)
          have hES2 : 2 * ES.card ≤ 4 := by
            have hdbl : ∑ e ∈ ES, e.card = ∑ x ∈ S, (ES.filter fun e => x ∈ e).card := by
              have hL : ∑ e ∈ ES, e.card = ∑ e ∈ ES, ∑ x ∈ S, if x ∈ e then 1 else 0 := by
                refine sum_congr rfl fun e he => ?_
                have heS : e ⊆ S := (mem_powersetCard.mp (mem_filter.mp he).1).1
                rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr heS, sum_const,
                  smul_eq_mul, mul_one]
              rw [hL, sum_comm]
              refine sum_congr rfl fun x _ => ?_
              rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            have hleft : ∑ e ∈ ES, e.card = 2 * ES.card := by
              have hc : ∀ e ∈ ES, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
              rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
            have hdeg : ∀ x ∈ S, (ES.filter fun e => x ∈ e).card ≤ 1 := by
              intro x hx
              refine card_le_one.mpr fun e₁ he₁ e₂ he₂ => ?_
              obtain ⟨he₁E, hxe₁⟩ := mem_filter.mp he₁
              obtain ⟨he₂E, hxe₂⟩ := mem_filter.mp he₂
              obtain ⟨h1p, h1a⟩ := mem_filter.mp he₁E
              obtain ⟨h2p, h2a⟩ := mem_filter.mp he₂E
              obtain ⟨h1S, h1c⟩ := mem_powersetCard.mp h1p
              obtain ⟨h2S, h2c⟩ := mem_powersetCard.mp h2p
              obtain ⟨y₁, hy₁⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxe₁, h1c] : (e₁.erase x).card = 1)
              obtain ⟨y₂, hy₂⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxe₂, h2c] : (e₂.erase x).card = 1)
              have hy₁m : y₁ ∈ e₁.erase x := by rw [hy₁]; simp
              have hy₂m : y₂ ∈ e₂.erase x := by rw [hy₂]; simp
              have he₁eq : e₁ = {x, y₁} := by
                rw [← insert_erase hxe₁, hy₁]
              have he₂eq : e₂ = {x, y₂} := by
                rw [← insert_erase hxe₂, hy₂]
              have hy12 : y₁ = y₂ := by
                by_contra hne12
                have hsub : ({y₁, y₂} : Finset V) ⊆ S := by
                  intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact h1S (mem_of_mem_erase hy₁m)
                  · rw [mem_singleton.mp hz']; exact h2S (mem_of_mem_erase hy₂m)
                have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G x z) hsub
                  (fun z _ _ => by unfold edge; split <;> norm_num)
                rw [sum_pair hne12] at hle
                have ha1 : G.Adj x y₁ := h1a x hxe₁ y₁ (mem_of_mem_erase hy₁m) (ne_of_mem_erase hy₁m).symm
                have ha2 : G.Adj x y₂ := h2a x hxe₂ y₂ (mem_of_mem_erase hy₂m) (ne_of_mem_erase hy₂m).symm
                have he1 : edge G x y₁ = 1 := by simp [edge, ha1]
                have he2 : edge G x y₂ = 1 := by simp [edge, ha2]
                have h1x := hhit_le1 x hx
                unfold hit at h1x
                linarith
              rw [he₁eq, he₂eq, hy12]
            calc 2 * ES.card = ∑ x ∈ S, (ES.filter fun e => x ∈ e).card := hleft.symm.trans hdbl
              _ ≤ ∑ _x ∈ S, 1 := sum_le_sum hdeg
              _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, hS4]
          omega
      calc ∑ S ∈ K.powersetCard 4, (EF.filter fun e => e ⊆ S).card
          ≤ ∑ S ∈ K.powersetCard 4, (2 + if S ∈ quadsInj U then 2 else 0) := sum_le_sum hpt
        _ = 2 * K.card.choose 4 + 2 * (quadsInj U ∩ K.powersetCard 4).card := by
            rw [sum_add_distrib, sum_const, card_powersetCard, smul_eq_mul, mul_comm _ 2,
              ← sum_filter, sum_const, smul_eq_mul, mul_comm _ 2,
              show (K.powersetCard 4).filter (fun S => S ∈ quadsInj U) =
                quadsInj U ∩ K.powersetCard 4 by ext S; simp [mem_inter, mem_filter, and_comm]]
    have hP_Z : (((K.card - 2).choose 2 : ℤ) * (3 * ((facesIn U K).card : ℤ))) ≤
        2 * (K.card.choose 4 : ℤ) + 2 * ((quadsInj U ∩ K.powersetCard 4).card : ℤ) := by
      have : (K.card - 2).choose 2 * (3 * F.card) ≤
          2 * K.card.choose 4 + 2 * (quadsInj U ∩ K.powersetCard 4).card := by omega
      exact_mod_cast this
    unfold intInj2
    exact max_le (by positivity) (by linarith)

noncomputable def crossOut (U : Finset (Face G)) (K : Finset V) : ℤ :=
  mass G K (vertexUnion U \ K)

noncomputable def faceOf (U : Finset (Face G)) (y : V) : Finset V :=
  if hy : y ∈ vertexUnion U then (Classical.choose (mem_biUnion.mp hy)).val else ∅

lemma faceOf_spec {U : Finset (Face G)} {y : V} (hy : y ∈ vertexUnion U) :
    ∃ L ∈ U, faceOf U y = L.val ∧ y ∈ L.val := by
  let L := Classical.choose (mem_biUnion.mp hy)
  have hL : L ∈ U ∧ y ∈ L.val := Classical.choose_spec (mem_biUnion.mp hy)
  exact ⟨L, hL.1, by simp [faceOf, dite_eq_left hy, L], hL.2⟩

lemma faceOf_eq_of_card_three {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U)
    (hK3 : K.card = 3) {y : V} (hy : y ∈ K) : faceOf U y = K := by
  have hyU : y ∈ vertexUnion U := by rw [← comps_biUnion_eq]; exact mem_biUnion.mpr ⟨K, hK, hy⟩
  obtain ⟨L, hLU, hfeq, hyL⟩ := faceOf_spec hyU
  have hsub : L.val ⊆ K := (face_subset_comp_iff hK hLU).mpr ⟨y, hyL, hy⟩
  rw [hfeq]
  exact eq_of_subset_of_card_le hsub (by rw [(triangle_face L).card_eq, hK3])

noncomputable def extraAt (U : Finset (Face G)) (K₀ : Finset V) (y : V) : ℤ :=
  2 * ((K₀.card : ℤ) - 3) - 2 * (hit G K₀ y - 1) - ∑ b ∈ (faceOf U y).erase y, hit G K₀ b

noncomputable def extraSum (U : Finset (Face G)) (K₀ : Finset V) : ℤ :=
  ∑ y ∈ vertexUnion U \ K₀, hit G K₀ y * extraAt U K₀ y

lemma crossOut_eq_filter_fst {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U) :
    (((crossDir U).filter fun p => p.1 ∈ K).card : ℤ) = crossOut U K := by
  have hsub : K ⊆ vertexUnion U := by
    rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨K, hK, hz⟩
  have hfeq : (crossDir U).filter (fun p => p.1 ∈ K) =
      (K ×ˢ (vertexUnion U \ K)).filter fun p => G.Adj p.1 p.2 := by
    ext ⟨x, y⟩
    simp only [crossDir, mem_filter, mem_product, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨_, hyU⟩, hadj, hcomp⟩, hxK⟩
      refine ⟨⟨hxK, hyU, fun hyK => hcomp ?_⟩, hadj⟩
      obtain ⟨v, _, rfl⟩ := mem_image.mp hK
      exact (comp_eq_of_mem hxK).trans (comp_eq_of_mem hyK).symm
    · rintro ⟨⟨hxK, hyU, hynotK⟩, hadj⟩
      refine ⟨⟨⟨hsub hxK, hyU⟩, hadj, fun hcomp => hynotK ?_⟩, hxK⟩
      obtain ⟨v, _, rfl⟩ := mem_image.mp hK
      have hxcomp : comp U x = comp U v := comp_eq_of_mem hxK
      rw [← hxcomp, hcomp]
      exact mem_comp_self hyU
  rw [hfeq, card_eq_sum_ones, Nat.cast_sum, sum_filter, sum_product]
  unfold crossOut mass hit
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold edge; split <;> norm_num

lemma crossOut_eq_filter_snd {U : Finset (Face G)} {K : Finset V} (hK : K ∈ comps U) :
    (((crossDir U).filter fun p => p.2 ∈ K).card : ℤ) = crossOut U K := by
  have hcard : ((crossDir U).filter fun p => p.2 ∈ K).card =
      ((crossDir U).filter fun p => p.1 ∈ K).card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hcr, h2⟩ := mem_filter.mp hp
      obtain ⟨hpm, hadj, hc⟩ := mem_filter.mp hcr
      obtain ⟨h1U, h2U⟩ := mem_product.mp hpm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2U, h1U⟩, hadj.symm, hc.symm⟩, h2⟩
    · intro p₁ _ p₂ _ e
      exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · intro p hp
      obtain ⟨hcr, h1⟩ := mem_filter.mp hp
      obtain ⟨hpm, hadj, hc⟩ := mem_filter.mp hcr
      obtain ⟨h1U, h2U⟩ := mem_product.mp hpm
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2U, h1U⟩, hadj.symm, hc.symm⟩, h1⟩, rfl⟩
  rw [hcard]
  exact crossOut_eq_filter_fst hK

lemma weighted_cross_inj_core (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G))
    (useExtra : Bool) (K₀ : Finset V) (hK₀ : useExtra = true → K₀ ∈ comps U) :
    9 * ((crossDir U).card : ℤ) +
      6 * ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K +
      (if useExtra then 3 * extraSum U K₀ else 0) ≤
      6 * ((quadsInj U ∩ quadsSplit U).card : ℤ) := by
  let crossIn (S : Finset V) : Finset (V × V) :=
    (crossDir U).filter fun p => p.1 ∈ S ∧ p.2 ∈ S
  let B : Finset (Finset V) :=
    (quadsInj U ∩ quadsSplit U).filter fun S => (crossIn S).card = 2 ∨ (crossIn S).card = 4
  let w (S : Finset V) : ℕ := if (crossIn S).card = 2 then 2 else 1
  have hB_upper : ∀ S ∈ B, ∑ _p ∈ crossIn S, w S = 4 := by
    intro S hS
    rw [sum_const, smul_eq_mul]
    rcases (mem_filter.mp hS).2 with h2 | h4
    · simp [w, h2]
    · simp [w, h4]
  have hp_lower : ∀ p ∈ crossDir U,
      (6 : ℤ) + 2 * (((comp U p.1).card : ℤ) - 3) + 2 * (((comp U p.2).card : ℤ) - 3) +
      (if useExtra ∧ p.1 ∈ K₀ then extraAt U K₀ p.2 else 0) +
      (if useExtra ∧ p.2 ∈ K₀ then extraAt U K₀ p.1 else 0) ≤
      ((∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨hpmem, hadj, hcomp⟩ := mem_filter.mp hp
    obtain ⟨hxU, hyU⟩ := mem_product.mp hpmem
    obtain ⟨Lx, hLxU, hfx, hxLx⟩ := faceOf_spec hxU
    obtain ⟨Ly, hLyU, hfy, hyLy⟩ := faceOf_spec hyU
    let K₁ := comp U p.1
    let K₂ := comp U p.2
    have hK₁m : K₁ ∈ comps U := mem_image_of_mem _ hxU
    have hK₂m : K₂ ∈ comps U := mem_image_of_mem _ hyU
    have hLxSub : Lx.val ⊆ K₁ := face_subset_comp hLxU hxLx
    have hLySub : Ly.val ⊆ K₂ := face_subset_comp hLyU hyLy
    have hdisjK : Disjoint K₁ K₂ := comps_pairwiseDisjoint U hK₁m hK₂m hcomp
    have hp1K : p.1 ∈ K₁ := mem_comp_self hxU
    have hp2K : p.2 ∈ K₂ := mem_comp_self hyU
    have hp1_not_Ly : p.1 ∉ Ly.val := fun m => disjoint_left.mp hdisjK hp1K (hLySub m)
    have hp2_not_Lx : p.2 ∉ Lx.val := fun m => disjoint_left.mp hdisjK (hLxSub m) hp2K
    let mkS (q : V × V) : Finset V := {p.1, q.1} ∪ {p.2, q.2}
    let Qall : Finset (V × V) := (K₁.erase p.1) ×ˢ (K₂.erase p.2)
    have hQall_inj : (Qall : Set (V × V)).InjOn mkS := by
      intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨ha1, hb1⟩ := mem_product.mp hq₁
      obtain ⟨ha2, hb2⟩ := mem_product.mp hq₂
      have hsub1 : ({p.1, q₁.1} : Finset V) ⊆ K₁ := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp1K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase ha1
      have hsub2 : ({p.2, q₁.2} : Finset V) ⊆ K₂ := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp2K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase hb1
      have hsub1' : ({p.1, q₂.1} : Finset V) ⊆ K₁ := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp1K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase ha2
      have hsub2' : ({p.2, q₂.2} : Finset V) ⊆ K₂ := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp2K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase hb2
      have hL : ({p.1, q₁.1} : Finset V) = {p.1, q₂.1} := by
        have h1 : mkS q₁ ∩ K₁ = mkS q₂ ∩ K₁ := congrArg (· ∩ K₁) heq
        dsimp only [mkS] at h1
        rw [union_inter_distrib_right, union_inter_distrib_right,
          inter_eq_left.mpr hsub1, inter_eq_left.mpr hsub1',
          disjoint_iff_inter_eq_empty.mp (hdisjK.symm.mono_left hsub2),
          disjoint_iff_inter_eq_empty.mp (hdisjK.symm.mono_left hsub2'),
          union_empty, union_empty] at h1
        exact h1
      have hR : ({p.2, q₁.2} : Finset V) = {p.2, q₂.2} := by
        have h1 : mkS q₁ ∩ K₂ = mkS q₂ ∩ K₂ := congrArg (· ∩ K₂) heq
        dsimp only [mkS] at h1
        rw [union_inter_distrib_right, union_inter_distrib_right,
          inter_eq_left.mpr hsub2, inter_eq_left.mpr hsub2',
          disjoint_iff_inter_eq_empty.mp (hdisjK.mono_left hsub1),
          disjoint_iff_inter_eq_empty.mp (hdisjK.mono_left hsub1'),
          empty_union, empty_union] at h1
        exact h1
      have hq1 : q₁.1 = q₂.1 := by
        have hmem : q₁.1 ∈ ({p.1, q₂.1} : Finset V) := hL ▸ by simp
        rcases mem_insert.mp hmem with h1 | h2
        · exact ((ne_of_mem_erase ha1) h1).elim
        · exact mem_singleton.mp h2
      have hq2 : q₁.2 = q₂.2 := by
        have hmem : q₁.2 ∈ ({p.2, q₂.2} : Finset V) := hR ▸ by simp
        rcases mem_insert.mp hmem with h1 | h2
        · exact ((ne_of_mem_erase hb1) h1).elim
        · exact mem_singleton.mp h2
      exact Prod.ext hq1 hq2
    let Q₀ : Finset (V × V) := (Lx.val.erase p.1) ×ˢ (Ly.val.erase p.2)
    let Q₁ : Finset (V × V) := (Lx.val.erase p.1) ×ˢ (K₂ \ Ly.val)
    let Q₂ : Finset (V × V) := (K₁ \ Lx.val) ×ˢ (Ly.val.erase p.2)
    have hQ0sub : Q₀ ⊆ Qall := product_subset_product
      (fun a ha => mem_erase.mpr ⟨ne_of_mem_erase ha, hLxSub (mem_of_mem_erase ha)⟩)
      (fun b hb => mem_erase.mpr ⟨ne_of_mem_erase hb, hLySub (mem_of_mem_erase hb)⟩)
    have hQ1sub : Q₁ ⊆ Qall := product_subset_product
      (fun a ha => mem_erase.mpr ⟨ne_of_mem_erase ha, hLxSub (mem_of_mem_erase ha)⟩)
      (fun b hb => mem_erase.mpr ⟨fun e => (mem_sdiff.mp hb).2 (e ▸ hyLy), (mem_sdiff.mp hb).1⟩)
    have hQ2sub : Q₂ ⊆ Qall := product_subset_product
      (fun a ha => mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ hxLx), (mem_sdiff.mp ha).1⟩)
      (fun b hb => mem_erase.mpr ⟨ne_of_mem_erase hb, hLySub (mem_of_mem_erase hb)⟩)
    have hd01 : Disjoint Q₀ Q₁ := disjoint_left.mpr fun q h0 h1 =>
      (mem_sdiff.mp (mem_product.mp h1).2).2 (mem_of_mem_erase (mem_product.mp h0).2)
    have hd02 : Disjoint Q₀ Q₂ := disjoint_left.mpr fun q h0 h2 =>
      (mem_sdiff.mp (mem_product.mp h2).1).2 (mem_of_mem_erase (mem_product.mp h0).1)
    have hd12 : Disjoint Q₁ Q₂ := disjoint_left.mpr fun q h1 h2 =>
      (mem_sdiff.mp (mem_product.mp h2).1).2 (mem_of_mem_erase (mem_product.mp h1).1)
    have hmk_split : ∀ q ∈ Qall, mkS q ∈ quadsSplit U := by
      intro q hq
      obtain ⟨ha, hb⟩ := mem_product.mp hq
      refine mem_quadsSplit_iff.mpr ⟨K₁, hK₁m, K₂, hK₂m, hcomp, {p.1, q.1}, ?_, {p.2, q.2}, ?_, rfl⟩
      · refine mem_powersetCard.mpr ⟨?_, card_pair (ne_of_mem_erase ha).symm⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp1K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase ha
      · refine mem_powersetCard.mpr ⟨?_, card_pair (ne_of_mem_erase hb).symm⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hp2K
        · rw [mem_singleton.mp hz']; exact mem_of_mem_erase hb
    have hQ1_prop : ∀ q ∈ Q₀ ∪ Q₁,
        mkS q ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S) ∧
        (¬ G.Adj p.1 q.2 ∧ ¬ G.Adj q.1 q.2 → (crossIn (mkS q)).card = 2) := by
      intro q hq
      have hqall : q ∈ Qall := (union_subset hQ0sub hQ1sub) hq
      obtain ⟨ha_all, hb_all⟩ := mem_product.mp hqall
      have haL : q.1 ∈ Lx.val.erase p.1 := by
        rcases mem_union.mp hq with h0 | h1
        · exact (mem_product.mp h0).1
        · exact (mem_product.mp h1).1
      have haNe : q.1 ≠ p.1 := ne_of_mem_erase haL
      have hbNe : q.2 ≠ p.2 := ne_of_mem_erase hb_all
      have hq1K : q.1 ∈ K₁ := mem_of_mem_erase ha_all
      have hq2K : q.2 ∈ K₂ := mem_of_mem_erase hb_all
      have hq1U : q.1 ∈ vertexUnion U := (mem_filter.mp hq1K).1
      have hq2U : q.2 ∈ vertexUnion U := (mem_filter.mp hq2K).1
      have hcomp_q1 : comp U q.1 = K₁ := comp_eq_of_mem hq1K
      have hcomp_q2 : comp U q.2 = K₂ := comp_eq_of_mem hq2K
      have hqa : G.Adj p.1 q.1 := side_mem hxLx (mem_of_mem_erase haL) haNe.symm
      have hna2 : ¬ G.Adj p.2 q.1 := fun e =>
        haNe (lone_contact h hp2_not_Lx (mem_of_mem_erase haL) hxLx e hadj.symm)
      have hq2_not_Lx : q.2 ∉ Lx.val := fun m => disjoint_left.mp hdisjK (hLxSub m) hq2K
      have hnot_both : ¬ (G.Adj p.1 q.2 ∧ G.Adj q.1 q.2) := fun ⟨e1, e2⟩ =>
        haNe (lone_contact h hq2_not_Lx (mem_of_mem_erase haL) hxLx e2.symm e1.symm)
      have hne_p12 : p.1 ≠ p.2 := hadj.ne
      have hne_p1q2 : p.1 ≠ q.2 := fun e => disjoint_left.mp hdisjK hp1K (e ▸ hq2K)
      have hne_p2q1 : p.2 ≠ q.1 := fun e => disjoint_left.mp hdisjK (e ▸ hq1K) hp2K
      have hne_q12 : q.1 ≠ q.2 := fun e => disjoint_left.mp hdisjK hq1K (e ▸ hq2K)
      have hcr_card : (crossIn (mkS q)).card =
          if G.Adj p.1 q.2 ∨ G.Adj q.1 q.2 then 4 else 2 := by
        by_cases h1 : G.Adj p.1 q.2
        · have h2 : ¬ G.Adj q.1 q.2 := fun e => hnot_both ⟨h1, e⟩
          have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1), (p.1, q.2), (q.2, p.1)} := by
            ext ⟨u, v⟩
            simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
              mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
              · exact (huv.ne rfl).elim
              · exact (huc hcomp_q1.symm).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact (huc hcomp_q1).elim
              · exact (huv.ne rfl).elim
              · exact (hna2 huv.symm).elim
              · exact (h2 huv).elim
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact (hna2 huv).elim
              · exact (huv.ne rfl).elim
              · exact (huc hcomp_q2.symm).elim
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact (h2 huv.symm).elim
              · exact (huc hcomp_q2).elim
              · exact (huv.ne rfl).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
              · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
              · exact ⟨⟨⟨hxU, hq2U⟩, h1, by rw [hcomp_q2]; exact hcomp⟩,
                  Or.inl (Or.inl rfl), Or.inr (Or.inr rfl)⟩
              · exact ⟨⟨⟨hq2U, hxU⟩, h1.symm, by rw [hcomp_q2]; exact hcomp.symm⟩,
                  Or.inr (Or.inr rfl), Or.inl (Or.inl rfl)⟩
          rw [ite_eq_left (Or.inl h1), heq,
            card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton, Prod.mk.injEq, not_and]; intro e; exact (hne_p1q2 e).elim
          · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
            exact ⟨fun e => (hne_p12.symm e).elim, fun e => (hbNe.symm e).elim⟩
          · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
            exact ⟨fun e => (hne_p12 e).elim, fun _ e => hbNe.symm e, fun e => (hne_p1q2 e).elim⟩
        · by_cases h2 : G.Adj q.1 q.2
          · have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1), (q.1, q.2), (q.2, q.1)} := by
              ext ⟨u, v⟩
              simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
                mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q1.symm).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact (h1 huv).elim
                · exact (huc hcomp_q1).elim
                · exact (huv.ne rfl).elim
                · exact (hna2 huv.symm).elim
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact (hna2 huv).elim
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q2.symm).elim
                · exact (h1 huv.symm).elim
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                · exact (huc hcomp_q2).elim
                · exact (huv.ne rfl).elim
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
                · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
                · exact ⟨⟨⟨hq1U, hq2U⟩, h2, by rw [hcomp_q1, hcomp_q2]; exact hcomp⟩,
                    Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)⟩
                · exact ⟨⟨⟨hq2U, hq1U⟩, h2.symm, by rw [hcomp_q1, hcomp_q2]; exact hcomp.symm⟩,
                    Or.inr (Or.inr rfl), Or.inl (Or.inr rfl)⟩
            rw [ite_eq_left (Or.inr h2), heq,
              card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp only [mem_singleton, Prod.mk.injEq, not_and]; intro e; exact (hne_q12 e).elim
            · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
              exact ⟨fun e => (hne_p2q1 e).elim, fun _ e => haNe.symm e⟩
            · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
              exact ⟨fun e => (hne_p12 e).elim, fun e => (haNe.symm e).elim, fun e => (hne_p1q2 e).elim⟩
          · have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1)} := by
              ext ⟨u, v⟩
              simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
                mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q1.symm).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact (h1 huv).elim
                · exact (huc hcomp_q1).elim
                · exact (huv.ne rfl).elim
                · exact (hna2 huv.symm).elim
                · exact (h2 huv).elim
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (hna2 huv).elim
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q2.symm).elim
                · exact (h1 huv.symm).elim
                · exact (h2 huv.symm).elim
                · exact (huc hcomp_q2).elim
                · exact (huv.ne rfl).elim
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
                · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
            rw [ite_eq_right (by tauto), heq]
            exact card_pair (fun e => hne_p12 (congrArg Prod.fst e))
      have hhit : 2 ≤ hit G (mkS q) p.1 := by
        have hsub : ({q.1, p.2} : Finset V) ⊆ mkS q := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · simp [mkS]
          · rw [mem_singleton.mp hz']; simp [mkS]
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G p.1 z) hsub
          (fun z _ _ => by unfold edge; split <;> norm_num)
        rw [sum_pair hne_p2q1.symm] at hle
        have h1 : edge G p.1 q.1 = 1 := by simp [edge, hqa]
        have h2 : edge G p.1 p.2 = 1 := by simp [edge, hadj]
        unfold hit
        linarith
      have hsp := hmk_split q hqall
      have hmemInj : mkS q ∈ quadsInj U := mem_filter.mpr ⟨mem_union_right _ hsp, p.1, by simp [mkS], hhit⟩
      have hmemB : mkS q ∈ B := by
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨hmemInj, hsp⟩, ?_⟩
        rw [hcr_card]; split <;> simp
      refine ⟨mem_filter.mpr ⟨hmemB, by simp [mkS], by simp [mkS]⟩, ?_⟩
      intro ⟨h1, h2⟩
      rw [hcr_card, ite_eq_right (by tauto)]
    have hQ2_prop : ∀ q ∈ Q₂,
        mkS q ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S) ∧
        (¬ G.Adj q.1 p.2 ∧ ¬ G.Adj q.1 q.2 → (crossIn (mkS q)).card = 2) := by
      intro q hq
      have hqall : q ∈ Qall := hQ2sub hq
      obtain ⟨ha_all, hb_all⟩ := mem_product.mp hqall
      have hbL : q.2 ∈ Ly.val.erase p.2 := (mem_product.mp hq).2
      have haNe : q.1 ≠ p.1 := ne_of_mem_erase ha_all
      have hbNe : q.2 ≠ p.2 := ne_of_mem_erase hbL
      have hq1K : q.1 ∈ K₁ := mem_of_mem_erase ha_all
      have hq2K : q.2 ∈ K₂ := mem_of_mem_erase hb_all
      have hq1U : q.1 ∈ vertexUnion U := (mem_filter.mp hq1K).1
      have hq2U : q.2 ∈ vertexUnion U := (mem_filter.mp hq2K).1
      have hcomp_q1 : comp U q.1 = K₁ := comp_eq_of_mem hq1K
      have hcomp_q2 : comp U q.2 = K₂ := comp_eq_of_mem hq2K
      have hqb : G.Adj p.2 q.2 := side_mem hyLy (mem_of_mem_erase hbL) hbNe.symm
      have hna1 : ¬ G.Adj p.1 q.2 := fun e =>
        hbNe (lone_contact h hp1_not_Ly (mem_of_mem_erase hbL) hyLy e hadj)
      have hq1_not_Ly : q.1 ∉ Ly.val := fun m => disjoint_left.mp hdisjK hq1K (hLySub m)
      have hnot_both : ¬ (G.Adj q.1 p.2 ∧ G.Adj q.1 q.2) := fun ⟨e1, e2⟩ =>
        hbNe (lone_contact h hq1_not_Ly (mem_of_mem_erase hbL) hyLy e2 e1)
      have hne_p12 : p.1 ≠ p.2 := hadj.ne
      have hne_p1q2 : p.1 ≠ q.2 := fun e => disjoint_left.mp hdisjK hp1K (e ▸ hq2K)
      have hne_p2q1 : p.2 ≠ q.1 := fun e => disjoint_left.mp hdisjK (e ▸ hq1K) hp2K
      have hne_q12 : q.1 ≠ q.2 := fun e => disjoint_left.mp hdisjK hq1K (e ▸ hq2K)
      have hcr_card : (crossIn (mkS q)).card =
          if G.Adj q.1 p.2 ∨ G.Adj q.1 q.2 then 4 else 2 := by
        by_cases h1 : G.Adj q.1 p.2
        · have h2 : ¬ G.Adj q.1 q.2 := fun e => hnot_both ⟨h1, e⟩
          have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1), (q.1, p.2), (p.2, q.1)} := by
            ext ⟨u, v⟩
            simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
              mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
              · exact (huv.ne rfl).elim
              · exact (huc hcomp_q1.symm).elim
              · exact Or.inl ⟨rfl, rfl⟩
              · exact (hna1 huv).elim
              · exact (huc hcomp_q1).elim
              · exact (huv.ne rfl).elim
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · exact (h2 huv).elim
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · exact (huv.ne rfl).elim
              · exact (huc hcomp_q2.symm).elim
              · exact (hna1 huv.symm).elim
              · exact (h2 huv.symm).elim
              · exact (huc hcomp_q2).elim
              · exact (huv.ne rfl).elim
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
              · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
              · exact ⟨⟨⟨hq1U, hyU⟩, h1, by rw [hcomp_q1]; exact hcomp⟩,
                  Or.inl (Or.inr rfl), Or.inr (Or.inl rfl)⟩
              · exact ⟨⟨⟨hyU, hq1U⟩, h1.symm, by rw [hcomp_q1]; exact hcomp.symm⟩,
                  Or.inr (Or.inl rfl), Or.inl (Or.inr rfl)⟩
          rw [ite_eq_left (Or.inl h1), heq,
            card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton, Prod.mk.injEq, not_and]; intro e; exact (hne_p2q1.symm e).elim
          · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
            exact ⟨fun e => (hne_p2q1 e).elim, fun _ e => haNe.symm e⟩
          · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
            exact ⟨fun e => (hne_p12 e).elim, fun e => (haNe.symm e).elim, fun e => (hne_p12 e).elim⟩
        · by_cases h2 : G.Adj q.1 q.2
          · have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1), (q.1, q.2), (q.2, q.1)} := by
              ext ⟨u, v⟩
              simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
                mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q1.symm).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact (hna1 huv).elim
                · exact (huc hcomp_q1).elim
                · exact (huv.ne rfl).elim
                · exact (h1 huv).elim
                · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                · exact (h1 huv.symm).elim
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q2.symm).elim
                · exact (hna1 huv.symm).elim
                · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
                · exact (huc hcomp_q2).elim
                · exact (huv.ne rfl).elim
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
                · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
                · exact ⟨⟨⟨hq1U, hq2U⟩, h2, by rw [hcomp_q1, hcomp_q2]; exact hcomp⟩,
                    Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)⟩
                · exact ⟨⟨⟨hq2U, hq1U⟩, h2.symm, by rw [hcomp_q1, hcomp_q2]; exact hcomp.symm⟩,
                    Or.inr (Or.inr rfl), Or.inl (Or.inr rfl)⟩
            rw [ite_eq_left (Or.inr h2), heq,
              card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            · simp only [mem_singleton, Prod.mk.injEq, not_and]; intro e; exact (hne_q12 e).elim
            · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
              exact ⟨fun e => (hne_p2q1 e).elim, fun _ e => haNe.symm e⟩
            · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
              exact ⟨fun e => (hne_p12 e).elim, fun e => (haNe.symm e).elim, fun e => (hne_p1q2 e).elim⟩
          · have heq : crossIn (mkS q) = {(p.1, p.2), (p.2, p.1)} := by
              ext ⟨u, v⟩
              simp only [crossIn, crossDir, mem_filter, mem_product, mkS, mem_union, mem_insert,
                mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _⟩, huv, huc⟩, (rfl | rfl) | (rfl | rfl), (rfl | rfl) | (rfl | rfl)⟩
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q1.symm).elim
                · exact Or.inl ⟨rfl, rfl⟩
                · exact (hna1 huv).elim
                · exact (huc hcomp_q1).elim
                · exact (huv.ne rfl).elim
                · exact (h1 huv).elim
                · exact (h2 huv).elim
                · exact Or.inr ⟨rfl, rfl⟩
                · exact (h1 huv.symm).elim
                · exact (huv.ne rfl).elim
                · exact (huc hcomp_q2.symm).elim
                · exact (hna1 huv.symm).elim
                · exact (h2 huv.symm).elim
                · exact (huc hcomp_q2).elim
                · exact (huv.ne rfl).elim
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨hxU, hyU⟩, hadj, hcomp⟩, Or.inl (Or.inl rfl), Or.inr (Or.inl rfl)⟩
                · exact ⟨⟨⟨hyU, hxU⟩, hadj.symm, hcomp.symm⟩, Or.inr (Or.inl rfl), Or.inl (Or.inl rfl)⟩
            rw [ite_eq_right (by tauto), heq]
            exact card_pair (fun e => hne_p12 (congrArg Prod.fst e))
      have hhit : 2 ≤ hit G (mkS q) p.2 := by
        have hsub : ({p.1, q.2} : Finset V) ⊆ mkS q := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · simp [mkS]
          · rw [mem_singleton.mp hz']; simp [mkS]
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun z => edge G p.2 z) hsub
          (fun z _ _ => by unfold edge; split <;> norm_num)
        rw [sum_pair hne_p1q2] at hle
        have h1 : edge G p.2 p.1 = 1 := by simp [edge, hadj.symm]
        have h2 : edge G p.2 q.2 = 1 := by simp [edge, hqb]
        unfold hit
        linarith
      have hsp := hmk_split q hqall
      have hmemInj : mkS q ∈ quadsInj U := mem_filter.mpr ⟨mem_union_right _ hsp, p.2, by simp [mkS], hhit⟩
      have hmemB : mkS q ∈ B := by
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨hmemInj, hsp⟩, ?_⟩
        rw [hcr_card]; split <;> simp
      refine ⟨mem_filter.mpr ⟨hmemB, by simp [mkS], by simp [mkS]⟩, ?_⟩
      intro ⟨h1, h2⟩
      rw [hcr_card, ite_eq_right (by tauto)]
    have hLx_er : (Lx.val.erase p.1).card = 2 := by
      rw [card_erase_of_mem hxLx, (triangle_face Lx).card_eq]
    have hLy_er : (Ly.val.erase p.2).card = 2 := by
      rw [card_erase_of_mem hyLy, (triangle_face Ly).card_eq]
    have hQ0_ge : 6 ≤ ∑ q ∈ Q₀, w (mkS q) := by
      have hna_cnt : 2 ≤ (Q₀.filter fun q => ¬ G.Adj q.1 q.2).card := by
        have hQ0c : Q₀.card = 4 := by rw [card_product, hLx_er, hLy_er]
        have hadj_le : (Q₀.filter fun q => G.Adj q.1 q.2).card ≤ 2 := by
          have hsp : (Q₀.filter fun q => G.Adj q.1 q.2).card =
              ∑ a ∈ Lx.val.erase p.1, ((Ly.val.erase p.2).filter fun b => G.Adj a b).card := by
            simp only [Q₀, card_eq_sum_ones, sum_filter, sum_product]
          rw [hsp]
          calc ∑ a ∈ Lx.val.erase p.1, ((Ly.val.erase p.2).filter fun b => G.Adj a b).card
              ≤ ∑ _a ∈ Lx.val.erase p.1, 1 := sum_le_sum fun a ha => card_le_one.mpr fun b hb c hc => by
                have ha_out : a ∉ Ly.val := fun m =>
                  disjoint_left.mp hdisjK (hLxSub (mem_of_mem_erase ha)) (hLySub m)
                exact lone_contact h ha_out (mem_of_mem_erase (mem_filter.mp hb).1)
                  (mem_of_mem_erase (mem_filter.mp hc).1) (mem_filter.mp hb).2 (mem_filter.mp hc).2
            _ = 2 := by rw [sum_const, smul_eq_mul, mul_one, hLx_er]
        have htot := card_filter_add_card_filter_not (s := Q₀) (fun q : V × V => G.Adj q.1 q.2)
        omega
      calc 6 ≤ Q₀.card + (Q₀.filter fun q => ¬ G.Adj q.1 q.2).card := by
            rw [card_product, hLx_er, hLy_er]; omega
        _ = ∑ q ∈ Q₀, (1 + if ¬ G.Adj q.1 q.2 then 1 else 0) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const,
              smul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ Q₀, w (mkS q) := by
            refine sum_le_sum fun q hq => ?_
            by_cases hab : G.Adj q.1 q.2
            · simp [hab, w]; split <;> omega
            · rw [ite_eq_left hab]
              have hna1 : ¬ G.Adj p.1 q.2 := fun e =>
                (ne_of_mem_erase (mem_product.mp hq).2)
                  (lone_contact h hp1_not_Ly (mem_of_mem_erase (mem_product.mp hq).2) hyLy e hadj)
              have h2 := (hQ1_prop q (mem_union_left _ hq)).2 ⟨hna1, hab⟩
              simp [w, h2]
    have hQ1_ge : 2 * ((K₂.card : ℤ) - 3) + (if useExtra ∧ p.2 ∈ K₀ then extraAt U K₀ p.1 else 0) ≤
        ((∑ q ∈ Q₁, w (mkS q) : ℕ) : ℤ) := by
      have hQ1c : (Q₁.card : ℤ) = 2 * ((K₂.card : ℤ) - 3) := by
        have hs := card_sdiff_add_card_eq_card hLySub
        rw [(triangle_face Ly).card_eq] at hs
        have hc : Q₁.card = 2 * (K₂.card - 3) := by rw [card_product, hLx_er]; omega
        have h3le : 3 ≤ K₂.card := (comp_card_ge_three hK₂m).1
        have hZ : (Q₁.card : ℤ) = 2 * ((K₂.card - 3 : ℕ) : ℤ) := by exact_mod_cast hc
        rw [Nat.cast_sub h3le] at hZ
        push_cast at hZ
        exact hZ
      by_cases hex : useExtra ∧ p.2 ∈ K₀
      · rw [ite_eq_left hex]
        have hKeq : K₂ = K₀ := by
          obtain ⟨v, _, hv⟩ := mem_image.mp (hK₀ hex.1)
          have h2 : p.2 ∈ comp U v := hv ▸ hex.2
          rw [← hv]; exact comp_eq_of_mem h2
        have hterm : ∀ q ∈ Q₁,
            (1 : ℤ) + (1 - edge G p.1 q.2 - edge G q.1 q.2) ≤ (w (mkS q) : ℤ) := by
          intro q hq
          by_cases h12 : ¬ G.Adj p.1 q.2 ∧ ¬ G.Adj q.1 q.2
          · have h2 := (hQ1_prop q (mem_union_right _ hq)).2 h12
            have he1 : edge G p.1 q.2 = 0 := by simp [edge, h12.1]
            have he2 : edge G q.1 q.2 = 0 := by simp [edge, h12.2]
            simp [w, h2, he1, he2]
          · have hge1 : 1 ≤ edge G p.1 q.2 + edge G q.1 q.2 := by
              by_cases ha1 : G.Adj p.1 q.2 <;> by_cases ha2 : G.Adj q.1 q.2 <;>
                simp [edge, ha1, ha2] at h12 ⊢
            have hw1 : (1 : ℤ) ≤ w (mkS q) := by unfold w; split <;> norm_num
            linarith
        have hsum_le := sum_le_sum hterm
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
          hQ1c] at hsum_le
        have hsum_e1 : ∑ q ∈ Q₁, edge G p.1 q.2 = 2 * (hit G K₂ p.1 - 1) := by
          rw [show ∑ q ∈ Q₁, edge G p.1 q.2 = ∑ _a ∈ Lx.val.erase p.1, ∑ b ∈ K₂ \ Ly.val, edge G p.1 b by
            exact sum_product _ _ _]
          rw [sum_const, hLx_er, nsmul_eq_mul]
          have hsplit : hit G K₂ p.1 = ∑ b ∈ K₂ \ Ly.val, edge G p.1 b + ∑ b ∈ Ly.val, edge G p.1 b := by
            unfold hit
            rw [← sum_union sdiff_disjoint, sdiff_union_of_subset hLySub]
          have hLy_sum : ∑ b ∈ Ly.val, edge G p.1 b = 1 := by
            rw [sum_eq_single_of_mem p.2 hyLy]
            · simp [edge, hadj]
            · intro b hb hne
              have hna : ¬ G.Adj p.1 b := fun e => hne (lone_contact h hp1_not_Ly hb hyLy e hadj)
              simp [edge, hna]
          push_cast
          linarith
        have hsum_e2 : ∑ q ∈ Q₁, edge G q.1 q.2 ≤ ∑ a ∈ Lx.val.erase p.1, hit G K₂ a := by
          rw [show ∑ q ∈ Q₁, edge G q.1 q.2 = ∑ a ∈ Lx.val.erase p.1, ∑ b ∈ K₂ \ Ly.val, edge G a b by
            exact sum_product _ _ _]
          refine sum_le_sum fun a _ => sum_le_sum_of_subset_of_nonneg sdiff_subset
            fun b _ _ => by unfold edge; split <;> norm_num
        have hNat : ((∑ q ∈ Q₁, w (mkS q) : ℕ) : ℤ) = ∑ q ∈ Q₁, (w (mkS q) : ℤ) := by
          rw [Nat.cast_sum]
        rw [hNat, ← hKeq]
        unfold extraAt
        rw [hfx]
        linarith
      · rw [ite_eq_right hex, add_zero, ← hQ1c]
        have hle : Q₁.card ≤ ∑ q ∈ Q₁, w (mkS q) := by
          calc Q₁.card = ∑ _q ∈ Q₁, 1 := by simp
            _ ≤ ∑ q ∈ Q₁, w (mkS q) := sum_le_sum fun q _ => by unfold w; split <;> omega
        exact_mod_cast hle
    have hQ2_ge : 2 * ((K₁.card : ℤ) - 3) + (if useExtra ∧ p.1 ∈ K₀ then extraAt U K₀ p.2 else 0) ≤
        ((∑ q ∈ Q₂, w (mkS q) : ℕ) : ℤ) := by
      have hQ2c : (Q₂.card : ℤ) = 2 * ((K₁.card : ℤ) - 3) := by
        have hs := card_sdiff_add_card_eq_card hLxSub
        rw [(triangle_face Lx).card_eq] at hs
        have hc : Q₂.card = (K₁.card - 3) * 2 := by rw [card_product, hLy_er]; omega
        have h3le : 3 ≤ K₁.card := (comp_card_ge_three hK₁m).1
        have hZ : (Q₂.card : ℤ) = ((K₁.card - 3 : ℕ) : ℤ) * 2 := by exact_mod_cast hc
        rw [Nat.cast_sub h3le] at hZ
        push_cast at hZ
        linarith
      by_cases hex : useExtra ∧ p.1 ∈ K₀
      · rw [ite_eq_left hex]
        have hKeq : K₁ = K₀ := by
          obtain ⟨v, _, hv⟩ := mem_image.mp (hK₀ hex.1)
          have h1 : p.1 ∈ comp U v := hv ▸ hex.2
          rw [← hv]; exact comp_eq_of_mem h1
        have hterm : ∀ q ∈ Q₂,
            (1 : ℤ) + (1 - edge G q.1 p.2 - edge G q.1 q.2) ≤ (w (mkS q) : ℤ) := by
          intro q hq
          by_cases h12 : ¬ G.Adj q.1 p.2 ∧ ¬ G.Adj q.1 q.2
          · have h2 := (hQ2_prop q hq).2 h12
            have he1 : edge G q.1 p.2 = 0 := by simp [edge, h12.1]
            have he2 : edge G q.1 q.2 = 0 := by simp [edge, h12.2]
            simp [w, h2, he1, he2]
          · have hge1 : 1 ≤ edge G q.1 p.2 + edge G q.1 q.2 := by
              by_cases ha1 : G.Adj q.1 p.2 <;> by_cases ha2 : G.Adj q.1 q.2 <;>
                simp [edge, ha1, ha2] at h12 ⊢
            have hw1 : (1 : ℤ) ≤ w (mkS q) := by unfold w; split <;> norm_num
            linarith
        have hsum_le := sum_le_sum hterm
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
          hQ2c] at hsum_le
        have hsum_e1 : ∑ q ∈ Q₂, edge G q.1 p.2 = 2 * (hit G K₁ p.2 - 1) := by
          rw [show ∑ q ∈ Q₂, edge G q.1 p.2 = ∑ a ∈ K₁ \ Lx.val, ∑ _b ∈ Ly.val.erase p.2, edge G a p.2 by
            exact sum_product _ _ _]
          simp_rw [sum_const, hLy_er, nsmul_eq_mul, ← mul_sum]
          have hsym : ∑ a ∈ K₁ \ Lx.val, edge G a p.2 = ∑ a ∈ K₁ \ Lx.val, edge G p.2 a :=
            sum_congr rfl fun a _ => Rigidity.symm a p.2
          rw [hsym]
          have hsplit : hit G K₁ p.2 = ∑ a ∈ K₁ \ Lx.val, edge G p.2 a + ∑ a ∈ Lx.val, edge G p.2 a := by
            unfold hit
            rw [← sum_union sdiff_disjoint, sdiff_union_of_subset hLxSub]
          have hLx_sum : ∑ a ∈ Lx.val, edge G p.2 a = 1 := by
            rw [sum_eq_single_of_mem p.1 hxLx]
            · simp [edge, hadj.symm]
            · intro a ha hne
              have hna : ¬ G.Adj p.2 a := fun e => hne (lone_contact h hp2_not_Lx ha hxLx e hadj.symm)
              simp [edge, hna]
          push_cast
          linarith
        have hsum_e2 : ∑ q ∈ Q₂, edge G q.1 q.2 ≤ ∑ b ∈ Ly.val.erase p.2, hit G K₁ b := by
          rw [show ∑ q ∈ Q₂, edge G q.1 q.2 = ∑ a ∈ K₁ \ Lx.val, ∑ b ∈ Ly.val.erase p.2, edge G a b by
            exact sum_product _ _ _]
          rw [sum_comm]
          refine sum_le_sum fun b _ => ?_
          have hsym : ∑ a ∈ K₁ \ Lx.val, edge G a b = ∑ a ∈ K₁ \ Lx.val, edge G b a :=
            sum_congr rfl fun a _ => Rigidity.symm a b
          rw [hsym]
          exact sum_le_sum_of_subset_of_nonneg sdiff_subset
            fun a _ _ => by unfold edge; split <;> norm_num
        have hNat : ((∑ q ∈ Q₂, w (mkS q) : ℕ) : ℤ) = ∑ q ∈ Q₂, (w (mkS q) : ℤ) := by
          rw [Nat.cast_sum]
        rw [hNat, ← hKeq]
        unfold extraAt
        rw [hfy]
        linarith
      · rw [ite_eq_right hex, add_zero, ← hQ2c]
        have hle : Q₂.card ≤ ∑ q ∈ Q₂, w (mkS q) := by
          calc Q₂.card = ∑ _q ∈ Q₂, 1 := by simp
            _ ≤ ∑ q ∈ Q₂, w (mkS q) := sum_le_sum fun q _ => by unfold w; split <;> omega
        exact_mod_cast hle
    let Qtot : Finset (V × V) := (Q₀ ∪ Q₁) ∪ Q₂
    have hQtot_sub : Qtot.image mkS ⊆ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S) := by
      intro S hS
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hS
      rcases mem_union.mp hq with h01 | h2
      · exact (hQ1_prop q h01).1
      · exact (hQ2_prop q h2).1
    have hQtot_inj : (Qtot : Set (V × V)).InjOn mkS :=
      hQall_inj.mono (union_subset (union_subset hQ0sub hQ1sub) hQ2sub)
    have hsum_nat : ∑ q ∈ Q₀, w (mkS q) + ∑ q ∈ Q₁, w (mkS q) + ∑ q ∈ Q₂, w (mkS q) ≤
        ∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S := by
      have hd01_2 : Disjoint (Q₀ ∪ Q₁) Q₂ := disjoint_union_left.mpr ⟨hd02, hd12⟩
      calc ∑ q ∈ Q₀, w (mkS q) + ∑ q ∈ Q₁, w (mkS q) + ∑ q ∈ Q₂, w (mkS q)
          = ∑ q ∈ Qtot, w (mkS q) := by
            rw [sum_union hd01_2, sum_union hd01]
        _ = ∑ S ∈ Qtot.image mkS, w S := (sum_image hQtot_inj).symm
        _ ≤ ∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S := sum_le_sum_of_subset hQtot_sub
    have hsum_Z : ((∑ q ∈ Q₀, w (mkS q) : ℕ) : ℤ) + ((∑ q ∈ Q₁, w (mkS q) : ℕ) : ℤ) +
        ((∑ q ∈ Q₂, w (mkS q) : ℕ) : ℤ) ≤
        ((∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S : ℕ) : ℤ) := by
      exact_mod_cast hsum_nat
    have h0Z : (6 : ℤ) ≤ ((∑ q ∈ Q₀, w (mkS q) : ℕ) : ℤ) := by exact_mod_cast hQ0_ge
    linarith
  have hdbl : ∑ p ∈ crossDir U, ∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S = 4 * B.card := by
    have h1 : ∑ p ∈ crossDir U, ∑ S ∈ B.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S), w S =
        ∑ S ∈ B, ∑ _p ∈ crossIn S, w S := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter]
    rw [h1, sum_congr rfl hB_upper, sum_const, smul_eq_mul, mul_comm]
  have hsum_p := sum_le_sum hp_lower
  rw [← Nat.cast_sum, hdbl] at hsum_p
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum_p
  have hfst : ∑ p ∈ crossDir U, (((comp U p.1).card : ℤ) - 3) =
      ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K := by
    have hfib : crossDir U = (comps U).biUnion fun K => (crossDir U).filter fun p => p.1 ∈ K := by
      ext p
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hp
        have hxU : p.1 ∈ vertexUnion U := (mem_product.mp (mem_filter.mp hp).1).1
        exact ⟨comp U p.1, mem_image_of_mem _ hxU, hp, mem_comp_self hxU⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hpw : (comps U : Set (Finset V)).PairwiseDisjoint fun K => (crossDir U).filter fun p => p.1 ∈ K := by
      intro K₁ hK₁ K₂ hK₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p h1 h2
      exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
    conv_lhs => rw [hfib]
    rw [sum_biUnion hpw]
    refine sum_congr rfl fun K hK => ?_
    have hpt : ∀ p ∈ (crossDir U).filter (fun p => p.1 ∈ K), (((comp U p.1).card : ℤ) - 3) = (K.card : ℤ) - 3 := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := mem_image.mp hK
      rw [comp_eq_of_mem (mem_filter.mp hp).2]
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm, ← crossOut_eq_filter_fst hK]
  have hsnd : ∑ p ∈ crossDir U, (((comp U p.2).card : ℤ) - 3) =
      ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K := by
    have hfib : crossDir U = (comps U).biUnion fun K => (crossDir U).filter fun p => p.2 ∈ K := by
      ext p
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hp
        have hyU : p.2 ∈ vertexUnion U := (mem_product.mp (mem_filter.mp hp).1).2
        exact ⟨comp U p.2, mem_image_of_mem _ hyU, hp, mem_comp_self hyU⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hpw : (comps U : Set (Finset V)).PairwiseDisjoint fun K => (crossDir U).filter fun p => p.2 ∈ K := by
      intro K₁ hK₁ K₂ hK₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro p h1 h2
      exact disjoint_left.mp (comps_pairwiseDisjoint U hK₁ hK₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
    conv_lhs => rw [hfib]
    rw [sum_biUnion hpw]
    refine sum_congr rfl fun K hK => ?_
    have hpt : ∀ p ∈ (crossDir U).filter (fun p => p.2 ∈ K), (((comp U p.2).card : ℤ) - 3) = (K.card : ℤ) - 3 := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := mem_image.mp hK
      rw [comp_eq_of_mem (mem_filter.mp hp).2]
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm, ← crossOut_eq_filter_snd hK]
  have hex1 : ∑ p ∈ crossDir U, (if useExtra ∧ p.1 ∈ K₀ then extraAt U K₀ p.2 else 0) =
      if useExtra then extraSum U K₀ else 0 := by
    cases useExtra with
    | false => simp
    | true =>
      simp only [true_and, ite_true]
      have hK₀m := hK₀ rfl
      have hsub : K₀ ⊆ vertexUnion U := by
        rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨K₀, hK₀m, hz⟩
      rw [← sum_filter]
      have hfeq : (crossDir U).filter (fun p => p.1 ∈ K₀) =
          (K₀ ×ˢ (vertexUnion U \ K₀)).filter fun p => G.Adj p.1 p.2 := by
        ext ⟨x, y⟩
        simp only [crossDir, mem_filter, mem_product, mem_sdiff]
        constructor
        · rintro ⟨⟨⟨_, hyU⟩, hadj, hcomp⟩, hxK⟩
          refine ⟨⟨hxK, hyU, fun hyK => hcomp ?_⟩, hadj⟩
          obtain ⟨v, _, rfl⟩ := mem_image.mp hK₀m
          exact (comp_eq_of_mem hxK).trans (comp_eq_of_mem hyK).symm
        · rintro ⟨⟨hxK, hyU, hynotK⟩, hadj⟩
          refine ⟨⟨⟨hsub hxK, hyU⟩, hadj, fun hcomp => hynotK ?_⟩, hxK⟩
          obtain ⟨v, _, rfl⟩ := mem_image.mp hK₀m
          have hxcomp : comp U x = comp U v := comp_eq_of_mem hxK
          rw [← hxcomp, hcomp]
          exact mem_comp_self hyU
      rw [hfeq, sum_filter, sum_product, sum_comm]
      unfold extraSum
      refine sum_congr rfl fun y _ => ?_
      have hpt : ∀ x ∈ K₀, (if G.Adj x y then extraAt U K₀ y else 0) =
          edge G y x * extraAt U K₀ y := fun x _ => by
        unfold edge
        by_cases ha : G.Adj x y
        · simp [ha, ha.symm]
        · have ha' : ¬ G.Adj y x := fun e => ha e.symm
          simp [ha, ha']
      rw [sum_congr rfl hpt, ← sum_mul]
      rfl
  have hex2 : ∑ p ∈ crossDir U, (if useExtra ∧ p.2 ∈ K₀ then extraAt U K₀ p.1 else 0) =
      if useExtra then extraSum U K₀ else 0 := by
    rw [← hex1]
    refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpm, hadj, hc⟩ := mem_filter.mp hp
      obtain ⟨h1U, h2U⟩ := mem_product.mp hpm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2U, h1U⟩, hadj.symm, hc.symm⟩
    · intro p₁ _ p₂ _ e
      exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · intro p hp
      obtain ⟨hpm, hadj, hc⟩ := mem_filter.mp hp
      obtain ⟨h1U, h2U⟩ := mem_product.mp hpm
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨h2U, h1U⟩, hadj.symm, hc.symm⟩, rfl⟩
    · intro _ _; rfl
  rw [hfst, hsnd, hex1, hex2] at hsum_p
  have hBle : (B.card : ℤ) ≤ ((quadsInj U ∩ quadsSplit U).card : ℤ) := by
    exact_mod_cast card_le_card (filter_subset _ _)
  split_ifs at hsum_p ⊢ <;> push_cast at hsum_p <;> linarith

def deltaOut (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : ℤ :=
  ∑ y ∈ Kᶜ, (hit G K y * hit G K y - hit G K y)

lemma deltaOut_nonneg (K : Finset V) : 0 ≤ deltaOut G K := by
  refine sum_nonneg fun y _ => ?_
  have hnn := hit_nonneg (G := G) K y
  rcases eq_or_lt_of_le hnn with h0 | hp
  · rw [← h0]; norm_num
  · nlinarith

lemma deltaOut_upper (h : G.IsSRGWith 99 14 1 2) (K : Finset V) :
    (K.card : ℤ) * deltaOut G K ≤
      (K.card : ℤ) * (2 * (K.card : ℤ) ^ 2 - 2 * (K.card : ℤ)) - mass G K K ^ 2 := by
  have htot := total h K
  have hmom := moment h K K
  rw [inter_self] at hmom
  have hsplit : ∑ v : V, (hit G K v * hit G K v - hit G K v) =
      (∑ x ∈ K, hit G K x ^ 2 - mass G K K) + deltaOut G K := by
    rw [← sum_add_sum_compl K (fun v => hit G K v * hit G K v - hit G K v)]
    congr 1
    rw [sum_sub_distrib]
    simp_rw [sq]
    rfl
  have hall : ∑ v : V, (hit G K v * hit G K v - hit G K v) =
      2 * (K.card : ℤ) ^ 2 - 2 * (K.card : ℤ) - mass G K K := by
    rw [sum_sub_distrib, hmom, htot]
    ring
  have hdeq : deltaOut G K = 2 * (K.card : ℤ) ^ 2 - 2 * (K.card : ℤ) - ∑ x ∈ K, hit G K x ^ 2 := by
    linarith
  have hcs : mass G K K ^ 2 ≤ (K.card : ℤ) * ∑ x ∈ K, hit G K x ^ 2 := by
    have hnn : 0 ≤ ∑ x ∈ K, ∑ y ∈ K, (hit G K x - hit G K y) ^ 2 :=
      sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
    have hexp : ∑ x ∈ K, ∑ y ∈ K, (hit G K x - hit G K y) ^ 2 =
        2 * (K.card : ℤ) * (∑ x ∈ K, hit G K x ^ 2) - 2 * mass G K K ^ 2 := by
      have hpt : ∀ x y : V, (hit G K x - hit G K y) ^ 2 =
          hit G K x ^ 2 + hit G K y ^ 2 - 2 * (hit G K x * hit G K y) := fun _ _ => by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul]
      rw [← mul_sum]
      unfold mass
      ring
    linarith
  rw [hdeq, mul_sub]
  linarith

lemma mass_outside_upper_k (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) (k : ℤ) :
    2 * k * mass G K (vertexUnion U)ᶜ ≤
      k * (k + 1) * ((99 : ℤ) - (vertexUnion U).card) + deltaOut G K := by
  have hsub : K ⊆ vertexUnion U := by
    rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨K, hK, hz⟩
  have hcompl_sub : (vertexUnion U)ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hsub
  have hpt : ∀ y ∈ (vertexUnion U)ᶜ,
      2 * k * hit G K y ≤ k * (k + 1) + (hit G K y * hit G K y - hit G K y) := by
    intro y _
    rcases le_or_gt (hit G K y) k with h1 | h2 <;> nlinarith
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_compl, h.card,
    Nat.cast_sub (h.card ▸ card_le_univ (vertexUnion U))] at hsum
  have hsym : ∑ y ∈ (vertexUnion U)ᶜ, hit G K y = mass G K (vertexUnion U)ᶜ := mass_symm _ _
  have hdle : ∑ y ∈ (vertexUnion U)ᶜ, (hit G K y * hit G K y - hit G K y) ≤ deltaOut G K := by
    refine sum_le_sum_of_subset_of_nonneg hcompl_sub fun y _ _ => ?_
    have hnn := hit_nonneg (G := G) K y
    rcases eq_or_lt_of_le hnn with h0 | hp
    · rw [← h0]; norm_num
    · nlinarith
  rw [hsym] at hsum
  push_cast at hsum
  linarith

lemma crossOut_eq (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) :
    crossOut U K = 14 * (K.card : ℤ) - mass G K K - mass G K (vertexUnion U)ᶜ := by
  have hsub : K ⊆ vertexUnion U := by
    rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨K, hK, hz⟩
  have h1 : mass G K K + crossOut U K = mass G K (vertexUnion U) := by
    unfold crossOut mass hit
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub]
  have h2 : mass G K (vertexUnion U) + mass G K (vertexUnion U)ᶜ = 14 * (K.card : ℤ) := by
    rw [mass_symm K (vertexUnion U), mass_symm K (vertexUnion U)ᶜ]
    unfold mass
    rw [sum_add_sum_compl (vertexUnion U) (hit G K), total h K]
  linarith

lemma crossOut_lower_k (h : G.IsSRGWith 99 14 1 2) {U : Finset (Face G)} {K : Finset V}
    (hK : K ∈ comps U) (k : ℤ) :
    2 * k * (K.card : ℤ) * (14 * (K.card : ℤ) - mass G K K) -
      k * (k + 1) * (K.card : ℤ) * ((99 : ℤ) - (vertexUnion U).card) -
      ((K.card : ℤ) * (2 * (K.card : ℤ) ^ 2 - 2 * (K.card : ℤ)) - mass G K K ^ 2) ≤
      2 * k * (K.card : ℤ) * crossOut U K := by
  have heq := crossOut_eq h hK
  have hout := mass_outside_upper_k h hK k
  have hd := deltaOut_upper h K
  have hKpos : (0 : ℤ) ≤ K.card := by positivity
  have hmul : (K.card : ℤ) * (2 * k * mass G K (vertexUnion U)ᶜ) ≤
      (K.card : ℤ) * (k * (k + 1) * ((99 : ℤ) - (vertexUnion U).card) + deltaOut G K) :=
    mul_le_mul_of_nonneg_left hout hKpos
  have heqm : 2 * k * (K.card : ℤ) * crossOut U K =
      2 * k * (K.card : ℤ) * (14 * (K.card : ℤ) - mass G K K) -
      (K.card : ℤ) * (2 * k * mass G K (vertexUnion U)ᶜ) := by
    rw [heq]; ring
  have hmul_rhs : (K.card : ℤ) * (k * (k + 1) * ((99 : ℤ) - (vertexUnion U).card) + deltaOut G K) =
      k * (k + 1) * (K.card : ℤ) * ((99 : ℤ) - (vertexUnion U).card) + (K.card : ℤ) * deltaOut G K := by
    ring
  linarith

lemma choose_two_sub_two_int (s : ℕ) (hs : 3 ≤ s) :
    2 * (((s - 2).choose 2 : ℕ) : ℤ) = ((s : ℤ) - 2) * ((s : ℤ) - 3) := by
  have hk : (s - 2).choose 2 * 2 = (s - 2) * (s - 3) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (s - 2)).two_dvd, Nat.sub_sub]
  have hk' : ((s - 2).choose 2 : ℤ) * 2 = ((s - 2 : ℕ) : ℤ) * ((s - 3 : ℕ) : ℤ) := by
    exact_mod_cast hk
  rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_sub (by omega : 3 ≤ s)] at hk'
  push_cast at hk'
  linarith

lemma intInj2_bounds (s t : ℕ) :
    0 ≤ intInj2 s t ∧
    ((s - 2).choose 2 : ℤ) * (3 * (t : ℤ)) - 2 * (s.choose 4 : ℤ) ≤ intInj2 s t :=
  ⟨le_max_left _ _, le_max_right _ _⟩

def compScore (N₀ c_n : ℤ) (s t : ℕ) : ℤ :=
  (2 * N₀ + 8) * (s.choose 2 : ℤ) - ((s.choose 2 : ℤ) ^ 2 - 2 * (s.choose 4 : ℤ)) +
  3 * intInj2 s t + c_n * (s : ℤ) - (27 * (s : ℤ) + (s : ℤ) ^ 2)

lemma compScore_three_one (N₀ c_n : ℤ) :
    compScore N₀ c_n 3 1 = 6 * N₀ + 3 * c_n - 75 := by
  have hc2 : (3 : ℕ).choose 2 = 3 := by decide
  have hc4 : (3 : ℕ).choose 4 = 0 := by decide
  have hi : intInj2 3 1 = 0 := by decide
  unfold compScore
  rw [hc2, hc4, hi]
  push_cast
  ring

lemma compScore_ge_base {N₀ c_n : ℤ} {s t : ℕ} (hv : ValidComp s t)
    (h16 : s ≤ 16) (hN₀ : 99 ≤ N₀) (hcn : c_n ≤ 369) (hcomb : 2 * N₀ + 8 ≤ 6 * c_n)
    (hspec : 115 ≤ N₀ ∨ s ≤ 7) :
    (t : ℤ) * (6 * N₀ + 3 * c_n - 75) ≤ compScore N₀ c_n s t := by
  obtain ⟨hs3, ht1, hle, hne4, hne6, hq, hdeg⟩ := hv
  have hc2 := choose_two_int s hs3
  have hc4 := choose_four_int s hs3
  have hcs2 := choose_two_sub_two_int s hs3
  obtain ⟨hmi0, hmi1⟩ := intInj2_bounds s t
  have hs : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨
      s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t = 1 := by omega
    subst ht; unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; linarith
  · have ht : t = 2 := by omega
    subst ht; unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith
  · have ht : t = 3 := by omega
    subst ht; unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 4 := by omega
    subst ht; unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases ht with rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 5 ∨ t = 6 := by omega
    rcases ht with rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases ht with rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases ht with rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)
  · have hN : 115 ≤ N₀ := hspec.resolve_right (by omega)
    have ht : t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> (unfold compScore; norm_num at hc2 hc4 hcs2 hmi1 ⊢; nlinarith)

lemma branch1_poly (s t : ℕ) (hs17 : 17 ≤ s) (ht27 : t ≤ 27)
    (ht : 54 * (t : ℤ) ≤ 27 * (s : ℤ) + (s : ℤ) ^ 2) :
    8192 < 4 + 4 * ((s.choose 2 : ℤ) + 3 * (27 - (t : ℤ))) +
      ((s.choose 4 : ℤ) + (s.choose 2 : ℤ) * (3 * (27 - (t : ℤ)))) := by
  by_cases hs22 : 22 ≤ s
  · have h2 : (22 : ℕ).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 hs22
    have h4 : (22 : ℕ).choose 4 ≤ s.choose 4 := Nat.choose_le_choose 4 hs22
    have h2' : (231 : ℤ) ≤ s.choose 2 := by exact_mod_cast h2
    have h4' : (7315 : ℤ) ≤ s.choose 4 := by exact_mod_cast h4
    have hrem : (0 : ℤ) ≤ 27 - (t : ℤ) := by omega
    have hprod : (0 : ℤ) ≤ (s.choose 2 : ℤ) * (3 * (27 - (t : ℤ))) := by positivity
    linarith
  · have hc2 := choose_two_int s (by omega)
    have hc4 := choose_four_int s (by omega)
    have hcases : s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      (norm_num at ht hc2 hc4 ⊢; nlinarith)

lemma branch2_poly (s₁ t₁ : ℕ) (m₁ : ℤ) (hv : ValidComp s₁ t₁)
    (h10 : 10 ≤ s₁) (h16 : s₁ ≤ 16) (hm : 6 * (t₁ : ℤ) ≤ m₁) :
    let N₀ : ℤ := if s₁ ≤ 12 then 115 else 135
    let c_n : ℤ := 252 + 9 * ((s₁ : ℤ) - 3)
    2 * (s₁ : ℤ) * 16384 <
      2 * (s₁ : ℤ) * (8 - N₀ ^ 2 - 9 * 1386 + (27 - (t₁ : ℤ)) * (6 * N₀ + 3 * c_n - 75) +
        (2 * N₀ + 8) * (s₁.choose 2 : ℤ) - ((s₁.choose 2 : ℤ) ^ 2 - 2 * (s₁.choose 4 : ℤ)) +
        3 * intInj2 s₁ t₁ + c_n * (s₁ : ℤ) - 9 * m₁) +
      3 * ((s₁ : ℤ) - 3) * (4 * (s₁ : ℤ) * (14 * (s₁ : ℤ) - m₁) - 6 * (s₁ : ℤ) * 99 -
        ((s₁ : ℤ) * (2 * (s₁ : ℤ) ^ 2 - 2 * (s₁ : ℤ)) - m₁ ^ 2)) := by
  dsimp only
  obtain ⟨hs3, _, hle, _, _, hq, hdeg⟩ := hv
  have hc2 := choose_two_int s₁ hs3
  have hc4 := choose_four_int s₁ hs3
  have hcs2 := choose_two_sub_two_int s₁ hs3
  obtain ⟨hmi0, hmi1⟩ := intInj2_bounds s₁ t₁
  have hsq : 0 ≤ (m₁ - 6 * (t₁ : ℤ)) ^ 2 := sq_nonneg _
  have hs : s₁ = 10 ∨ s₁ = 11 ∨ s₁ = 12 ∨ s₁ = 13 ∨ s₁ = 14 ∨ s₁ = 15 ∨ s₁ = 16 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have ht : t₁ = 5 ∨ t₁ = 6 := by omega
    rcases ht with rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 5 ∨ t₁ = 6 ∨ t₁ = 7 := by omega
    rcases ht with rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 6 ∨ t₁ = 7 ∨ t₁ = 8 := by omega
    rcases ht with rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 6 ∨ t₁ = 7 ∨ t₁ = 8 ∨ t₁ = 9 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 7 ∨ t₁ = 8 ∨ t₁ = 9 ∨ t₁ = 10 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 7 ∨ t₁ = 8 ∨ t₁ = 9 ∨ t₁ = 10 ∨ t₁ = 11 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)
  · have ht : t₁ = 8 ∨ t₁ = 9 ∨ t₁ = 10 ∨ t₁ = 11 ∨ t₁ = 12 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> (norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith)

lemma branch3_single_bound (s t : ℕ) (m : ℤ) (hv : ValidComp s t)
    (h8 : 8 ≤ s) (h9 : s ≤ 9) (hm : 6 * (t : ℤ) ≤ m) :
    let val := (s : ℤ) * ((2 * 115 + 8) * (s.choose 2 : ℤ) -
        ((s.choose 2 : ℤ) ^ 2 - 2 * (s.choose 4 : ℤ)) + 3 * intInj2 s t - 9 * m) +
      3 * ((s : ℤ) - 3) * (2 * (s : ℤ) * (14 * (s : ℤ) - m) - 2 * (s : ℤ) * 99 -
        ((s : ℤ) * (2 * (s : ℤ) ^ 2 - 2 * (s : ℤ)) - m ^ 2))
    (s = 8 ∧ t = 4 ∧ 39952 ≤ val) ∨
    (s = 9 ∧ t = 4 ∧ 53784 ≤ val) ∨
    (s = 9 ∧ t = 5 ∧ 58887 ≤ val) ∨
    (s = 9 ∧ t = 6 ∧ 65286 ≤ val) := by
  dsimp only
  have hc2 := choose_two_int s hv.1
  have hc4 := choose_four_int s hv.1
  have hcs2 := choose_two_sub_two_int s hv.1
  obtain ⟨hmi0, hmi1⟩ := intInj2_bounds s t
  have hsq : 0 ≤ (m - 6 * (t : ℤ)) ^ 2 := sq_nonneg _
  rcases validComp_eight_nine hv h8 h9 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; refine ⟨rfl, rfl, ?_⟩
    norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith
  · right; left; refine ⟨rfl, rfl, ?_⟩
    norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith
  · right; right; left; refine ⟨rfl, rfl, ?_⟩
    norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith
  · right; right; right; refine ⟨rfl, rfl, ?_⟩
    norm_num at hm hc2 hc4 hcs2 hmi1 hsq ⊢; nlinarith

lemma branch3_combine (s₁ t₁ s₂ t₂ : ℕ) (v₁ v₂ R : ℤ)
    (h1 : (s₁ = 8 ∧ t₁ = 4 ∧ 39952 ≤ v₁) ∨ (s₁ = 9 ∧ t₁ = 4 ∧ 53784 ≤ v₁) ∨
          (s₁ = 9 ∧ t₁ = 5 ∧ 58887 ≤ v₁) ∨ (s₁ = 9 ∧ t₁ = 6 ∧ 65286 ≤ v₁))
    (h2 : (s₂ = 8 ∧ t₂ = 4 ∧ 39952 ≤ v₂) ∨ (s₂ = 9 ∧ t₂ = 4 ∧ 53784 ≤ v₂) ∨
          (s₂ = 9 ∧ t₂ = 5 ∧ 58887 ≤ v₂) ∨ (s₂ = 9 ∧ t₂ = 6 ∧ 65286 ≤ v₂))
    (hmain : let c_n : ℤ := 252 + 6 * ((s₁ : ℤ) - 3) + 6 * ((s₂ : ℤ) - 3)
      (s₁ : ℤ) * (s₂ : ℤ) *
        (8 - 115 ^ 2 - 9 * 1386 + (27 - (t₁ : ℤ) - (t₂ : ℤ)) * (6 * 115 + 3 * c_n - 75) +
          c_n * ((s₁ : ℤ) + (s₂ : ℤ))) +
      (s₂ : ℤ) * v₁ + (s₁ : ℤ) * v₂ ≤ (s₁ : ℤ) * (s₂ : ℤ) * R) :
    16384 < R := by
  dsimp only at hmain
  rcases h1 with ⟨rfl, rfl, hv1⟩ | ⟨rfl, rfl, hv1⟩ | ⟨rfl, rfl, hv1⟩ | ⟨rfl, rfl, hv1⟩ <;>
  rcases h2 with ⟨rfl, rfl, hv2⟩ | ⟨rfl, rfl, hv2⟩ | ⟨rfl, rfl, hv2⟩ | ⟨rfl, rfl, hv2⟩ <;>
    (norm_num at hmain ⊢; linarith)

lemma quadsInj_split_sum (U : Finset (Face G)) :
    (quadsInj U).card = (quadsInj U ∩ quadsSame U).card + (quadsInj U ∩ quadsSplit U).card := by
  have hu : quadsInj U = (quadsInj U ∩ quadsSame U) ∪ (quadsInj U ∩ quadsSplit U) := by
    ext S
    simp only [mem_union, mem_inter]
    constructor
    · intro hS
      rcases mem_union.mp (mem_filter.mp hS).1 with h1 | h2
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, h2⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hd : Disjoint (quadsInj U ∩ quadsSame U) (quadsInj U ∩ quadsSplit U) :=
    (quads_disjoint U).mono inter_subset_right inter_subset_right
  conv_lhs => rw [hu]
  exact card_union_of_disjoint hd

lemma master_lower_bound (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G)) (N₀ : ℤ)
    (useExtra : Bool) (K₀ : Finset V) (hK₀ : useExtra = true → K₀ ∈ comps U) :
    8 - N₀ ^ 2 - 9 * 1386 +
      (2 * N₀ + 8) * ((pairsIn U).card : ℤ) -
      ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) +
      3 * ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card +
      252 * ((vertexUnion U).card : ℤ) - 9 * ∑ K ∈ comps U, mass G K K +
      6 * ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K +
      (if useExtra then 3 * extraSum U K₀ else 0) ≤
    8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) + 6 * ((quadsInj U).card : ℤ) := by
  have hqid := quads_card_identity U
  have hsq : (2 * N₀ + 8) * ((pairsIn U).card : ℤ) - N₀ ^ 2 ≤
      8 * ((pairsIn U).card : ℤ) + ((pairsIn U).card : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (((pairsIn U).card : ℤ) - N₀)]
  have hint := internal_inj_lower h U
  have hcr_inj := weighted_cross_inj_core h U useExtra K₀ hK₀
  have hcr_card := crossDir_card U
  have hml := mass_lower_compl h (vertexUnion U)
  have hqsp : ((quadsInj U).card : ℤ) =
      ((quadsInj U ∩ quadsSame U).card : ℤ) + ((quadsInj U ∩ quadsSplit U).card : ℤ) := by
    exact_mod_cast quadsInj_split_sum U
  linarith

theorem primal_count_bound_twelve (h : G.IsSRGWith 99 14 1 2) (U : Finset (Face G))
    (hU : U.card = 27) (hnk : (vertexUnion U).card - (comps U).card ≤ 52) :
    8192 < 4 + 4 * (pairsIn U).card + (quads U).card + 3 * (quadsInj U).card := by
  have hcomp_t : ∀ K ∈ comps U,
      54 * ((facesIn U K).card : ℤ) ≤ 27 * (K.card : ℤ) + (K.card : ℤ) ^ 2 := fun K hK =>
    (validComp_of_mem h hK).2.2.2.2.2.1
  by_cases h17 : ∃ K ∈ comps U, 17 ≤ K.card
  · obtain ⟨K₁, hK₁, hs17⟩ := h17
    have hrem_faces : ∑ K ∈ (comps U).erase K₁, (facesIn U K).card = 27 - (facesIn U K₁).card := by
      have hsum := sum_facesIn_card U
      rw [← add_sum_erase _ _ hK₁, hU] at hsum
      omega
    have ht27 : (facesIn U K₁).card ≤ 27 := by
      have hsum := sum_facesIn_card U
      rw [← add_sum_erase _ _ hK₁, hU] at hsum
      omega
    have hrem_pairs : 3 * (27 - (facesIn U K₁).card) ≤
        ∑ K ∈ (comps U).erase K₁, K.card.choose 2 := by
      rw [← hrem_faces, mul_sum]
      exact sum_le_sum fun K _ => facesIn_le_choose_two h
    have hN2 : K₁.card.choose 2 + 3 * (27 - (facesIn U K₁).card) ≤ (pairsIn U).card := by
      rw [pairsIn_card, ← add_sum_erase _ _ hK₁]
      omega
    have hsplit_ge : K₁.card.choose 2 * (3 * (27 - (facesIn U K₁).card)) ≤ (quadsSplit U).card := by
      have h2 := quadsSplit_card U
      have hsub1 : ((comps U).erase K₁).image (fun K => (K₁, K)) ⊆ (comps U).offDiag := by
        intro p hp
        obtain ⟨K, hKe, rfl⟩ := mem_image.mp hp
        exact mem_offDiag.mpr ⟨hK₁, mem_of_mem_erase hKe, (ne_of_mem_erase hKe).symm⟩
      have hsub2 : ((comps U).erase K₁).image (fun K => (K, K₁)) ⊆ (comps U).offDiag := by
        intro p hp
        obtain ⟨K, hKe, rfl⟩ := mem_image.mp hp
        exact mem_offDiag.mpr ⟨mem_of_mem_erase hKe, hK₁, ne_of_mem_erase hKe⟩
      have hdisj12 : Disjoint (((comps U).erase K₁).image (fun K => (K₁, K)))
          (((comps U).erase K₁).image (fun K => (K, K₁))) := by
        rw [disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨K, hKe, rfl⟩ := mem_image.mp hp₁
        obtain ⟨K', _, heq⟩ := mem_image.mp hp₂
        have : K₁ = K := congrArg Prod.snd heq
        exact (ne_of_mem_erase hKe) this.symm
      have hsum_le := sum_le_sum_of_subset (union_subset hsub1 hsub2)
        (f := fun p : Finset V × Finset V => p.1.card.choose 2 * p.2.card.choose 2)
      rw [sum_union hdisj12, sum_image (fun _ _ _ _ e => congrArg Prod.snd e),
        sum_image (fun _ _ _ _ e => congrArg Prod.fst e)] at hsum_le
      have heq_sum : (∑ x ∈ (comps U).erase K₁, K₁.card.choose 2 * x.card.choose 2) +
          (∑ x ∈ (comps U).erase K₁, x.card.choose 2 * K₁.card.choose 2) =
          2 * (K₁.card.choose 2 * ∑ x ∈ (comps U).erase K₁, x.card.choose 2) := by
        simp_rw [mul_comm _ (K₁.card.choose 2), ← mul_sum]
        ring
      rw [heq_sum] at hsum_le
      have hmul := Nat.mul_le_mul_left (K₁.card.choose 2) hrem_pairs
      omega
    have hsame_ge : K₁.card.choose 4 ≤ (quadsSame U).card := by
      rw [quadsSame_card]
      exact single_le_sum (f := fun K : Finset V => K.card.choose 4) (fun _ _ => Nat.zero_le _) hK₁
    have hN4 : K₁.card.choose 4 + K₁.card.choose 2 * (3 * (27 - (facesIn U K₁).card)) ≤
        (quads U).card := by
      rw [quads, card_union_of_disjoint (quads_disjoint U)]
      omega
    have hpoly := branch1_poly K₁.card (facesIn U K₁).card hs17 ht27 (hcomp_t K₁ hK₁)
    have hN2Z : (K₁.card.choose 2 : ℤ) + 3 * (27 - ((facesIn U K₁).card : ℤ)) ≤ (pairsIn U).card := by
      have : (27 - (facesIn U K₁).card : ℕ) = (27 : ℤ) - (facesIn U K₁).card := by omega
      have h' : ((K₁.card.choose 2 + 3 * (27 - (facesIn U K₁).card) : ℕ) : ℤ) ≤ (pairsIn U).card := by
        exact_mod_cast hN2
      push_cast [this] at h'
      exact h'
    have hN4Z : (K₁.card.choose 4 : ℤ) +
        (K₁.card.choose 2 : ℤ) * (3 * (27 - ((facesIn U K₁).card : ℤ))) ≤ (quads U).card := by
      have : (27 - (facesIn U K₁).card : ℕ) = (27 : ℤ) - (facesIn U K₁).card := by omega
      have h' : ((K₁.card.choose 4 + K₁.card.choose 2 * (3 * (27 - (facesIn U K₁).card)) : ℕ) : ℤ) ≤
          (quads U).card := by
        exact_mod_cast hN4
      push_cast [this] at h'
      exact h'
    have hfinal : (8192 : ℤ) < 4 + 4 * ((pairsIn U).card : ℤ) + ((quads U).card : ℤ) +
        3 * ((quadsInj U).card : ℤ) := by
      linarith
    exact_mod_cast hfinal
  · push Not at h17
    have hgoal_iff : (16384 : ℤ) < 8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) +
        6 * ((quadsInj U).card : ℤ) →
        8192 < 4 + 4 * (pairsIn U).card + (quads U).card + 3 * (quadsInj U).card := fun hgt => by
      omega
    apply hgoal_iff
    have hcross_nn : ∀ K ∈ comps U, 0 ≤ ((K.card : ℤ) - 3) * crossOut U K := fun K hK => by
      have h3 : (3 : ℤ) ≤ K.card := by exact_mod_cast (comp_card_ge_three hK).1
      have hnn : 0 ≤ crossOut U K := mass_nonneg _ _
      nlinarith
    by_cases h10 : ∃ K ∈ comps U, 10 ≤ K.card
    · obtain ⟨K₁, hK₁, hK₁10⟩ := h10
      have hK₁16 : K₁.card ≤ 16 := by have := h17 K₁ hK₁; omega
      let N₀ : ℤ := if K₁.card ≤ 12 then 115 else 135
      let c_n : ℤ := 252 + 9 * ((K₁.card : ℤ) - 3)
      have hmaster := master_lower_bound h U N₀ false ∅ (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hmaster
      have hcross_single : ((K₁.card : ℤ) - 3) * crossOut U K₁ ≤
          ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K :=
        single_le_sum hcross_nn hK₁
      have hcr_k2 := crossOut_lower_k h hK₁ 2
      have hmass_rest : 9 * ∑ K ∈ (comps U).erase K₁, mass G K K ≤
          ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
        rw [mul_sum]
        exact sum_le_sum fun K _ => mass_upper h K
      have hrest_faces : ∑ K ∈ (comps U).erase K₁, ((facesIn U K).card : ℤ) =
          27 - ((facesIn U K₁).card : ℤ) := by
        have hsum : ∑ K ∈ comps U, ((facesIn U K).card : ℤ) = 27 := by
          rw [← Nat.cast_sum, sum_facesIn_card, hU]; norm_num
        rw [← add_sum_erase _ _ hK₁] at hsum
        linarith
      have hrest_score : (27 - ((facesIn U K₁).card : ℤ)) * (6 * N₀ + 3 * c_n - 75) ≤
          ∑ K ∈ (comps U).erase K₁, compScore N₀ c_n K.card (facesIn U K).card := by
        rw [← hrest_faces, sum_mul]
        refine sum_le_sum fun K hKe => ?_
        have hKm := mem_of_mem_erase hKe
        refine compScore_ge_base (validComp_of_mem h hKm) (by have := h17 K hKm; omega) ?_ ?_ ?_ ?_
        · dsimp only [N₀]; split_ifs <;> norm_num
        · dsimp only [c_n]; omega
        · dsimp only [N₀, c_n]; split_ifs <;> omega
        · left; dsimp only [N₀]; split_ifs <;> norm_num
      have hexpand : ∑ K ∈ (comps U).erase K₁, compScore N₀ c_n K.card (facesIn U K).card =
          (2 * N₀ + 8) * (((pairsIn U).card : ℤ) - (K₁.card.choose 2 : ℤ)) -
          ((∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ))) -
            ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ))) +
          3 * ((∑ K ∈ comps U, intInj2 K.card (facesIn U K).card) -
            intInj2 K₁.card (facesIn U K₁).card) +
          c_n * (((vertexUnion U).card : ℤ) - (K₁.card : ℤ)) -
          ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
        have hp1 : ((pairsIn U).card : ℤ) =
            (K₁.card.choose 2 : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card.choose 2 : ℤ) := by
          rw [pairsIn_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
        have hv1 : ((vertexUnion U).card : ℤ) =
            (K₁.card : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card : ℤ) := by
          rw [← sum_comps_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
        have hq1 : ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) =
            ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
            ∑ K ∈ (comps U).erase K₁, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) :=
          (add_sum_erase _ _ hK₁).symm
        have hi1 : ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card =
            intInj2 K₁.card (facesIn U K₁).card +
            ∑ K ∈ (comps U).erase K₁, intInj2 K.card (facesIn U K).card :=
          (add_sum_erase _ _ hK₁).symm
        unfold compScore
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hq1 ⊢
        rw [hp1, hv1, hq1, hi1]; ring
      have hmass_split : ∑ K ∈ comps U, mass G K K =
          mass G K₁ K₁ + ∑ K ∈ (comps U).erase K₁, mass G K K := (add_sum_erase _ _ hK₁).symm
      have hpre : 8 - N₀ ^ 2 - 9 * 1386 +
          (27 - ((facesIn U K₁).card : ℤ)) * (6 * N₀ + 3 * c_n - 75) +
          (2 * N₀ + 8) * (K₁.card.choose 2 : ℤ) -
          ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
          3 * intInj2 K₁.card (facesIn U K₁).card +
          c_n * (K₁.card : ℤ) - 9 * mass G K₁ K₁ +
          (252 - c_n) * ((vertexUnion U).card : ℤ) +
          6 * ((K₁.card : ℤ) - 3) * crossOut U K₁ ≤
          8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) + 6 * ((quadsInj U).card : ℤ) := by
        linarith
      have hpoly := branch2_poly K₁.card (facesIn U K₁).card (mass G K₁ K₁)
        (validComp_of_mem h hK₁) hK₁10 hK₁16 (facesIn_mass_lower h)
      change 2 * (K₁.card : ℤ) * 16384 <
        2 * (K₁.card : ℤ) * (8 - N₀ ^ 2 - 9 * 1386 +
          (27 - ((facesIn U K₁).card : ℤ)) * (6 * N₀ + 3 * c_n - 75) +
          (2 * N₀ + 8) * (K₁.card.choose 2 : ℤ) -
          ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
          3 * intInj2 K₁.card (facesIn U K₁).card + c_n * (K₁.card : ℤ) - 9 * mass G K₁ K₁) +
        3 * ((K₁.card : ℤ) - 3) * (4 * (K₁.card : ℤ) * (14 * (K₁.card : ℤ) - mass G K₁ K₁) -
          6 * (K₁.card : ℤ) * 99 -
          ((K₁.card : ℤ) * (2 * (K₁.card : ℤ) ^ 2 - 2 * (K₁.card : ℤ)) - mass G K₁ K₁ ^ 2)) at hpoly
      have hK1pos : (0 : ℤ) < 2 * (K₁.card : ℤ) := by omega
      have hcomb : 2 * (K₁.card : ℤ) * 16384 <
          2 * (K₁.card : ℤ) * (8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) +
            6 * ((quadsInj U).card : ℤ)) := by
        have hmul1 := mul_le_mul_of_nonneg_left hpre hK1pos.le
        have hmul2 := mul_le_mul_of_nonneg_left hcr_k2 (show (0 : ℤ) ≤ 3 * ((K₁.card : ℤ) - 3) by omega)
        have hident : 2 * (K₁.card : ℤ) * ((252 - c_n) * ((vertexUnion U).card : ℤ) +
            6 * ((K₁.card : ℤ) - 3) * crossOut U K₁) =
            3 * ((K₁.card : ℤ) - 3) * (2 * 2 * (K₁.card : ℤ) * crossOut U K₁ -
              6 * (K₁.card : ℤ) * ((vertexUnion U).card : ℤ)) := by
          dsimp only [c_n]; ring
        have hcr_rw : 3 * ((K₁.card : ℤ) - 3) *
            (2 * 2 * (K₁.card : ℤ) * (14 * (K₁.card : ℤ) - mass G K₁ K₁) -
              2 * (2 + 1) * (K₁.card : ℤ) * ((99 : ℤ) - (vertexUnion U).card) -
              ((K₁.card : ℤ) * (2 * (K₁.card : ℤ) ^ 2 - 2 * (K₁.card : ℤ)) - mass G K₁ K₁ ^ 2)) =
            3 * ((K₁.card : ℤ) - 3) * (4 * (K₁.card : ℤ) * (14 * (K₁.card : ℤ) - mass G K₁ K₁) -
              6 * (K₁.card : ℤ) * 99 -
              ((K₁.card : ℤ) * (2 * (K₁.card : ℤ) ^ 2 - 2 * (K₁.card : ℤ)) - mass G K₁ K₁ ^ 2)) +
            3 * ((K₁.card : ℤ) - 3) * (6 * (K₁.card : ℤ) * ((vertexUnion U).card : ℤ)) := by ring
        rw [mul_add, mul_add] at hmul1
        linarith
      exact lt_of_mul_lt_mul_left hcomb hK1pos.le
    · push Not at h10
      have hexcess_sum : 2 ≤ ∑ K ∈ comps U, (2 * (facesIn U K).card + 1 - K.card) := by
        have h1 : ∑ K ∈ comps U, (2 * (facesIn U K).card + 1 - K.card) + (vertexUnion U).card =
            2 * U.card + (comps U).card := by
          have hadd : ∑ K ∈ comps U, ((2 * (facesIn U K).card + 1 - K.card) + K.card) =
              ∑ K ∈ comps U, (2 * (facesIn U K).card + 1) :=
            sum_congr rfl fun K hK => Nat.sub_add_cancel (comp_card_le_two_mul_faces_add_one hK)
          rw [sum_add_distrib, sum_comps_card, sum_add_distrib, ← mul_sum, sum_facesIn_card,
            sum_const, smul_eq_mul, mul_one] at hadd
          exact hadd
        omega
      have hex8 : ∃ K₁ ∈ comps U, 8 ≤ K₁.card := by
        by_contra hnone
        push Not at hnone
        have h0 : ∀ K ∈ comps U, 2 * (facesIn U K).card + 1 - K.card = 0 := by
          intro K hK
          rcases validComp_le_seven (validComp_of_mem h hK) (by have := hnone K hK; omega) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rw [sum_eq_zero h0] at hexcess_sum
        omega
      obtain ⟨K₁, hK₁, hK₁8⟩ := hex8
      have hK₁9 : K₁.card ≤ 9 := by have := h10 K₁ hK₁; omega
      by_cases htwo : ∃ K₂ ∈ (comps U).erase K₁, 8 ≤ K₂.card
      · obtain ⟨K₂, hK₂e, hK₂8⟩ := htwo
        have hK₂ : K₂ ∈ comps U := mem_of_mem_erase hK₂e
        have hK₁₂ : K₂ ≠ K₁ := ne_of_mem_erase hK₂e
        have hK₂9 : K₂.card ≤ 9 := by have := h10 K₂ hK₂; omega
        let rest := ((comps U).erase K₁).erase K₂
        let c_n : ℤ := 252 + 6 * ((K₁.card : ℤ) - 3) + 6 * ((K₂.card : ℤ) - 3)
        have hmaster := master_lower_bound h U 115 false ∅ (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hmaster
        have hcross_two : ((K₁.card : ℤ) - 3) * crossOut U K₁ + ((K₂.card : ℤ) - 3) * crossOut U K₂ ≤
            ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K := by
          rw [← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]
          have hnn : 0 ≤ ∑ K ∈ rest, ((K.card : ℤ) - 3) * crossOut U K :=
            sum_nonneg fun K hKr => hcross_nn K (mem_of_mem_erase (mem_of_mem_erase hKr))
          linarith
        have hcr1 := crossOut_lower_k h hK₁ 1
        have hcr2 := crossOut_lower_k h hK₂ 1
        have hmass_rest : 9 * ∑ K ∈ rest, mass G K K ≤
            ∑ K ∈ rest, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
          rw [mul_sum]
          exact sum_le_sum fun K _ => mass_upper h K
        have hrest_faces : ∑ K ∈ rest, ((facesIn U K).card : ℤ) =
            27 - ((facesIn U K₁).card : ℤ) - ((facesIn U K₂).card : ℤ) := by
          have hsum : ∑ K ∈ comps U, ((facesIn U K).card : ℤ) = 27 := by
            rw [← Nat.cast_sum, sum_facesIn_card, hU]; norm_num
          rw [← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e] at hsum
          linarith
        have hrest_score : (27 - ((facesIn U K₁).card : ℤ) - ((facesIn U K₂).card : ℤ)) *
            (6 * 115 + 3 * c_n - 75) ≤
            ∑ K ∈ rest, compScore 115 c_n K.card (facesIn U K).card := by
          rw [← hrest_faces, sum_mul]
          refine sum_le_sum fun K hKr => ?_
          have hKm := mem_of_mem_erase (mem_of_mem_erase hKr)
          refine compScore_ge_base (validComp_of_mem h hKm) (by have := h10 K hKm; omega)
            (by norm_num) (by dsimp only [c_n]; omega) (by dsimp only [c_n]; omega) (Or.inl (by norm_num))
        have hexpand : ∑ K ∈ rest, compScore 115 c_n K.card (facesIn U K).card =
            (2 * 115 + 8) * (((pairsIn U).card : ℤ) - (K₁.card.choose 2 : ℤ) - (K₂.card.choose 2 : ℤ)) -
            ((∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ))) -
              ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) -
              ((K₂.card.choose 2 : ℤ) ^ 2 - 2 * (K₂.card.choose 4 : ℤ))) +
            3 * ((∑ K ∈ comps U, intInj2 K.card (facesIn U K).card) -
              intInj2 K₁.card (facesIn U K₁).card - intInj2 K₂.card (facesIn U K₂).card) +
            c_n * (((vertexUnion U).card : ℤ) - (K₁.card : ℤ) - (K₂.card : ℤ)) -
            ∑ K ∈ rest, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
          have hp1 : ((pairsIn U).card : ℤ) = (K₁.card.choose 2 : ℤ) + (K₂.card.choose 2 : ℤ) +
              ∑ K ∈ rest, (K.card.choose 2 : ℤ) := by
            rw [pairsIn_card, ← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]
            push_cast; ring
          have hv1 : ((vertexUnion U).card : ℤ) = (K₁.card : ℤ) + (K₂.card : ℤ) +
              ∑ K ∈ rest, (K.card : ℤ) := by
            rw [← sum_comps_card, ← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]
            push_cast; ring
          have hq1 : ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) =
              ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
              ((K₂.card.choose 2 : ℤ) ^ 2 - 2 * (K₂.card.choose 4 : ℤ)) +
              ∑ K ∈ rest, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) := by
            rw [← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]; ring
          have hi1 : ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card =
              intInj2 K₁.card (facesIn U K₁).card + intInj2 K₂.card (facesIn U K₂).card +
              ∑ K ∈ rest, intInj2 K.card (facesIn U K).card := by
            rw [← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]; ring
          unfold compScore
          simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hq1 ⊢
          rw [hp1, hv1, hq1, hi1]; ring
        have hmass_split : ∑ K ∈ comps U, mass G K K =
            mass G K₁ K₁ + mass G K₂ K₂ + ∑ K ∈ rest, mass G K K := by
          rw [← add_sum_erase _ _ hK₁, ← add_sum_erase _ _ hK₂e]; ring
        let a₁ : ℤ := (2 * 115 + 8) * (K₁.card.choose 2 : ℤ) -
          ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
          3 * intInj2 K₁.card (facesIn U K₁).card - 9 * mass G K₁ K₁
        let a₂ : ℤ := (2 * 115 + 8) * (K₂.card.choose 2 : ℤ) -
          ((K₂.card.choose 2 : ℤ) ^ 2 - 2 * (K₂.card.choose 4 : ℤ)) +
          3 * intInj2 K₂.card (facesIn U K₂).card - 9 * mass G K₂ K₂
        let b₁ : ℤ := 2 * (K₁.card : ℤ) * (14 * (K₁.card : ℤ) - mass G K₁ K₁) -
          2 * (K₁.card : ℤ) * 99 -
          ((K₁.card : ℤ) * (2 * (K₁.card : ℤ) ^ 2 - 2 * (K₁.card : ℤ)) - mass G K₁ K₁ ^ 2)
        let b₂ : ℤ := 2 * (K₂.card : ℤ) * (14 * (K₂.card : ℤ) - mass G K₂ K₂) -
          2 * (K₂.card : ℤ) * 99 -
          ((K₂.card : ℤ) * (2 * (K₂.card : ℤ) ^ 2 - 2 * (K₂.card : ℤ)) - mass G K₂ K₂ ^ 2)
        have hpre : (8 - 115 ^ 2 - 9 * 1386 +
            (27 - ((facesIn U K₁).card : ℤ) - ((facesIn U K₂).card : ℤ)) * (6 * 115 + 3 * c_n - 75) +
            c_n * ((K₁.card : ℤ) + (K₂.card : ℤ))) +
            a₁ + a₂ +
            ((252 - c_n) * ((vertexUnion U).card : ℤ) +
              6 * (((K₁.card : ℤ) - 3) * crossOut U K₁ + ((K₂.card : ℤ) - 3) * crossOut U K₂)) ≤
            8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) + 6 * ((quadsInj U).card : ℤ) := by
          dsimp only [a₁, a₂]
          linarith
        have hSpos : (0 : ℤ) ≤ (K₁.card : ℤ) * (K₂.card : ℤ) := mul_nonneg (by omega) (by omega)
        have hmain : (K₁.card : ℤ) * (K₂.card : ℤ) *
            (8 - 115 ^ 2 - 9 * 1386 +
              (27 - ((facesIn U K₁).card : ℤ) - ((facesIn U K₂).card : ℤ)) * (6 * 115 + 3 * c_n - 75) +
              c_n * ((K₁.card : ℤ) + (K₂.card : ℤ))) +
            (K₂.card : ℤ) * ((K₁.card : ℤ) * a₁ + 3 * ((K₁.card : ℤ) - 3) * b₁) +
            (K₁.card : ℤ) * ((K₂.card : ℤ) * a₂ + 3 * ((K₂.card : ℤ) - 3) * b₂) ≤
            (K₁.card : ℤ) * (K₂.card : ℤ) * (8 + 8 * ((pairsIn U).card : ℤ) +
              2 * ((quads U).card : ℤ) + 6 * ((quadsInj U).card : ℤ)) := by
          have hm1 := mul_le_mul_of_nonneg_left hpre hSpos
          have hm2 := mul_le_mul_of_nonneg_left hcr1
            (show (0 : ℤ) ≤ 3 * (K₂.card : ℤ) * ((K₁.card : ℤ) - 3) from
              mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega))
          have hm3 := mul_le_mul_of_nonneg_left hcr2
            (show (0 : ℤ) ≤ 3 * (K₁.card : ℤ) * ((K₂.card : ℤ) - 3) from
              mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega))
          have hcr1_rw : 3 * (K₂.card : ℤ) * ((K₁.card : ℤ) - 3) *
              (2 * 1 * (K₁.card : ℤ) * (14 * (K₁.card : ℤ) - mass G K₁ K₁) -
                1 * (1 + 1) * (K₁.card : ℤ) * ((99 : ℤ) - (vertexUnion U).card) -
                ((K₁.card : ℤ) * (2 * (K₁.card : ℤ) ^ 2 - 2 * (K₁.card : ℤ)) - mass G K₁ K₁ ^ 2)) =
              (K₂.card : ℤ) * (3 * ((K₁.card : ℤ) - 3) * b₁) +
              3 * (K₂.card : ℤ) * ((K₁.card : ℤ) - 3) * (2 * (K₁.card : ℤ) * ((vertexUnion U).card : ℤ)) := by
            dsimp only [b₁]; ring
          have hcr2_rw : 3 * (K₁.card : ℤ) * ((K₂.card : ℤ) - 3) *
              (2 * 1 * (K₂.card : ℤ) * (14 * (K₂.card : ℤ) - mass G K₂ K₂) -
                1 * (1 + 1) * (K₂.card : ℤ) * ((99 : ℤ) - (vertexUnion U).card) -
                ((K₂.card : ℤ) * (2 * (K₂.card : ℤ) ^ 2 - 2 * (K₂.card : ℤ)) - mass G K₂ K₂ ^ 2)) =
              (K₁.card : ℤ) * (3 * ((K₂.card : ℤ) - 3) * b₂) +
              3 * (K₁.card : ℤ) * ((K₂.card : ℤ) - 3) * (2 * (K₂.card : ℤ) * ((vertexUnion U).card : ℤ)) := by
            dsimp only [b₂]; ring
          have hident : (K₁.card : ℤ) * (K₂.card : ℤ) *
              ((252 - c_n) * ((vertexUnion U).card : ℤ) +
                6 * (((K₁.card : ℤ) - 3) * crossOut U K₁ + ((K₂.card : ℤ) - 3) * crossOut U K₂)) =
              3 * (K₂.card : ℤ) * ((K₁.card : ℤ) - 3) * (2 * 1 * (K₁.card : ℤ) * crossOut U K₁) +
              3 * (K₁.card : ℤ) * ((K₂.card : ℤ) - 3) * (2 * 1 * (K₂.card : ℤ) * crossOut U K₂) -
              3 * (K₂.card : ℤ) * ((K₁.card : ℤ) - 3) * (2 * (K₁.card : ℤ) * ((vertexUnion U).card : ℤ)) -
              3 * (K₁.card : ℤ) * ((K₂.card : ℤ) - 3) * (2 * (K₂.card : ℤ) * ((vertexUnion U).card : ℤ)) := by
            dsimp only [c_n]; ring
          have hmul_a : (K₁.card : ℤ) * (K₂.card : ℤ) * a₁ = (K₂.card : ℤ) * ((K₁.card : ℤ) * a₁) ∧
              (K₁.card : ℤ) * (K₂.card : ℤ) * a₂ = (K₁.card : ℤ) * ((K₂.card : ℤ) * a₂) :=
            ⟨by ring, by ring⟩
          rw [mul_add, mul_add, mul_add, hmul_a.1, hmul_a.2] at hm1
          rw [mul_add, mul_add]
          linarith
        have hb1 := branch3_single_bound K₁.card (facesIn U K₁).card (mass G K₁ K₁)
          (validComp_of_mem h hK₁) hK₁8 hK₁9 (facesIn_mass_lower h)
        have hb2 := branch3_single_bound K₂.card (facesIn U K₂).card (mass G K₂ K₂)
          (validComp_of_mem h hK₂) hK₂8 hK₂9 (facesIn_mass_lower h)
        exact branch3_combine K₁.card (facesIn U K₁).card K₂.card (facesIn U K₂).card
          ((K₁.card : ℤ) * a₁ + 3 * ((K₁.card : ℤ) - 3) * b₁)
          ((K₂.card : ℤ) * a₂ + 3 * ((K₂.card : ℤ) - 3) * b₂)
          (8 + 8 * ((pairsIn U).card : ℤ) + 2 * ((quads U).card : ℤ) + 6 * ((quadsInj U).card : ℤ))
          hb1 hb2 hmain
      · push Not at htwo
        have hrest_le7 : ∀ K ∈ (comps U).erase K₁, K.card ≤ 7 := fun K hKe => by
          have := htwo K hKe; omega
        have hrest_ex0 : ∀ K ∈ (comps U).erase K₁, 2 * (facesIn U K).card + 1 - K.card = 0 := by
          intro K hKe
          rcases validComp_le_seven (validComp_of_mem h (mem_of_mem_erase hKe)) (hrest_le7 K hKe) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hK1_ex : 2 ≤ 2 * (facesIn U K₁).card + 1 - K₁.card := by
          rw [← add_sum_erase _ _ hK₁, sum_eq_zero hrest_ex0, add_zero] at hexcess_sum
          exact hexcess_sum
        have hK1_56 : (K₁.card = 9 ∧ (facesIn U K₁).card = 6) ∨
            (K₁.card = 9 ∧ (facesIn U K₁).card = 5) := by
          rcases validComp_eight_nine (validComp_of_mem h hK₁) hK₁8 hK₁9 with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · omega
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
        rcases hK1_56 with ⟨hK1_9, ht1_6⟩ | ⟨hK1_9, ht1_5⟩
        · have hm36 : mass G K₁ K₁ = 36 := by
            have hlo := facesIn_mass_lower h (U := U) (K := K₁)
            have hhi := mass_upper h K₁
            rw [ht1_6] at hlo
            rw [hK1_9] at hhi
            norm_num at hlo hhi
            omega
          have hd0 : deltaOut G K₁ = 0 := by
            have hnn := deltaOut_nonneg (G := G) K₁
            have hup := deltaOut_upper h K₁
            rw [hK1_9, hm36] at hup
            norm_num at hup
            omega
          have hhit_le1 : ∀ y ∈ K₁ᶜ, hit G K₁ y ≤ 1 := by
            intro y hy
            have hnn : ∀ z ∈ K₁ᶜ, 0 ≤ hit G K₁ z * hit G K₁ z - hit G K₁ z := fun z _ => by
              have hz := hit_nonneg (G := G) K₁ z
              rcases eq_or_lt_of_le hz with h0 | hp
              · rw [← h0]; norm_num
              · nlinarith
            have hzy := (sum_eq_zero_iff_of_nonneg hnn).mp hd0 y hy
            nlinarith
          have hout_le : mass G K₁ (vertexUnion U)ᶜ ≤ 99 - (vertexUnion U).card := by
            have hsub : K₁ ⊆ vertexUnion U := by
              rw [← comps_biUnion_eq]; intro z hz; exact mem_biUnion.mpr ⟨K₁, hK₁, hz⟩
            rw [mass_symm]
            calc ∑ y ∈ (vertexUnion U)ᶜ, hit G K₁ y ≤ ∑ _y ∈ (vertexUnion U)ᶜ, (1 : ℤ) :=
                  sum_le_sum fun y hy => hhit_le1 y (compl_subset_compl.mpr hsub hy)
              _ = 99 - (vertexUnion U).card := by
                  rw [sum_const, nsmul_eq_mul, mul_one, card_compl, h.card,
                    Nat.cast_sub (h.card ▸ card_le_univ _)]
                  push_cast; rfl
          have hcr_ge : ((vertexUnion U).card : ℤ) - 9 ≤ crossOut U K₁ := by
            have heq := crossOut_eq h hK₁
            rw [hK1_9, hm36] at heq
            norm_num at heq
            linarith
          have hextra_ge : 10 * crossOut U K₁ ≤ extraSum U K₁ := by
            unfold extraSum crossOut
            rw [mass_symm]
            unfold mass
            rw [mul_sum]
            refine sum_le_sum fun y hy => ?_
            have hyU : y ∈ vertexUnion U := (mem_sdiff.mp hy).1
            have hynot : y ∉ K₁ := (mem_sdiff.mp hy).2
            have hyc : y ∈ K₁ᶜ := mem_compl.mpr hynot
            have h1 := hhit_le1 y hyc
            have hnn := hit_nonneg (G := G) K₁ y
            by_cases h0 : hit G K₁ y = 0
            · simp [h0]
            · have hy1 : hit G K₁ y = 1 := by omega
              obtain ⟨Ly, hLyU, hfy, hyLy⟩ := faceOf_spec hyU
              have hLy_disj : Disjoint K₁ Ly.val := by
                have hLySub : Ly.val ⊆ comp U y := face_subset_comp hLyU hyLy
                have hne : K₁ ≠ comp U y := fun e => hynot (e ▸ mem_comp_self hyU)
                exact (comps_pairwiseDisjoint U hK₁ (mem_image_of_mem _ hyU) hne).mono_right hLySub
              have hsum_b : ∑ b ∈ (faceOf U y).erase y, hit G K₁ b ≤ 2 := by
                rw [hfy]
                calc ∑ b ∈ Ly.val.erase y, hit G K₁ b ≤ ∑ _b ∈ Ly.val.erase y, (1 : ℤ) :=
                      sum_le_sum fun b hb => hhit_le1 b (mem_compl.mpr fun hbK =>
                        disjoint_left.mp hLy_disj hbK (mem_of_mem_erase hb))
                  _ = 2 := by
                      rw [sum_const, card_erase_of_mem hyLy, (triangle_face Ly).card_eq, nsmul_eq_mul]
                      norm_num
              unfold extraAt
              rw [hK1_9, hy1]
              norm_num
              linarith
          have hmaster := master_lower_bound h U 99 true K₁ (fun _ => hK₁)
          simp only [↓reduceIte] at hmaster
          have hcross_single : ((K₁.card : ℤ) - 3) * crossOut U K₁ ≤
              ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K :=
            single_le_sum hcross_nn hK₁
          have hmass_rest : 9 * ∑ K ∈ (comps U).erase K₁, mass G K K ≤
              ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
            rw [mul_sum]
            exact sum_le_sum fun K _ => mass_upper h K
          have hrest_faces : ∑ K ∈ (comps U).erase K₁, ((facesIn U K).card : ℤ) = 21 := by
            have hsum : ∑ K ∈ comps U, ((facesIn U K).card : ℤ) = 27 := by
              rw [← Nat.cast_sum, sum_facesIn_card, hU]; norm_num
            rw [← add_sum_erase _ _ hK₁, ht1_6] at hsum
            norm_num at hsum; linarith
          have hrest_score : 21 * (6 * 99 + 3 * 318 - 75 : ℤ) ≤
              ∑ K ∈ (comps U).erase K₁, compScore 99 318 K.card (facesIn U K).card := by
            rw [← hrest_faces, sum_mul]
            refine sum_le_sum fun K hKe => ?_
            have hKm := mem_of_mem_erase hKe
            exact compScore_ge_base (validComp_of_mem h hKm) (by have := hrest_le7 K hKe; omega)
              (by norm_num) (by norm_num) (by norm_num) (Or.inr (hrest_le7 K hKe))
          have hexpand : ∑ K ∈ (comps U).erase K₁, compScore 99 318 K.card (facesIn U K).card =
              (2 * 99 + 8) * (((pairsIn U).card : ℤ) - (K₁.card.choose 2 : ℤ)) -
              ((∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ))) -
                ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ))) +
              3 * ((∑ K ∈ comps U, intInj2 K.card (facesIn U K).card) -
                intInj2 K₁.card (facesIn U K₁).card) +
              318 * (((vertexUnion U).card : ℤ) - (K₁.card : ℤ)) -
              ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
            have hp1 : ((pairsIn U).card : ℤ) =
                (K₁.card.choose 2 : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card.choose 2 : ℤ) := by
              rw [pairsIn_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
            have hv1 : ((vertexUnion U).card : ℤ) =
                (K₁.card : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card : ℤ) := by
              rw [← sum_comps_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
            have hq1 : ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) =
                ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
                ∑ K ∈ (comps U).erase K₁, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) :=
              (add_sum_erase _ _ hK₁).symm
            have hi1 : ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card =
                intInj2 K₁.card (facesIn U K₁).card +
                ∑ K ∈ (comps U).erase K₁, intInj2 K.card (facesIn U K).card :=
              (add_sum_erase _ _ hK₁).symm
            unfold compScore
            simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hq1 ⊢
            rw [hp1, hv1, hq1, hi1]; ring
          have hmass_split : ∑ K ∈ comps U, mass G K K =
              36 + ∑ K ∈ (comps U).erase K₁, mass G K K := by
            rw [← add_sum_erase _ _ hK₁, hm36]
          have hK1_vals : K₁.card.choose 2 = 36 ∧ K₁.card.choose 4 = 126 ∧
              intInj2 K₁.card (facesIn U K₁).card = 126 := by
            rw [hK1_9, ht1_6]; decide
          rw [hK1_vals.1, hK1_vals.2.1, hK1_vals.2.2] at hexpand
          rw [hK1_9] at hcross_single hexpand
          norm_num at hmaster hrest_score hexpand hcross_single
          linarith
        · by_cases hex5 : ∃ K₂ ∈ (comps U).erase K₁, 5 ≤ K₂.card
          · obtain ⟨K₂, hK₂e, hK₂5⟩ := hex5
            have hK₂m := mem_of_mem_erase hK₂e
            have hK₂_57 : (K₂.card = 5 ∧ (facesIn U K₂).card = 2) ∨
                (K₂.card = 7 ∧ (facesIn U K₂).card = 3) := by
              rcases validComp_le_seven (validComp_of_mem h hK₂m) (hrest_le7 K₂ hK₂e) with
                ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · omega
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h2⟩
            have hmaster := master_lower_bound h U 105 false ∅ (by simp)
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hmaster
            have hcross_single : ((K₁.card : ℤ) - 3) * crossOut U K₁ ≤
                ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K :=
              single_le_sum hcross_nn hK₁
            have hcr1 := crossOut_lower_k h hK₁ 1
            have hmass_rest : 9 * ∑ K ∈ (comps U).erase K₁, mass G K K ≤
                ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
              rw [mul_sum]
              exact sum_le_sum fun K _ => mass_upper h K
            have hrest_faces : ∑ K ∈ (comps U).erase K₁, ((facesIn U K).card : ℤ) = 22 := by
              have hsum : ∑ K ∈ comps U, ((facesIn U K).card : ℤ) = 27 := by
                rw [← Nat.cast_sum, sum_facesIn_card, hU]; norm_num
              rw [← add_sum_erase _ _ hK₁, ht1_5] at hsum
              norm_num at hsum; linarith
            have hrest_score : 22 * (1419 : ℤ) + 556 ≤
                ∑ K ∈ (comps U).erase K₁, compScore 105 288 K.card (facesIn U K).card := by
              rw [← add_sum_erase _ _ hK₂e]
              have hK₂_gap : ((facesIn U K₂).card : ℤ) * 1419 + 556 ≤
                  compScore 105 288 K₂.card (facesIn U K₂).card := by
                rcases hK₂_57 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1, h2]; decide)
              have hrem : ∑ K ∈ ((comps U).erase K₁).erase K₂, ((facesIn U K).card : ℤ) * 1419 ≤
                  ∑ K ∈ ((comps U).erase K₁).erase K₂, compScore 105 288 K.card (facesIn U K).card := by
                refine sum_le_sum fun K hKr => ?_
                have hKe := mem_of_mem_erase hKr
                have hKm := mem_of_mem_erase hKe
                have := compScore_ge_base (N₀ := 105) (c_n := 288) (validComp_of_mem h hKm)
                  (by have := hrest_le7 K hKe; omega) (by norm_num) (by norm_num) (by norm_num)
                  (Or.inr (hrest_le7 K hKe))
                norm_num at this
                exact this
              have hsum_f : ((facesIn U K₂).card : ℤ) +
                  ∑ K ∈ ((comps U).erase K₁).erase K₂, ((facesIn U K).card : ℤ) = 22 := by
                rw [← hrest_faces]
                exact add_sum_erase _ (fun K => ((facesIn U K).card : ℤ)) hK₂e
              rw [← sum_mul] at hrem
              linarith
            have hexpand : ∑ K ∈ (comps U).erase K₁, compScore 105 288 K.card (facesIn U K).card =
                (2 * 105 + 8) * (((pairsIn U).card : ℤ) - (K₁.card.choose 2 : ℤ)) -
                ((∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ))) -
                  ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ))) +
                3 * ((∑ K ∈ comps U, intInj2 K.card (facesIn U K).card) -
                  intInj2 K₁.card (facesIn U K₁).card) +
                288 * (((vertexUnion U).card : ℤ) - (K₁.card : ℤ)) -
                ∑ K ∈ (comps U).erase K₁, (27 * (K.card : ℤ) + (K.card : ℤ) ^ 2) := by
              have hp1 : ((pairsIn U).card : ℤ) =
                  (K₁.card.choose 2 : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card.choose 2 : ℤ) := by
                rw [pairsIn_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
              have hv1 : ((vertexUnion U).card : ℤ) =
                  (K₁.card : ℤ) + ∑ K ∈ (comps U).erase K₁, (K.card : ℤ) := by
                rw [← sum_comps_card, ← add_sum_erase _ _ hK₁, Nat.cast_add, Nat.cast_sum]
              have hq1 : ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) =
                  ((K₁.card.choose 2 : ℤ) ^ 2 - 2 * (K₁.card.choose 4 : ℤ)) +
                  ∑ K ∈ (comps U).erase K₁, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) :=
                (add_sum_erase _ _ hK₁).symm
              have hi1 : ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card =
                  intInj2 K₁.card (facesIn U K₁).card +
                  ∑ K ∈ (comps U).erase K₁, intInj2 K.card (facesIn U K).card :=
                (add_sum_erase _ _ hK₁).symm
              unfold compScore
              simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hq1 ⊢
              rw [hp1, hv1, hq1, hi1]; ring
            have hmass_split : ∑ K ∈ comps U, mass G K K =
                mass G K₁ K₁ + ∑ K ∈ (comps U).erase K₁, mass G K K := (add_sum_erase _ _ hK₁).symm
            have hm30 : 30 ≤ mass G K₁ K₁ := by
              have := facesIn_mass_lower h (U := U) (K := K₁)
              rw [ht1_5] at this; norm_num at this; exact this
            have hK1_vals : K₁.card.choose 2 = 36 ∧ K₁.card.choose 4 = 126 ∧
                intInj2 K₁.card (facesIn U K₁).card = 63 := by
              rw [hK1_9, ht1_5]; decide
            rw [hK1_vals.1, hK1_vals.2.1, hK1_vals.2.2] at hexpand
            rw [hK1_9] at hcross_single hcr1 hexpand
            norm_num at hmaster hcross_single hcr1 hexpand hrest_score
            have hsq : 0 ≤ mass G K₁ K₁ ^ 2 - 60 * mass G K₁ K₁ + 900 := by
              have := sq_nonneg (mass G K₁ K₁ - 30); linarith
            linarith
          · push Not at hex5
            have hall3 : ∀ K ∈ (comps U).erase K₁, K.card = 3 ∧ (facesIn U K).card = 1 := by
              intro K hKe
              rcases validComp_le_seven (validComp_of_mem h (mem_of_mem_erase hKe)) (hrest_le7 K hKe) with
                ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1, h2⟩
              · have := hex5 K hKe; omega
              · have := hex5 K hKe; omega
            have hcnt22 : ((comps U).erase K₁).card = 22 := by
              have hsum := sum_facesIn_card U
              rw [← add_sum_erase _ _ hK₁, hU, ht1_5] at hsum
              have h1 : ∑ K ∈ (comps U).erase K₁, (facesIn U K).card = ((comps U).erase K₁).card := by
                rw [sum_congr rfl fun K hKe => (hall3 K hKe).2, sum_const, smul_eq_mul, mul_one]
              omega
            have hn75 : (vertexUnion U).card = 75 := by
              rw [← sum_comps_card, ← add_sum_erase _ _ hK₁, hK1_9,
                sum_congr rfl fun K hKe => (hall3 K hKe).1, sum_const, hcnt22, smul_eq_mul]
            have hN2_102 : (pairsIn U).card = 102 := by
              rw [pairsIn_card, ← add_sum_erase _ _ hK₁, hK1_9,
                sum_congr rfl fun K hKe => by rw [(hall3 K hKe).1], sum_const, hcnt22, smul_eq_mul]
              decide
            have h2N4_9162 : 2 * ((quads U).card : ℤ) = 9162 := by
              have hqid := quads_card_identity U
              have hsumq : ∑ K ∈ comps U, ((K.card.choose 2 : ℤ) ^ 2 - 2 * (K.card.choose 4 : ℤ)) = 1242 := by
                rw [← add_sum_erase _ _ hK₁, hK1_9,
                  sum_congr rfl fun K hKe => by rw [(hall3 K hKe).1], sum_const, hcnt22, nsmul_eq_mul]
                decide
              rw [hN2_102, hsumq] at hqid
              norm_num at hqid
              linarith
            have h3int_189 : 189 ≤ 3 * ∑ K ∈ comps U, intInj2 K.card (facesIn U K).card := by
              rw [← add_sum_erase _ _ hK₁, hK1_9, ht1_5]
              have hnn : 0 ≤ ∑ K ∈ (comps U).erase K₁, intInj2 K.card (facesIn U K).card :=
                sum_nonneg fun K _ => le_max_left 0 _
              have h63 : intInj2 9 5 = 63 := by decide
              rw [h63]
              linarith
            have hmass_rest : ∑ K ∈ (comps U).erase K₁, mass G K K = 132 := by
              have hpt : ∀ K ∈ (comps U).erase K₁, mass G K K = 6 := by
                intro K hKe
                have hKm := mem_of_mem_erase hKe
                have hlo := facesIn_mass_lower h (U := U) (K := K)
                rw [(hall3 K hKe).2] at hlo
                have hup : mass G K K ≤ 6 := by
                  have h3 := (hall3 K hKe).1
                  unfold mass hit
                  calc ∑ x ∈ K, ∑ y ∈ K, edge G x y
                      = ∑ x ∈ K, ∑ y ∈ K.erase x, edge G x y := by
                        refine sum_congr rfl fun x hx => ?_
                        rw [← add_sum_erase _ _ hx, show edge G x x = 0 by simp [edge], zero_add]
                    _ ≤ ∑ x ∈ K, ∑ _y ∈ K.erase x, (1 : ℤ) :=
                        sum_le_sum fun x _ => sum_le_sum fun y _ => by unfold edge; split <;> norm_num
                    _ = 6 := by
                        have hc : ∀ x ∈ K, ∑ _y ∈ K.erase x, (1 : ℤ) = 2 := fun x hx => by
                          rw [sum_const, card_erase_of_mem hx, h3, nsmul_eq_mul]; norm_num
                        rw [sum_congr rfl hc, sum_const, h3, nsmul_eq_mul]; norm_num
                omega
              rw [sum_congr rfl hpt, sum_const, hcnt22, nsmul_eq_mul]
              norm_num
            have hcr_dir_ge : 582 - mass G K₁ K₁ ≤ ((crossDir U).card : ℤ) := by
              have hcr := crossDir_card U
              have hml := mass_lower_compl h (vertexUnion U)
              rw [hn75] at hml
              rw [← add_sum_erase _ _ hK₁, hmass_rest] at hcr
              norm_num at hml
              linarith
            have hextra_ge : 10 * crossOut U K₁ - 4 * deltaOut G K₁ ≤ extraSum U K₁ := by
              have hpart : vertexUnion U \ K₁ = ((comps U).erase K₁).biUnion id := by
                ext y
                simp only [mem_sdiff, mem_biUnion, id_eq, mem_erase]
                constructor
                · rintro ⟨hyU, hynot⟩
                  exact ⟨comp U y, ⟨fun e => hynot (e ▸ mem_comp_self hyU), mem_image_of_mem _ hyU⟩,
                    mem_comp_self hyU⟩
                · rintro ⟨K, ⟨hne, hKm⟩, hyK⟩
                  exact ⟨by rw [← comps_biUnion_eq]; exact mem_biUnion.mpr ⟨K, hKm, hyK⟩,
                    fun hy1 => disjoint_left.mp (comps_pairwiseDisjoint U hKm hK₁ hne) hyK hy1⟩
              have hpw : (((comps U).erase K₁ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
                (comps_pairwiseDisjoint U).subset (erase_subset _ _)
              have hsub_compl : vertexUnion U \ K₁ ⊆ K₁ᶜ := fun y hy => mem_compl.mpr (mem_sdiff.mp hy).2
              have hsum_delta : ∑ K ∈ (comps U).erase K₁,
                  ∑ y ∈ K, (hit G K₁ y * hit G K₁ y - hit G K₁ y) ≤ deltaOut G K₁ := by
                have hbi := sum_biUnion hpw (f := fun y => hit G K₁ y * hit G K₁ y - hit G K₁ y)
                simp only [id_eq] at hbi
                rw [← hbi, ← hpart]
                refine sum_le_sum_of_subset_of_nonneg hsub_compl fun y _ _ => ?_
                have hnn := hit_nonneg (G := G) K₁ y
                have h1 : 0 ≤ hit G K₁ y * (hit G K₁ y - 1) := by
                  rcases eq_or_lt_of_le hnn with h0 | hp
                  · rw [← h0]; norm_num
                  · exact mul_nonneg hnn (by omega)
                linarith
              have hcr_part : crossOut U K₁ = ∑ K ∈ (comps U).erase K₁, ∑ y ∈ K, hit G K₁ y := by
                unfold crossOut
                rw [mass_symm]
                unfold mass
                rw [hpart, sum_biUnion hpw]
                simp only [id_eq]
              have hex_part : extraSum U K₁ =
                  ∑ K ∈ (comps U).erase K₁, ∑ y ∈ K, hit G K₁ y * extraAt U K₁ y := by
                unfold extraSum
                rw [hpart, sum_biUnion hpw]
                simp only [id_eq]
              have hcomp_ineq : ∀ K ∈ (comps U).erase K₁,
                  10 * (∑ y ∈ K, hit G K₁ y) - 4 * (∑ y ∈ K, (hit G K₁ y * hit G K₁ y - hit G K₁ y)) ≤
                  ∑ y ∈ K, hit G K₁ y * extraAt U K₁ y := by
                intro K hKe
                have hKm := mem_of_mem_erase hKe
                have hK3 := (hall3 K hKe).1
                obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hK3
                have hK3' : ({y₁, y₂, y₃} : Finset V).card = 3 := by
                  rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
                have hf1 : faceOf U y₁ = {y₁, y₂, y₃} := faceOf_eq_of_card_three hKm hK3' (by simp)
                have hf2 : faceOf U y₂ = {y₁, y₂, y₃} := faceOf_eq_of_card_three hKm hK3' (by simp)
                have hf3 : faceOf U y₃ = {y₁, y₂, y₃} := faceOf_eq_of_card_three hKm hK3' (by simp)
                have he1 : ({y₁, y₂, y₃} : Finset V).erase y₁ = {y₂, y₃} := by
                  ext z; simp only [mem_erase, mem_insert, mem_singleton]
                  exact ⟨fun ⟨hne, hz⟩ => hz.resolve_left hne,
                    fun hz => ⟨by rcases hz with rfl | rfl <;> [exact h12.symm; exact h13.symm], Or.inr hz⟩⟩
                have he2 : ({y₁, y₂, y₃} : Finset V).erase y₂ = {y₁, y₃} := by
                  ext z; simp only [mem_erase, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨hne, rfl | rfl | rfl⟩
                    · exact Or.inl rfl
                    · exact (hne rfl).elim
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨h12, Or.inl rfl⟩
                    · exact ⟨h23.symm, Or.inr (Or.inr rfl)⟩
                have he3 : ({y₁, y₂, y₃} : Finset V).erase y₃ = {y₁, y₂} := by
                  ext z; simp only [mem_erase, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨hne, rfl | rfl | rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact (hne rfl).elim
                  · rintro (rfl | rfl)
                    · exact ⟨h13, Or.inl rfl⟩
                    · exact ⟨h23, Or.inr (Or.inl rfl)⟩
                have hsum3 : ∀ f : V → ℤ, ∑ y ∈ ({y₁, y₂, y₃} : Finset V), f y = f y₁ + f y₂ + f y₃ := fun f => by
                  rw [sum_insert (by simp [h12, h13]), sum_pair h23]; ring
                rw [hsum3, hsum3, hsum3]
                unfold extraAt
                rw [hK1_9, hf1, hf2, hf3, he1, he2, he3, sum_pair h23, sum_pair h13, sum_pair h12]
                push_cast
                have hdiff : hit G K₁ y₁ * (2 * ((9 : ℤ) - 3) - 2 * (hit G K₁ y₁ - 1) - (hit G K₁ y₂ + hit G K₁ y₃)) +
                    hit G K₁ y₂ * (2 * ((9 : ℤ) - 3) - 2 * (hit G K₁ y₂ - 1) - (hit G K₁ y₁ + hit G K₁ y₃)) +
                    hit G K₁ y₃ * (2 * ((9 : ℤ) - 3) - 2 * (hit G K₁ y₃ - 1) - (hit G K₁ y₁ + hit G K₁ y₂)) -
                    (10 * (hit G K₁ y₁ + hit G K₁ y₂ + hit G K₁ y₃) -
                      4 * (hit G K₁ y₁ * hit G K₁ y₁ - hit G K₁ y₁ + (hit G K₁ y₂ * hit G K₁ y₂ - hit G K₁ y₂) +
                        (hit G K₁ y₃ * hit G K₁ y₃ - hit G K₁ y₃))) =
                    (hit G K₁ y₁ - hit G K₁ y₂) ^ 2 + (hit G K₁ y₂ - hit G K₁ y₃) ^ 2 +
                    (hit G K₁ y₃ - hit G K₁ y₁) ^ 2 := by ring
                linarith [sq_nonneg (hit G K₁ y₁ - hit G K₁ y₂),
                  sq_nonneg (hit G K₁ y₂ - hit G K₁ y₃), sq_nonneg (hit G K₁ y₃ - hit G K₁ y₁)]
              have hsum_all := sum_le_sum hcomp_ineq
              rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← hcr_part, ← hex_part] at hsum_all
              linarith
            have hcr_k1 : 204 - 2 * mass G K₁ K₁ - deltaOut G K₁ ≤ 2 * crossOut U K₁ := by
              have heq := crossOut_eq h hK₁
              have hout := mass_outside_upper_k h hK₁ 1
              rw [hK1_9] at heq
              rw [hn75] at hout
              norm_num at heq hout
              linarith
            have hd_up : 9 * deltaOut G K₁ ≤ 1296 - mass G K₁ K₁ ^ 2 := by
              have hup := deltaOut_upper h K₁
              rw [hK1_9] at hup
              norm_num at hup
              linarith
            have hm30 : 30 ≤ mass G K₁ K₁ := by
              have := facesIn_mass_lower h (U := U) (K := K₁)
              rw [ht1_5] at this; norm_num at this; exact this
            have hint := internal_inj_lower h U
            have hcr_inj := weighted_cross_inj_core h U true K₁ (fun _ => hK₁)
            simp only [↓reduceIte] at hcr_inj
            have hcross_single : ((K₁.card : ℤ) - 3) * crossOut U K₁ ≤
                ∑ K ∈ comps U, ((K.card : ℤ) - 3) * crossOut U K :=
              single_le_sum hcross_nn hK₁
            rw [hK1_9] at hcross_single
            have hqsp : ((quadsInj U).card : ℤ) =
                ((quadsInj U ∩ quadsSame U).card : ℤ) + ((quadsInj U ∩ quadsSplit U).card : ℤ) := by
              exact_mod_cast quadsInj_split_sum U
            rw [hN2_102, h2N4_9162]
            norm_num at hcross_single ⊢
            have hsq : 0 ≤ mass G K₁ K₁ ^ 2 - 60 * mass G K₁ K₁ + 900 := by
              have := sq_nonneg (mass G K₁ K₁ - 30); linarith
            linarith

end Density

end Conway99.Transport
