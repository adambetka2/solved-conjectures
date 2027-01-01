module

public import Conway99.PlaneTransfer
public import Conway99.BinarySupport
public import Conway99.TriangleComponents
public import Conway99.DualSupport
public import Conway99.ComponentDensity
public import Conway99.ModularRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def Corners.transferBlock (c : Corners G) (U : Finset (Face G))
    (orient : Face G → Finset (Face G)) : Matrix V (U × Fin 2) ℤ :=
  Matrix.of fun i p => c.transfer (orient p.1.val) p.1.val i p.2

def Corners.crossingBlock (c : Corners G) (U : Finset (Face G))
    (orient : Face G → Finset (Face G)) : Matrix V (U × Fin 2) ℤ :=
  Matrix.of fun i p => (c.crossing (orient p.1.val) p.1.val * c.response (orient p.1.val) p.1.val) i p.2

def pairVec (x y : V) : V → ZMod 2 :=
  fun i => (if i = x then 1 else 0) + (if i = y then 1 else 0)

omit [Fintype V] in
lemma pairVec_self (x : V) : pairVec x x = 0 := by
  funext i
  simp only [pairVec, Pi.zero_apply]
  by_cases h : i = x <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]

omit [Fintype V] in
lemma pairVec_comm (x y : V) : pairVec x y = pairVec y x := by
  funext i
  simp only [pairVec, add_comm]

omit [Fintype V] in
lemma pairVec_add (x y z : V) : pairVec x y + pairVec y z = pairVec x z := by
  funext i
  simp only [pairVec, Pi.add_apply]
  have f : ∀ a b c : ZMod 2, (a + b) + (b + c) = a + c := by decide
  exact f _ _ _

omit [Fintype V] in
lemma pairVec_eq_indicator {x y : V} (hne : x ≠ y) : pairVec x y = indicator {x, y} := by
  funext i
  simp only [pairVec, indicator, mem_insert, mem_singleton]
  by_cases hx : i = x
  · subst hx; simp [hne]
  · by_cases hy : i = y
    · subst hy; simp [hne.symm]
    · simp [hx, hy]

omit [Fintype V] in
lemma indicator_union_disjoint {A B : Finset V} (hd : Disjoint A B) :
    indicator (A ∪ B) = indicator A + indicator B := by
  have hsu : symmDiff A B = A ∪ B := by
    ext x
    simp only [mem_symmDiff, mem_union]
    have hx : x ∈ A → x ∉ B := fun ha => disjoint_left.mp hd ha
    tauto
  rw [← hsu, indicator_symmDiff]

omit [Fintype V] in
lemma binaryCast_pulse (x z i : V) : binaryCast (pulse x z i) = pairVec x z i := by
  simp only [pulse, mark, mem_singleton, binaryCast, pairVec, map_sub, apply_ite (Int.castRingHom (ZMod 2)),
    map_one, map_zero]
  have f : ∀ a b : ZMod 2, a - b = a + b := by decide
  exact f _ _

lemma Corners.transferBlock_col_mem (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G)) (L : U) (k : Fin 2) :
    binaryOp G *ᵥ (fun j => binaryCast (c.directions L.val j k)) ∈
      LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin := by
  refine ⟨Pi.single (L, k) 1, ?_⟩
  funext i
  simp only [mulVecLin_apply, mulVec, dotProduct, Matrix.map_apply, transferBlock, Matrix.of_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hp := congrFun (congrFun (c.transfer_parity h (orient L.val) L.val) i) k
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] at hp
  rw [hp]
  rfl

lemma Corners.transferBlock_face_pair (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G))
    {L : Face G} (hL : L ∈ U) {x y : V} (hx : x ∈ L.val) (hy : y ∈ L.val) :
    binaryOp G *ᵥ pairVec x y ∈
      LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin := by
  let W := LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin
  have hxz : binaryOp G *ᵥ pairVec (c.x L) (c.z L) ∈ W := by
    have h0 := c.transferBlock_col_mem h U orient ⟨L, hL⟩ 0
    convert h0 using 2
    funext j
    simp only [directions, Matrix.of_apply, Matrix.cons_val_zero, binaryCast_pulse]
  have hyz : binaryOp G *ᵥ pairVec (c.y L) (c.z L) ∈ W := by
    have h1 := c.transferBlock_col_mem h U orient ⟨L, hL⟩ 1
    convert h1 using 2
    funext j
    simp only [directions, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      binaryCast_pulse]
  have hxy : binaryOp G *ᵥ pairVec (c.x L) (c.y L) ∈ W := by
    have hsum : pairVec (c.x L) (c.y L) = pairVec (c.x L) (c.z L) + pairVec (c.y L) (c.z L) := by
      rw [pairVec_comm (c.y L) (c.z L), pairVec_add]
    rw [hsum, mulVec_add]
    exact W.add_mem hxz hyz
  rw [c.points L] at hx hy
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rw [pairVec_self, mulVec_zero]; exact W.zero_mem
  · exact hxy
  · exact hxz
  · rw [pairVec_comm]; exact hxy
  · rw [pairVec_self, mulVec_zero]; exact W.zero_mem
  · exact hyz
  · rw [pairVec_comm]; exact hxz
  · rw [pairVec_comm]; exact hyz
  · rw [pairVec_self, mulVec_zero]; exact W.zero_mem

lemma Corners.transferBlock_reachable_pair (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G))
    {x y : V} (hr : (subGraph U).Reachable x y) :
    binaryOp G *ᵥ pairVec x y ∈
      LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil =>
    rw [pairVec_self, mulVec_zero]
    exact Submodule.zero_mem _
  | @cons u v w huv _ ih =>
    obtain ⟨_, L, hL, hu, hv⟩ := huv
    rw [← pairVec_add u v w, mulVec_add]
    exact Submodule.add_mem _ (c.transferBlock_face_pair h U orient hL hu hv) ih

section RankLower

open scoped Classical

lemma Corners.transferBlock_pairs_mem (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G))
    {S : Finset V} (hS : S ∈ pairsIn U) :
    binaryOp G *ᵥ indicator S ∈
      LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin := by
  obtain ⟨K, hK, hSK⟩ := mem_biUnion.mp hS
  obtain ⟨hsub, hc2⟩ := mem_powersetCard.mp hSK
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hc2
  obtain ⟨v, _, rfl⟩ := mem_image.mp hK
  have hx : x ∈ comp U v := hsub (by simp)
  have hy : y ∈ comp U v := hsub (by simp)
  have hr : (subGraph U).Reachable x y := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  rw [← pairVec_eq_indicator hxy]
  exact c.transferBlock_reachable_pair h U orient hr

lemma Corners.transferBlock_quads_mem (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G))
    {S : Finset V} (hS : S ∈ quads U) :
    binaryOp G *ᵥ indicator S ∈
      LinearMap.range ((c.transferBlock U orient).map binaryCast).mulVecLin := by
  rcases mem_union.mp hS with h1 | h2
  · obtain ⟨K, hK, hSK⟩ := mem_biUnion.mp h1
    obtain ⟨hsub, hc4⟩ := mem_powersetCard.mp hSK
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S.card)
    have hc3 : (S.erase a).card = 3 := by rw [card_erase_of_mem ha, hc4]
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (S.erase a).card)
    have hc2 : ((S.erase a).erase b).card = 2 := by rw [card_erase_of_mem hb, hc3]
    obtain ⟨d, e, hde, hEq⟩ := card_eq_two.mp hc2
    have hba : b ≠ a := ne_of_mem_erase hb
    have hbS : b ∈ S := mem_of_mem_erase hb
    have hd_mem : d ∈ (S.erase a).erase b := hEq ▸ by simp
    have he_mem : e ∈ (S.erase a).erase b := hEq ▸ by simp
    have hdb : d ≠ b := ne_of_mem_erase hd_mem
    have hda : d ≠ a := ne_of_mem_erase (mem_of_mem_erase hd_mem)
    have hdS : d ∈ S := mem_of_mem_erase (mem_of_mem_erase hd_mem)
    have heb : e ≠ b := ne_of_mem_erase he_mem
    have hea : e ≠ a := ne_of_mem_erase (mem_of_mem_erase he_mem)
    have heS : e ∈ S := mem_of_mem_erase (mem_of_mem_erase he_mem)
    have hSeq : S = ({a, b} : Finset V) ∪ {d, e} := by
      have h1' := insert_erase hb
      rw [hEq] at h1'
      have h2' := insert_erase ha
      rw [← h1'] at h2'
      ext x
      rw [← h2']
      simp [or_left_comm]
    have hdisj : Disjoint ({a, b} : Finset V) {d, e} := by
      rw [disjoint_left]
      intro x hx₁ hx₂
      simp only [mem_insert, mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h' | h'
      · exact hda h'.symm
      · exact hea h'.symm
      · exact hdb h'.symm
      · exact heb h'.symm
    have hind : indicator S = pairVec a b + pairVec d e := by
      rw [hSeq, indicator_union_disjoint hdisj, pairVec_eq_indicator hba.symm,
        pairVec_eq_indicator hde]
    obtain ⟨v, _, rfl⟩ := mem_image.mp hK
    have hr1 : (subGraph U).Reachable a b :=
      (mem_filter.mp (hsub ha)).2.symm.trans (mem_filter.mp (hsub hbS)).2
    have hr2 : (subGraph U).Reachable d e :=
      (mem_filter.mp (hsub hdS)).2.symm.trans (mem_filter.mp (hsub heS)).2
    rw [hind, mulVec_add]
    exact Submodule.add_mem _ (c.transferBlock_reachable_pair h U orient hr1)
      (c.transferBlock_reachable_pair h U orient hr2)
  · obtain ⟨K₁, hK₁, K₂, hK₂, hne, P₁, hP₁, P₂, hP₂, rfl⟩ := mem_quadsSplit_iff.mp h2
    obtain ⟨h1sub, h1c⟩ := mem_powersetCard.mp hP₁
    obtain ⟨h2sub, h2c⟩ := mem_powersetCard.mp hP₂
    have hdisj : Disjoint P₁ P₂ :=
      (comps_pairwiseDisjoint U hK₁ hK₂ hne).mono h1sub h2sub
    have h1m : P₁ ∈ pairsIn U := mem_biUnion.mpr ⟨K₁, hK₁, hP₁⟩
    have h2m : P₂ ∈ pairsIn U := mem_biUnion.mpr ⟨K₂, hK₂, hP₂⟩
    rw [indicator_union_disjoint hdisj, mulVec_add]
    exact Submodule.add_mem _ (c.transferBlock_pairs_mem h U orient h1m)
      (c.transferBlock_pairs_mem h U orient h2m)

lemma Corners.transfer_binary_rank_of_card_eq (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (hU : U.card = 27) (orient : Face G → Finset (Face G)) :
    12 ≤ ((c.transferBlock U orient).map binaryCast).rank := by
  let Y₂ := (c.transferBlock U orient).map binaryCast
  let W := LinearMap.range Y₂.mulVecLin
  by_cases hnk : 53 ≤ (vertexUnion U).card - (comps U).card
  · have h12 := dual_rank_ge_twelve h U hU hnk W fun S hS => c.transferBlock_pairs_mem h U orient hS
    rwa [Matrix.finrank_range_mulVecLin] at h12
  · push Not at hnk
    let f : Finset V → (V → ZMod 2) := fun S => binaryOp G *ᵥ indicator S
    let I₀ : Finset (V → ZMod 2) := {0}
    let I₂ : Finset (V → ZMod 2) := (pairsIn U).image f
    let I₄ : Finset (V → ZMod 2) := (quadsInj U).image f
    let Qrem : Finset (Finset V) := quads U \ quadsInj U
    let Irem : Finset (V → ZMod 2) := Qrem.image f
    have hf_empty : f ∅ = 0 := by
      have : indicator (∅ : Finset V) = 0 := by ext i; simp [indicator]
      simp [f, this]
    have hI₂_card : I₂.card = (pairsIn U).card := by
      refine card_image_of_injOn fun A hA B hB heq => ?_
      by_contra hne
      have hA2 : A.card = 2 := by
        obtain ⟨_, _, hAK⟩ := mem_biUnion.mp hA
        exact (mem_powersetCard.mp hAK).2
      have hB2 : B.card = 2 := by
        obtain ⟨_, _, hBK⟩ := mem_biUnion.mp hB
        exact (mem_powersetCard.mp hBK).2
      have hc := weight_le_four_collision h (by omega) (by omega) hne heq
      omega
    have hI₄_card : I₄.card = (quadsInj U).card := by
      refine card_image_of_injOn fun A hA B hB heq => ?_
      by_contra hne
      obtain ⟨hAQ, x, hxA, hhit⟩ := mem_filter.mp hA
      obtain ⟨hBQ, _⟩ := mem_filter.mp hB
      have hc := weight_le_four_collision h (quads_card_eq_four hAQ).le
        (quads_card_eq_four hBQ).le hne heq
      have h1 := hc.2.2.2.1 x (mem_union_left B hxA)
      rw [hit_union_disjoint hc.2.2.1] at h1
      have hnn := hit_nonneg (G := G) B x
      omega
    have hIrem_card : Qrem.card ≤ 4 * Irem.card := by
      have hfib : Qrem.card = ∑ w ∈ Irem, (Qrem.filter fun S => f S = w).card := by
        rw [← card_biUnion]
        · congr 1
          ext S
          simp only [mem_biUnion, mem_filter, Irem, mem_image]
          exact ⟨fun hS => ⟨f S, ⟨S, hS, rfl⟩, hS, rfl⟩, fun ⟨_, _, hS, _⟩ => hS⟩
        · intro w₁ _ w₂ _ hne
          change Disjoint _ _
          rw [disjoint_left]
          intro S h1 h2
          exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hfib]
      calc ∑ w ∈ Irem, (Qrem.filter fun S => f S = w).card
          ≤ ∑ _w ∈ Irem, 4 := by
            refine sum_le_sum fun w _ => fiber_card_le_four h _ (fun S hS =>
              quads_card_eq_four (mem_sdiff.mp (mem_filter.mp hS).1).1) w
              (fun S hS => (mem_filter.mp hS).2)
        _ = 4 * Irem.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hd02 : Disjoint I₀ I₂ := by
      rw [disjoint_left]
      intro w hw0 hw2
      rw [mem_singleton.mp hw0] at hw2
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hw2
      have hA2 : A.card = 2 := by
        obtain ⟨_, _, hAK⟩ := mem_biUnion.mp hA
        exact (mem_powersetCard.mp hAK).2
      have hc := weight_le_four_collision h (by omega : A.card ≤ 4) (by simp) (by
        intro he; rw [he] at hA2; simp at hA2) (hfa.trans hf_empty.symm)
      omega
    have hd04 : Disjoint I₀ I₄ := by
      rw [disjoint_left]
      intro w hw0 hw4
      rw [mem_singleton.mp hw0] at hw4
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hw4
      have hA4 : A.card = 4 := quads_card_eq_four (mem_filter.mp hA).1
      have hc := weight_le_four_collision h (by omega : A.card ≤ 4) (by simp) (by
        intro he; rw [he] at hA4; simp at hA4) (hfa.trans hf_empty.symm)
      simp at hc
    have hd0r : Disjoint I₀ Irem := by
      rw [disjoint_left]
      intro w hw0 hwr
      rw [mem_singleton.mp hw0] at hwr
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hwr
      have hA4 : A.card = 4 := quads_card_eq_four (mem_sdiff.mp hA).1
      have hc := weight_le_four_collision h (by omega : A.card ≤ 4) (by simp) (by
        intro he; rw [he] at hA4; simp at hA4) (hfa.trans hf_empty.symm)
      simp at hc
    have hd24 : Disjoint I₂ I₄ := by
      rw [disjoint_left]
      intro w hw2 hw4
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hw2
      obtain ⟨B, hB, hfb⟩ := mem_image.mp hw4
      have hA2 : A.card = 2 := by
        obtain ⟨_, _, hAK⟩ := mem_biUnion.mp hA
        exact (mem_powersetCard.mp hAK).2
      have hB4 : B.card = 4 := quads_card_eq_four (mem_filter.mp hB).1
      have hne : A ≠ B := fun e => by rw [e] at hA2; omega
      have hc := weight_le_four_collision h (by omega) (by omega) hne (hfa.trans hfb.symm)
      omega
    have hd2r : Disjoint I₂ Irem := by
      rw [disjoint_left]
      intro w hw2 hwr
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hw2
      obtain ⟨B, hB, hfb⟩ := mem_image.mp hwr
      have hA2 : A.card = 2 := by
        obtain ⟨_, _, hAK⟩ := mem_biUnion.mp hA
        exact (mem_powersetCard.mp hAK).2
      have hB4 : B.card = 4 := quads_card_eq_four (mem_sdiff.mp hB).1
      have hne : A ≠ B := fun e => by rw [e] at hA2; omega
      have hc := weight_le_four_collision h (by omega) (by omega) hne (hfa.trans hfb.symm)
      omega
    have hd4r : Disjoint I₄ Irem := by
      rw [disjoint_left]
      intro w hw4 hwr
      obtain ⟨A, hA, hfa⟩ := mem_image.mp hw4
      obtain ⟨B, hB, hfb⟩ := mem_image.mp hwr
      obtain ⟨hAQ, x, hxA, hhit⟩ := mem_filter.mp hA
      obtain ⟨hBQ, hBnot⟩ := mem_sdiff.mp hB
      have hne : A ≠ B := fun e => hBnot (e ▸ hA)
      have hc := weight_le_four_collision h (quads_card_eq_four hAQ).le
        (quads_card_eq_four hBQ).le hne (hfa.trans hfb.symm)
      have h1 := hc.2.2.2.1 x (mem_union_left B hxA)
      rw [hit_union_disjoint hc.2.2.1] at h1
      have hnn := hit_nonneg (G := G) B x
      omega
    let Iall : Finset (V → ZMod 2) := ((I₀ ∪ I₂) ∪ I₄) ∪ Irem
    have hIall_card : Iall.card = 1 + (pairsIn U).card + (quadsInj U).card + Irem.card := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd0r, hd2r⟩, hd4r⟩),
        card_union_of_disjoint (disjoint_union_left.mpr ⟨hd04, hd24⟩),
        card_union_of_disjoint hd02, card_singleton, hI₂_card, hI₄_card]
    have hIall_sub : ∀ w ∈ Iall, w ∈ W := by
      intro w hw
      rcases mem_union.mp hw with h123 | hr
      · rcases mem_union.mp h123 with h12 | h4
        · rcases mem_union.mp h12 with h0 | h2
          · rw [mem_singleton.mp h0]; exact W.zero_mem
          · obtain ⟨A, hA, rfl⟩ := mem_image.mp h2
            exact c.transferBlock_pairs_mem h U orient hA
        · obtain ⟨A, hA, rfl⟩ := mem_image.mp h4
          exact c.transferBlock_quads_mem h U orient (mem_filter.mp hA).1
      · obtain ⟨A, hA, rfl⟩ := mem_image.mp hr
        exact c.transferBlock_quads_mem h U orient (mem_sdiff.mp hA).1
    have hcard_le : Iall.card ≤ Fintype.card W := by
      let emb : Iall → W := fun w => ⟨w.val, hIall_sub w.val w.property⟩
      have hinj : Function.Injective emb := fun a b e =>
        Subtype.ext (congrArg (fun x : W => x.val) e)
      have hle := Fintype.card_le_of_injective emb hinj
      rwa [Fintype.card_coe] at hle
    have hQrem_eq : Qrem.card + (quadsInj U).card = (quads U).card := by
      exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have h4 : 8192 < 4 * Fintype.card W := by
      have hb := primal_count_bound_twelve h U hU (by omega)
      omega
    have hgt : 2048 < Fintype.card W := by omega
    have hpow : Fintype.card W = 2 ^ Y₂.rank := by
      have e := (Module.finBasis (ZMod 2) W).equivFun.toEquiv
      rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        Matrix.finrank_range_mulVecLin]
    rw [hpow] at hgt
    change 12 ≤ Y₂.rank
    by_contra hlt
    have hle11 : Y₂.rank ≤ 11 := by omega
    have hle2 : 2 ^ Y₂.rank ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hle11
    omega

theorem Corners.transfer_binary_rank (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (hU : 27 ≤ U.card) (orient : Face G → Finset (Face G)) :
    12 ≤ ((c.transferBlock U orient).map binaryCast).rank := by
  obtain ⟨U', hU'sub, hU'card⟩ := exists_subset_card_eq hU
  have h12 := c.transfer_binary_rank_of_card_eq h U' hU'card orient
  let incl : U' × Fin 2 → U × Fin 2 := fun p => (⟨p.1.val, hU'sub p.1.property⟩, p.2)
  have hsub : ((c.transferBlock U orient).map binaryCast).submatrix id incl =
      (c.transferBlock U' orient).map binaryCast := rfl
  exact h12.trans (hsub ▸ Matrix.rank_submatrix_le _ id incl)

theorem Corners.transfer_rational_rank (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (hU : 27 ≤ U.card) (orient : Face G → Finset (Face G)) :
    12 ≤ ((c.transferBlock U orient).map (Int.castRingHom ℚ)).rank :=
  (c.transfer_binary_rank h U hU orient).trans (rank_zmod_le_rank_rat (p := 2) _)

theorem Corners.crossing_range_eq (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (orient : Face G → Finset (Face G)) :
    LinearMap.range ((c.crossingBlock U orient).map (Int.castRingHom ℚ)).mulVecLin =
      LinearMap.range ((c.transferBlock U orient).map (Int.castRingHom ℚ)).mulVecLin := by
  let YQ := (c.transferBlock U orient).map (Int.castRingHom ℚ)
  let CQ := (c.crossingBlock U orient).map (Int.castRingHom ℚ)
  let Dinv : Matrix (U × Fin 2) (U × Fin 2) ℚ :=
    Matrix.diagonal fun p => (77 : ℚ) / (c.turn (orient p.1.val) p.1.val : ℚ)
  have hmul : YQ = CQ * Dinv := by
    ext i p
    simp only [CQ, YQ, Dinv, Matrix.mul_diagonal, Matrix.map_apply, crossingBlock, transferBlock,
      Matrix.of_apply, eq_intCast]
    have ha := congrFun (congrFun (c.hinge_action h (orient p.1.val) p.1.val) i) p.2
    simp only [Matrix.smul_apply, smul_eq_mul] at ha
    have haQ : (77 : ℚ) * ((c.crossing (orient p.1.val) p.1.val *
        c.response (orient p.1.val) p.1.val) i p.2 : ℚ) =
        (c.turn (orient p.1.val) p.1.val : ℚ) * (c.transfer (orient p.1.val) p.1.val i p.2 : ℚ) := by
      exact_mod_cast ha
    have hne : (c.turn (orient p.1.val) p.1.val : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (odd_nonzero (c.odd_pivot h (orient p.1.val) p.1.val))
    field_simp
    linarith
  have hd : Function.Surjective Dinv.mulVecLin := by
    intro w
    refine ⟨fun p => ((c.turn (orient p.1.val) p.1.val : ℚ) / 77) * w p, ?_⟩
    funext p
    have hne : (c.turn (orient p.1.val) p.1.val : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (odd_nonzero (c.odd_pivot h (orient p.1.val) p.1.val))
    rw [mulVecLin_apply, mulVec_diagonal]
    field_simp
  change LinearMap.range CQ.mulVecLin = LinearMap.range YQ.mulVecLin
  rw [hmul, mulVecLin_mul,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hd)]

theorem Corners.crossing_rational_rank (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (U : Finset (Face G)) (hU : 27 ≤ U.card) (orient : Face G → Finset (Face G)) :
    12 ≤ ((c.crossingBlock U orient).map (Int.castRingHom ℚ)).rank := by
  rw [← finrank_range_mulVecLin, c.crossing_range_eq h, finrank_range_mulVecLin]
  exact c.transfer_rational_rank h U hU orient

end RankLower

end Conway99.Transport
