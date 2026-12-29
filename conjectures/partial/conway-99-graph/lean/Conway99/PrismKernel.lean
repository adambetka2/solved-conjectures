module

public import Conway99.RankDeficit
public import Conway99.PartnerGeometry

@[expose] public section
set_option autoImplicit false

namespace Conway99.PrismRank

open Finset Rigidity Diagonal Matrix

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def partnerVec (L : Lines G) (c : Partners L → ZMod 7) : V → ZMod 7 :=
  (partnerIncidence L)ᵀ *ᵥ c

lemma partnerVec_apply (L : Lines G) (c : Partners L → ZMod 7) (v : V) :
    partnerVec L c v = ∑ P : Partners L, if v ∈ P.val.val then c P else 0 := by
  simp only [partnerVec, mulVec, dotProduct, transpose_apply, partnerIncidence, submatrix_apply,
    incidence, of_apply, id_eq, ite_mul, one_mul, zero_mul]

lemma partnerVec_sum (L : Lines G) (c : Partners L → ZMod 7) :
    ∑ v : V, partnerVec L c v = 3 * ∑ P : Partners L, c P := by
  simp_rw [partnerVec_apply]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  rw [← sum_filter, show univ.filter (fun v => v ∈ P.val.val) = P.val.val by ext; simp,
    sum_const, (triangle P.val).card_eq, nsmul_eq_mul]
  norm_num

lemma partnerVec_at_partner (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (c : Partners L → ZMod 7) {P : Partners L} {y : V} (hy : y ∈ P.val.val) :
    partnerVec L c y = c P := by
  rw [partnerVec_apply, sum_eq_single P]
  · simp [hy]
  · intro Q _ hQP
    have hny : y ∉ Q.val.val := fun hm => disjoint_left.mp (partners_pairwise_disjoint h hQP) hm hy
    simp [hny]
  · simp

lemma partnerVec_outside {L : Lines G} (c : Partners L → ZMod 7)
    {v : V} (hv : v ∉ partnerUnion L univ) :
    partnerVec L c v = 0 := by
  rw [partnerVec_apply]
  refine sum_eq_zero fun P _ => ?_
  have hnv : v ∉ P.val.val := fun hm => hv (mem_partnerUnion.mpr ⟨P, mem_univ P, hm⟩)
  simp [hnv]

lemma seidel_partnerVec_apply (L : Lines G) (c : Partners L → ZMod 7) (v : V) :
    (seidel G *ᵥ partnerVec L c) v =
      partnerVec L c v + 2 * (∑ P : Partners L, (hit G P.val.val v : ZMod 7) * c P) -
        3 * ∑ P : Partners L, c P := by
  have hadj : ∑ u : V, (edge G v u : ZMod 7) * partnerVec L c u =
      ∑ P : Partners L, (hit G P.val.val v : ZMod 7) * c P := by
    simp_rw [partnerVec_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    simp_rw [mul_ite, mul_zero, ← sum_filter,
      show univ.filter (fun u => u ∈ P.val.val) = P.val.val by ext; simp]
    rw [← sum_mul, hit, Int.cast_sum]
  simp only [mulVec, dotProduct, seidel, of_apply, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    mul_assoc]
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ v), ← mul_sum, hadj,
    partnerVec_sum]

theorem seidel_partnerVec_root (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (c : Partners L → ZMod 7) {x : V} (hx : x ∈ L.val) :
    (seidel G *ᵥ partnerVec L c) x = -(∑ P : Partners L, c P) := by
  have hxU : x ∉ partnerUnion L univ :=
    disjoint_left.mp (disjoint_root_partnerUnion h L univ) hx
  rw [seidel_partnerVec_apply, partnerVec_outside c hxU]
  have h1 : ∑ P : Partners L, (hit G P.val.val x : ZMod 7) * c P = ∑ P : Partners L, c P := by
    refine sum_congr rfl fun P _ => ?_
    rw [root_hit_partner h P hx]
    simp
  rw [h1]
  ring

theorem seidel_partnerVec_partner_matched (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (c : Partners L → ZMod 7) {P Q : Partners L} (hne : P ≠ Q) {x y w : V}
    (hx : x ∈ L.val) (hy : y ∈ P.val.val) (xy : G.Adj x y)
    (xw : G.Adj x w) (yw : G.Adj y w) (hw : w ∈ Q.val.val) :
    (seidel G *ᵥ partnerVec L c) y = 5 * c P + 2 * c Q - 3 * ∑ R : Partners L, c R := by
  rw [seidel_partnerVec_apply, partnerVec_at_partner h c hy, ← add_sum_erase _ _ (mem_univ P),
    inside P.val hy]
  have hrest : ∑ R ∈ univ.erase P, (hit G R.val.val y : ZMod 7) * c R = c Q := by
    rw [sum_eq_single Q]
    · rw [partner_hit_other h hne hx hy xy xw yw, ite_eq_left hw]
      simp
    · intro R hR hRQ
      have hPR : P ≠ R := (mem_erase.mp hR).1.symm
      rw [partner_hit_other h hPR hx hy xy xw yw]
      have hnw : w ∉ R.val.val :=
        fun hm => disjoint_left.mp (partners_pairwise_disjoint h hRQ) hm hw
      simp [hnw]
    · intro hno
      exact (hno (mem_erase.mpr ⟨hne.symm, mem_univ Q⟩)).elim
  rw [hrest]
  push_cast
  ring

theorem seidel_partnerVec_partner_unmatched (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (c : Partners L → ZMod 7) {P : Partners L} {x y w : V}
    (hx : x ∈ L.val) (hy : y ∈ P.val.val) (xy : G.Adj x y)
    (xw : G.Adj x w) (yw : G.Adj y w) (hw : w ∉ partnerUnion L univ) :
    (seidel G *ᵥ partnerVec L c) y = 5 * c P - 3 * ∑ R : Partners L, c R := by
  rw [seidel_partnerVec_apply, partnerVec_at_partner h c hy, ← add_sum_erase _ _ (mem_univ P),
    inside P.val hy]
  have hrest : ∑ R ∈ univ.erase P, (hit G R.val.val y : ZMod 7) * c R = 0 := by
    refine sum_eq_zero fun R hR => ?_
    have hPR : P ≠ R := (mem_erase.mp hR).1.symm
    rw [partner_hit_other h hPR hx hy xy xw yw]
    have hnw : w ∉ R.val.val := fun hm => hw (mem_partnerUnion.mpr ⟨R, mem_univ R, hm⟩)
    simp [hnw]
  rw [hrest]
  push_cast
  ring

theorem seidel_partnerVec_outside {L : Lines G} (c : Partners L → ZMod 7)
    {v : V} (hv : v ∉ partnerUnion L univ) :
    (seidel G *ᵥ partnerVec L c) v =
      2 * (∑ P : Partners L, (hit G P.val.val v : ZMod 7) * c P) - 3 * ∑ P : Partners L, c P := by
  rw [seidel_partnerVec_apply, partnerVec_outside c hv, zero_add]

theorem seidel_partnerVec_near_outside (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (c : Partners L → ZMod 7) {x v w : V} (hx : x ∈ L.val) (hvL : v ∉ L.val)
    (hvU : v ∉ partnerUnion L univ) (xv : G.Adj x v) (xw : G.Adj x w) (vw : G.Adj v w) :
    (seidel G *ᵥ partnerVec L c) v = 2 * partnerVec L c w - 3 * ∑ P : Partners L, c P := by
  rw [seidel_partnerVec_outside c hvU, partnerVec_apply]
  congr 2
  refine sum_congr rfl fun P _ => ?_
  rw [non_partner_neighbor_mate h hx hvL hvU xv xw vw P]
  by_cases hw : w ∈ P.val.val <;> simp [hw]

lemma const_of_adj {L : Lines G} {c : Partners L → ZMod 7}
    (hadj : ∀ P Q : Partners L, (partnerGraph L).Adj P Q → c P = c Q)
    {P Q : Partners L} (hr : (partnerGraph L).Reachable P Q) : c P = c Q := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons hstep _ ih => exact (hadj _ _ hstep).trans ih

theorem mem_partnerKernel_iff (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (c : Partners L → ZMod 7) :
    c ∈ partnerKernel L ↔
      (∑ P : Partners L, c P = 0) ∧
      (∀ P Q : Partners L, (partnerGraph L).Adj P Q → c P = c Q) ∧
      (∀ P : Partners L, ¬ saturated L P → c P = 0) := by
  rw [mem_partnerKernel_iff_seidel h L]
  constructor
  · intro h0
    have hsum : ∑ P : Partners L, c P = 0 := by
      obtain ⟨x, hxL⟩ := card_pos.mp (show 0 < L.val.card by rw [(triangle L).card_eq]; omega)
      have hx := congrFun h0 x
      rw [Pi.zero_apply, show (partnerIncidence L)ᵀ *ᵥ c = partnerVec L c from rfl,
        seidel_partnerVec_root h c hxL] at hx
      exact neg_eq_zero.mp hx
    refine ⟨hsum, ?_, ?_⟩
    · intro P Q hPQ
      obtain ⟨hne, y, hyP, z, hzQ, yz⟩ := (partnerGraph_adj_iff L P Q).mp hPQ
      obtain ⟨x, hxL, xy, _⟩ := partner_exists_root_neighbor h P hyP
      obtain ⟨w, xw, yw⟩ := Diagonal.triangle h xy
      have hzw := (partner_vertex_unique_outside_neighbor h hne hxL hyP xy xw yw hzQ).mp yz
      have hy := congrFun h0 y
      rw [Pi.zero_apply, show (partnerIncidence L)ᵀ *ᵥ c = partnerVec L c from rfl,
        seidel_partnerVec_partner_matched h c hne hxL hyP xy xw yw (hzw ▸ hzQ), hsum] at hy
      have h7 : (7 : ZMod 7) = 0 := by decide
      have h2 : (2 : ZMod 7) * (c Q - c P) = 0 := by
        linear_combination hy - c P * h7
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by decide))).symm
    · intro P hunsat
      rw [saturated_iff_mate_in_union h P] at hunsat
      push Not at hunsat
      obtain ⟨x, hxL, y, hyP, xy, w, xw, yw, hw⟩ := hunsat
      have hy := congrFun h0 y
      rw [Pi.zero_apply, show (partnerIncidence L)ᵀ *ᵥ c = partnerVec L c from rfl,
        seidel_partnerVec_partner_unmatched h c hxL hyP xy xw yw hw, hsum] at hy
      have h5 : (5 : ZMod 7) * c P = 0 := by linear_combination hy
      exact (mul_eq_zero.mp h5).resolve_left (by decide)
  · rintro ⟨hsum, hadj, hunsat⟩
    let α : (partnerGraph L).ConnectedComponent → ZMod 7 := fun C =>
      c (Classical.choose (compSet_nonempty L C))
    have hconst : ∀ C : (partnerGraph L).ConnectedComponent, ∀ P ∈ compSet L C, c P = α C := by
      intro C P hP
      have hrep := Classical.choose_spec (compSet_nonempty L C)
      have hreach : (partnerGraph L).Reachable P (Classical.choose (compSet_nonempty L C)) :=
        SimpleGraph.ConnectedComponent.eq.mp ((mem_compSet.mp hP).trans (mem_compSet.mp hrep).symm)
      exact const_of_adj hadj hreach
    have hzero_open : ∀ C : (partnerGraph L).ConnectedComponent, ¬ IsClosedComp L C → α C = 0 := by
      intro C hopen
      unfold IsClosedComp at hopen
      push Not at hopen
      obtain ⟨P, hPC, hPu⟩ := hopen
      rw [← hconst C P hPC]
      exact hunsat P hPu
    have hdecomp : (partnerIncidence L)ᵀ *ᵥ c =
        ∑ C ∈ closedComps L, α C •
          (fun v => if v ∈ partnerUnion L (compSet L C) then (1 : ZMod 7) else 0) := by
      funext v
      rw [show ((partnerIncidence L)ᵀ *ᵥ c) v = partnerVec L c v from rfl, partnerVec_apply,
        Finset.sum_apply]
      have hpart := (sum_fiberwise_of_maps_to (s := (univ : Finset (Partners L)))
        (t := partnerComps L) (g := (partnerGraph L).connectedComponentMk)
        (fun P _ => mem_partnerComps L _)
        (fun P => if v ∈ P.val.val then c P else 0)).symm
      rw [hpart]
      have hfilt : ∑ C ∈ partnerComps L,
            ∑ P ∈ univ with (partnerGraph L).connectedComponentMk P = C,
              (if v ∈ P.val.val then c P else 0) =
          ∑ C ∈ closedComps L,
            ∑ P ∈ compSet L C, (if v ∈ P.val.val then c P else 0) := by
        rw [closedComps, sum_filter]
        refine sum_congr rfl fun C _ => ?_
        by_cases hC : IsClosedComp L C
        · simp [hC, compSet]
        · rw [ite_eq_right hC]
          refine sum_eq_zero fun P hP => ?_
          rw [hconst C P (by simpa [compSet] using hP), hzero_open C hC]
          simp
      rw [hfilt]
      refine sum_congr rfl fun C _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hv : v ∈ partnerUnion L (compSet L C)
      · obtain ⟨P₀, hP₀C, hvP₀⟩ := mem_partnerUnion.mp hv
        rw [ite_eq_left hv, mul_one, sum_eq_single P₀]
        · rw [ite_eq_left hvP₀, hconst C P₀ hP₀C]
        · intro P _ hPP₀
          have hnv : v ∉ P.val.val :=
            fun hm => disjoint_left.mp (partners_pairwise_disjoint h hPP₀) hm hvP₀
          simp [hnv]
        · intro hno; exact (hno hP₀C).elim
      · rw [ite_eq_right hv, mul_zero]
        refine sum_eq_zero fun P hP => ?_
        have hnv : v ∉ P.val.val := fun hm => hv (mem_partnerUnion.mpr ⟨P, hP, hm⟩)
        simp [hnv]
    have hsum_alpha : ∑ C ∈ closedComps L, ((compSet L C).card : ZMod 7) * α C = 0 := by
      have hpart := (sum_fiberwise_of_maps_to (s := (univ : Finset (Partners L)))
        (t := partnerComps L) (g := (partnerGraph L).connectedComponentMk)
        (fun P _ => mem_partnerComps L _) c).symm
      rw [hpart] at hsum
      rw [← hsum, closedComps, sum_filter]
      refine sum_congr rfl fun C _ => ?_
      by_cases hC : IsClosedComp L C
      · rw [ite_eq_left hC]
        have heq : ∑ P ∈ compSet L C, c P = ((compSet L C).card : ZMod 7) * α C := by
          rw [sum_congr rfl fun P hP => hconst C P hP, sum_const, nsmul_eq_mul]
        simpa [compSet] using heq.symm
      · rw [ite_eq_right hC]
        symm
        refine sum_eq_zero fun P hP => ?_
        rw [hconst C P (by simpa [compSet] using hP), hzero_open C hC]
    rw [hdecomp, mulVec_sum]
    have hterms : ∀ C ∈ closedComps L,
        seidel G *ᵥ (α C • fun v => if v ∈ partnerUnion L (compSet L C) then (1 : ZMod 7) else 0) =
          (3 * (((compSet L C).card : ZMod 7) * α C)) •
            (seidel G *ᵥ fun u => if u ∈ L.val then (1 : ZMod 7) else 0) := by
      intro C hC
      rw [mulVec_smul, closedComp_seidel_eq h (mem_closedComps.mp hC), smul_smul]
      congr 1
      ring
    rw [sum_congr rfl hterms, ← sum_smul, ← mul_sum, hsum_alpha, mul_zero, zero_smul]

lemma closedComp_card_ne_zero_mod7 (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    {C : (partnerGraph L).ConnectedComponent} (hC : C ∈ closedComps L) :
    ((compSet L C).card : ZMod 7) ≠ 0 := by
  have hcl := mem_closedComps.mp hC
  obtain ⟨k, hk⟩ := closedComp_even_card h hcl
  have hlo := closedComp_two_le_card h hcl
  have hhi : (compSet L C).card ≤ 12 :=
    (card_le_univ _).trans (card_partners_le_twelve h L)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

lemma closedComps_total_card_ne_zero_mod7 (h : G.IsSRGWith 99 14 1 2) {L : Lines G}
    (hne : (closedComps L).Nonempty) :
    ((∑ C ∈ closedComps L, (compSet L C).card : ℕ) : ZMod 7) ≠ 0 := by
  have heven : Even (∑ C ∈ closedComps L, (compSet L C).card) :=
    Finset.even_sum _ fun C hC => closedComp_even_card h (mem_closedComps.mp hC)
  obtain ⟨k, hk⟩ := heven
  obtain ⟨C₀, hC₀⟩ := hne
  have hlo : 2 ≤ ∑ C ∈ closedComps L, (compSet L C).card :=
    (closedComp_two_le_card h (mem_closedComps.mp hC₀)).trans
      (single_le_sum (f := fun C => (compSet L C).card) (fun _ _ => Nat.zero_le _) hC₀)
  have hhi : ∑ C ∈ closedComps L, (compSet L C).card ≤ 12 := by
    have hdisj : Set.PairwiseDisjoint (closedComps L : Set _) (compSet L) := by
      intro C₁ _ C₂ _ h12
      exact compSet_disjoint L h12
    rw [← card_biUnion hdisj]
    exact (card_le_univ _).trans (card_partners_le_twelve h L)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  omega

noncomputable def compEmbed (L : Lines G) :
    (↥(closedComps L) → ZMod 7) →ₗ[ZMod 7] (Partners L → ZMod 7) where
  toFun α P :=
    if h : (partnerGraph L).connectedComponentMk P ∈ closedComps L then
      α ⟨(partnerGraph L).connectedComponentMk P, h⟩
    else 0
  map_add' α β := by
    funext P
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a α := by
    funext P
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

noncomputable def compWeight (L : Lines G) :
    (↥(closedComps L) → ZMod 7) →ₗ[ZMod 7] ZMod 7 where
  toFun α := ∑ C : ↥(closedComps L), ((compSet L C.val).card : ZMod 7) * α C
  map_add' α β := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a α := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    refine sum_congr rfl fun C _ => by ring

lemma sum_compEmbed (L : Lines G) (α : ↥(closedComps L) → ZMod 7) :
    ∑ P : Partners L, compEmbed L α P = compWeight L α := by
  have hpart := (sum_fiberwise_of_maps_to (s := (univ : Finset (Partners L)))
    (t := partnerComps L) (g := (partnerGraph L).connectedComponentMk)
    (fun P _ => mem_partnerComps L _) (compEmbed L α)).symm
  rw [hpart]
  have hw : compWeight L α =
      ∑ C ∈ closedComps L,
        if hC : C ∈ closedComps L then ((compSet L C).card : ZMod 7) * α ⟨C, hC⟩ else 0 := by
    rw [compWeight, LinearMap.coe_mk, AddHom.coe_mk, ← sum_coe_sort (closedComps L)]
    refine sum_congr rfl fun C _ => by simp [C.property]
  have hw2 : ∑ C ∈ closedComps L,
        (if hC : C ∈ closedComps L then ((compSet L C).card : ZMod 7) * α ⟨C, hC⟩ else 0) =
      ∑ C ∈ partnerComps L,
        if IsClosedComp L C then
          (if hC : C ∈ closedComps L then ((compSet L C).card : ZMod 7) * α ⟨C, hC⟩ else 0)
        else 0 := by
    rw [← sum_filter]
    rfl
  rw [hw, hw2]
  refine sum_congr rfl fun C _ => ?_
  by_cases hC : IsClosedComp L C
  · have hCm : C ∈ closedComps L := mem_closedComps.mpr hC
    rw [ite_eq_left hC, dite_eq_left hCm]
    have heq : ∀ P ∈ univ.filter (fun P => (partnerGraph L).connectedComponentMk P = C),
        compEmbed L α P = α ⟨C, hCm⟩ := by
      intro P hP
      have hm : (partnerGraph L).connectedComponentMk P = C := (mem_filter.mp hP).2
      simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, hm, hCm, ↓reduceDIte]
    rw [sum_congr rfl heq, sum_const, nsmul_eq_mul]
    rfl
  · rw [ite_eq_right hC]
    refine sum_eq_zero fun P hP => ?_
    have hm : (partnerGraph L).connectedComponentMk P = C := (mem_filter.mp hP).2
    have hCm : C ∉ closedComps L := fun hc => hC (mem_closedComps.mp hc)
    simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, hm, hCm, ↓reduceDIte]

lemma dotProduct_compEmbed (L : Lines G) (α β : ↥(closedComps L) → ZMod 7) :
    dotProduct (compEmbed L α) (compEmbed L β) =
      ∑ C : ↥(closedComps L), ((compSet L C.val).card : ZMod 7) * α C * β C := by
  have hmul : (fun P : Partners L => compEmbed L α P * compEmbed L β P) =
      compEmbed L (fun C => α C * β C) := by
    funext P
    simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  change ∑ P : Partners L, compEmbed L α P * compEmbed L β P = _
  rw [show (∑ P : Partners L, compEmbed L α P * compEmbed L β P) =
    ∑ P : Partners L, compEmbed L (fun C => α C * β C) P from congrArg (Finset.sum univ) hmul,
    sum_compEmbed]
  simp only [compWeight, LinearMap.coe_mk, AddHom.coe_mk]
  refine sum_congr rfl fun C _ => by ring

lemma compEmbed_injective (L : Lines G) : Function.Injective (compEmbed L) := by
  intro α β hαβ
  funext C
  obtain ⟨P, hPC⟩ := compSet_nonempty L C.val
  have hP := congrFun hαβ P
  have hm : (partnerGraph L).connectedComponentMk P = C.val := mem_compSet.mp hPC
  simpa only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, hm, C.property, ↓reduceDIte] using hP

lemma compEmbed_mem_partnerKernel (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    {α : ↥(closedComps L) → ZMod 7} (hα : α ∈ LinearMap.ker (compWeight L)) :
    compEmbed L α ∈ partnerKernel L := by
  rw [mem_partnerKernel_iff h L]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_compEmbed]
    exact hα
  · intro P Q hPQ
    have hm : (partnerGraph L).connectedComponentMk P = (partnerGraph L).connectedComponentMk Q :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hPQ
    simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, hm]
  · intro P hPu
    have hnot : (partnerGraph L).connectedComponentMk P ∉ closedComps L := by
      rw [mem_closedComps]
      intro hcl
      exact hPu (hcl P (mem_compSet.mpr rfl))
    simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, hnot, ↓reduceDIte]

lemma exists_compEmbed_of_mem_partnerKernel (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    {c : Partners L → ZMod 7} (hc : c ∈ partnerKernel L) :
    ∃ α ∈ LinearMap.ker (compWeight L), compEmbed L α = c := by
  obtain ⟨hsum, hadj, hunsat⟩ := (mem_partnerKernel_iff h L c).mp hc
  let α : ↥(closedComps L) → ZMod 7 := fun C => c (Classical.choose (compSet_nonempty L C.val))
  have heq : compEmbed L α = c := by
    funext P
    simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hC
    · have hrep := Classical.choose_spec (compSet_nonempty L ((partnerGraph L).connectedComponentMk P))
      have hr : (partnerGraph L).Reachable
          (Classical.choose (compSet_nonempty L ((partnerGraph L).connectedComponentMk P))) P :=
        SimpleGraph.ConnectedComponent.eq.mp (mem_compSet.mp hrep)
      exact const_of_adj hadj hr
    · rw [mem_closedComps] at hC
      unfold IsClosedComp at hC
      push Not at hC
      obtain ⟨Q, hQ, hQu⟩ := hC
      have hr : (partnerGraph L).Reachable P Q :=
        SimpleGraph.ConnectedComponent.eq.mp (mem_compSet.mp hQ).symm
      rw [const_of_adj hadj hr, hunsat Q hQu]
  refine ⟨α, ?_, heq⟩
  rw [LinearMap.mem_ker, ← sum_compEmbed, heq, hsum]

theorem mem_partnerKernel_iff_components (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (c : Partners L → ZMod 7) :
    c ∈ partnerKernel L ↔
      ∃ α : (partnerGraph L).ConnectedComponent → ZMod 7,
        (∀ C, ¬ IsClosedComp L C → α C = 0) ∧
        (∑ C ∈ closedComps L, ((compSet L C).card : ZMod 7) * α C = 0) ∧
        ∀ P : Partners L, c P = α ((partnerGraph L).connectedComponentMk P) := by
  constructor
  · intro hc
    obtain ⟨β, hβker, rfl⟩ := exists_compEmbed_of_mem_partnerKernel h L hc
    refine ⟨fun C => if hC : C ∈ closedComps L then β ⟨C, hC⟩ else 0, ?_, ?_, ?_⟩
    · intro C hopen
      have hnot : C ∉ closedComps L := fun hm => hopen (mem_closedComps.mp hm)
      simp [hnot]
    · have h0 : compWeight L β = 0 := hβker
      rw [compWeight, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [← sum_coe_sort (closedComps L), ← h0]
      refine sum_congr rfl fun C _ => ?_
      simp [C.property]
    · intro P
      simp [compEmbed]
  · rintro ⟨α, hopen, hsum, hc⟩
    let β : ↥(closedComps L) → ZMod 7 := fun C => α C.val
    have hβker : β ∈ LinearMap.ker (compWeight L) := by
      rw [LinearMap.mem_ker, compWeight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sum_coe_sort (closedComps L)] at hsum
      exact hsum
    have heq : compEmbed L β = c := by
      funext P
      rw [hc P]
      simp only [compEmbed, LinearMap.coe_mk, AddHom.coe_mk, β]
      split_ifs with hC
      · rfl
      · exact (hopen _ fun hcl => hC (mem_closedComps.mpr hcl)).symm
    rw [← heq]
    exact compEmbed_mem_partnerKernel h L hβker

theorem finrank_partnerKernel (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Module.finrank (ZMod 7) (partnerKernel L) = (closedComps L).card - 1 := by
  let f : LinearMap.ker (compWeight L) →ₗ[ZMod 7] partnerKernel L :=
    { toFun := fun α => ⟨compEmbed L α.val, compEmbed_mem_partnerKernel h L α.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add (compEmbed L) _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul (compEmbed L) _ _) }
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro α β hαβ
      exact Subtype.ext (compEmbed_injective L (congrArg Subtype.val hαβ))
    · intro ⟨c, hc⟩
      obtain ⟨α, hα, hEq⟩ := exists_compEmbed_of_mem_partnerKernel h L hc
      exact ⟨⟨α, hα⟩, Subtype.ext hEq⟩
  have hfin : Module.finrank (ZMod 7) (partnerKernel L) =
      Module.finrank (ZMod 7) (LinearMap.ker (compWeight L)) :=
    (LinearEquiv.ofBijective f hbij).finrank_eq.symm
  rw [hfin]
  by_cases hemp : closedComps L = ∅
  · have hcard0 : (closedComps L).card = 0 := by rw [hemp, card_empty]
    have hzero : Fintype.card ↥(closedComps L) = 0 := by rw [Fintype.card_coe, hcard0]
    have hrn := (compWeight L).finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hzero] at hrn
    omega
  · obtain ⟨C₀, hC₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    have hp0 : ((compSet L C₀).card : ZMod 7) ≠ 0 := closedComp_card_ne_zero_mod7 h hC₀
    have hsurj : Function.Surjective (compWeight L) := by
      intro a
      refine ⟨Pi.single (⟨C₀, hC₀⟩ : ↥(closedComps L)) (a * ((compSet L C₀).card : ZMod 7)⁻¹), ?_⟩
      simp only [compWeight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_eq_single (⟨C₀, hC₀⟩ : ↥(closedComps L))]
      · simp only [Pi.single_eq_same]
        field_simp [hp0]
      · intro C _ hCne
        simp [Pi.single_eq_of_ne hCne]
      · simp
    have hrange : LinearMap.range (compWeight L) = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hrn := (compWeight L).finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at hrn
    omega

theorem partnerKernel_inf_dotOrth_eq_bot (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    partnerKernel L ⊓ dotOrth (partnerKernel L) = ⊥ := by
  rw [eq_bot_iff]
  intro c ⟨hcK, hcO⟩
  rw [Submodule.mem_bot]
  obtain ⟨α, hαker, rfl⟩ := exists_compEmbed_of_mem_partnerKernel h L hcK
  by_cases hemp : closedComps L = ∅
  · have hα0 : α = 0 := by
      funext ⟨C, hC⟩
      exact (hemp ▸ hC |> Finset.notMem_empty C).elim
    rw [hα0, map_zero]
  · obtain ⟨C₀, hC₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
    let p : ↥(closedComps L) → ZMod 7 := fun C => ((compSet L C.val).card : ZMod 7)
    have hp : ∀ C : ↥(closedComps L), p C ≠ 0 := fun C => closedComp_card_ne_zero_mod7 h C.property
    have hconst : ∀ C : ↥(closedComps L), α C = α ⟨C₀, hC₀⟩ := by
      intro C
      by_cases hCC₀ : C = ⟨C₀, hC₀⟩
      · rw [hCC₀]
      · let eC : ↥(closedComps L) → ZMod 7 := Pi.single C (p ⟨C₀, hC₀⟩)
        let eC₀ : ↥(closedComps L) → ZMod 7 := Pi.single (⟨C₀, hC₀⟩ : ↥(closedComps L)) (p C)
        let β : ↥(closedComps L) → ZMod 7 := eC - eC₀
        have hβker : β ∈ LinearMap.ker (compWeight L) := by
          rw [LinearMap.mem_ker]
          simp only [compWeight, LinearMap.coe_mk, AddHom.coe_mk, β, Pi.sub_apply, mul_sub,
            sum_sub_distrib]
          have h1 : ∑ D : ↥(closedComps L), p D * eC D = p C * p ⟨C₀, hC₀⟩ := by
            rw [sum_eq_single C]
            · simp [eC]
            · intro D _ hDC; simp [eC, Pi.single_eq_of_ne hDC]
            · simp
          have h2 : ∑ D : ↥(closedComps L), p D * eC₀ D = p ⟨C₀, hC₀⟩ * p C := by
            rw [sum_eq_single (⟨C₀, hC₀⟩ : ↥(closedComps L))]
            · simp [eC₀]
            · intro D _ hDC₀; simp [eC₀, Pi.single_eq_of_ne hDC₀]
            · simp
          change (∑ D : ↥(closedComps L), p D * eC D) -
            (∑ D : ↥(closedComps L), p D * eC₀ D) = 0
          rw [h1, h2]
          ring
        have hdot := hcO (compEmbed L β) (compEmbed_mem_partnerKernel h L hβker)
        rw [dotProduct_compEmbed] at hdot
        have hd1 : ∑ D : ↥(closedComps L), p D * α D * eC D = p C * α C * p ⟨C₀, hC₀⟩ := by
          rw [sum_eq_single C]
          · simp [eC]
          · intro D _ hDC; simp [eC, Pi.single_eq_of_ne hDC]
          · simp
        have hd2 : ∑ D : ↥(closedComps L), p D * α D * eC₀ D =
            p ⟨C₀, hC₀⟩ * α ⟨C₀, hC₀⟩ * p C := by
          rw [sum_eq_single (⟨C₀, hC₀⟩ : ↥(closedComps L))]
          · simp [eC₀]
          · intro D _ hDC₀; simp [eC₀, Pi.single_eq_of_ne hDC₀]
          · simp
        have hcalc : (∑ D : ↥(closedComps L), p D * α D * β D) =
            p C * p ⟨C₀, hC₀⟩ * (α C - α ⟨C₀, hC₀⟩) := by
          simp only [β, Pi.sub_apply, mul_sub, sum_sub_distrib, hd1, hd2]
          ring
        change ∑ D : ↥(closedComps L), p D * α D * β D = 0 at hdot
        rw [hcalc] at hdot
        have hmul_ne : p C * p ⟨C₀, hC₀⟩ ≠ 0 := mul_ne_zero (hp C) (hp ⟨C₀, hC₀⟩)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left hmul_ne)
    have htot : (∑ C : ↥(closedComps L), p C) * α ⟨C₀, hC₀⟩ = 0 := by
      have h0 : compWeight L α = 0 := hαker
      simp only [compWeight, LinearMap.coe_mk, AddHom.coe_mk] at h0
      rw [sum_mul]
      simpa only [p, hconst] using h0
    have hsum_ne : ∑ C : ↥(closedComps L), p C ≠ 0 := by
      have hne := closedComps_total_card_ne_zero_mod7 h ⟨C₀, hC₀⟩
      rw [Nat.cast_sum, ← sum_coe_sort (closedComps L)] at hne
      exact hne
    have hα0_val : α ⟨C₀, hC₀⟩ = 0 := (mul_eq_zero.mp htot).resolve_left hsum_ne
    have hα0 : α = 0 := by
      funext C
      rw [hconst C, hα0_val]
      rfl
    rw [hα0, map_zero]

theorem finrank_partnerKernel_inf_dotOrth (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Module.finrank (ZMod 7) ↥(partnerKernel L ⊓ dotOrth (partnerKernel L)) = 0 := by
  rw [partnerKernel_inf_dotOrth_eq_bot h L, finrank_bot]

theorem rank_deficit_eq_closedComps (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Fintype.card (Partners L) - (residual L ^ 2).rank = (closedComps L).card - 1 := by
  rw [rank_deficit h L, finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero]

theorem square_rank_eq (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L ^ 2).rank = Fintype.card (Partners L) - ((closedComps L).card - 1) := by
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  omega

theorem full_partner_rank_iff (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    (residual L ^ 2).rank = Fintype.card (Partners L) ↔ (closedComps L).card ≤ 1 := by
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  omega

theorem two_mul_closedComps_le_saturated (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    2 * (closedComps L).card ≤ (saturatedPartners L).card := by
  have hdisj : Set.PairwiseDisjoint (closedComps L : Set _) (compSet L) := fun C₁ _ C₂ _ h12 =>
    compSet_disjoint L h12
  have hsub : (closedComps L).biUnion (compSet L) ⊆ saturatedPartners L := by
    intro P hP
    obtain ⟨C, hC, hPC⟩ := mem_biUnion.mp hP
    exact mem_filter.mpr ⟨mem_univ P, (mem_closedComps.mp hC) P hPC⟩
  have h1 : 2 * (closedComps L).card ≤ ∑ C ∈ closedComps L, (compSet L C).card := by
    have := sum_le_sum (s := closedComps L) fun C hC =>
      closedComp_two_le_card h (mem_closedComps.mp hC)
    simpa [sum_const, smul_eq_mul, mul_comm] using this
  rw [← card_biUnion hdisj] at h1
  exact h1.trans (card_le_card hsub)

lemma card_saturated_add_unsaturated (L : Lines G) :
    (saturatedPartners L).card + (unsaturatedPartners L).card = Fintype.card (Partners L) := by
  unfold saturatedPartners unsaturatedPartners
  rw [card_filter_add_card_filter_not, card_univ]

theorem full_partner_rank_of_saturated_le_three (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hsat : (saturatedPartners L).card ≤ 3) :
    (residual L ^ 2).rank = Fintype.card (Partners L) := by
  rw [full_partner_rank_iff h L]
  have := two_mul_closedComps_le_saturated h L
  omega

theorem full_partner_rank_of_card_le_three (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hd : Fintype.card (Partners L) ≤ 3) :
    (residual L ^ 2).rank = Fintype.card (Partners L) := by
  apply full_partner_rank_of_saturated_le_three h L
  have := card_saturated_add_unsaturated L
  omega

theorem full_partner_rank_of_connected (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hconn : (partnerGraph L).Preconnected) :
    (residual L ^ 2).rank = Fintype.card (Partners L) := by
  rw [full_partner_rank_iff h L, card_le_one]
  intro C₁ _ C₂ _
  obtain ⟨P₁, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨C₁, rfl⟩
  obtain ⟨P₂, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨C₂, rfl⟩
  exact SimpleGraph.ConnectedComponent.sound (hconn P₁ P₂)

theorem rank_deficit_le_five (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Fintype.card (Partners L) - (residual L ^ 2).rank ≤ 5 := by
  rw [rank_deficit_eq_closedComps h L]
  have h1 := two_mul_closedComps_le_saturated h L
  have h2 := card_saturated_add_unsaturated L
  have h3 := card_partners_le_twelve h L
  omega

theorem square_rank_lower_unsaturated (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    Fintype.card (Partners L) + (unsaturatedPartners L).card ≤ 2 * (residual L ^ 2).rank := by
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  have h2 := two_mul_closedComps_le_saturated h L
  have h3 := card_saturated_add_unsaturated L
  omega

theorem square_rank_lower_closed (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hcl : 0 < (closedComps L).card) :
    Fintype.card (Partners L) + (unsaturatedPartners L).card + 2 ≤ 2 * (residual L ^ 2).rank := by
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  have h2 := two_mul_closedComps_le_saturated h L
  have h3 := card_saturated_add_unsaturated L
  omega

theorem square_rank_lower_ge_two (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hd : 2 ≤ Fintype.card (Partners L)) :
    Fintype.card (Partners L) + 2 ≤ 2 * (residual L ^ 2).rank := by
  by_cases hcl : 0 < (closedComps L).card
  · have := square_rank_lower_closed h L hcl
    omega
  · have hfull : (residual L ^ 2).rank = Fintype.card (Partners L) :=
      (full_partner_rank_iff h L).mpr (by omega)
    omega

theorem four_mul_closedComps_le (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    4 * (closedComps L).card ≤ (saturatedPartners L).card +
      2 * ((grids G).filter fun R => L.val ⊆ R).card := by
  have hdisj : Set.PairwiseDisjoint (closedComps L : Set _) (compSet L) := fun C₁ _ C₂ _ h12 =>
    compSet_disjoint L h12
  have hsub : (closedComps L).biUnion (compSet L) ⊆ saturatedPartners L := by
    intro P hP
    obtain ⟨C, hC, hPC⟩ := mem_biUnion.mp hP
    exact mem_filter.mpr ⟨mem_univ P, (mem_closedComps.mp hC) P hPC⟩
  have hcard : ∑ C ∈ closedComps L, (compSet L C).card ≤ (saturatedPartners L).card := by
    rw [← card_biUnion hdisj]
    exact card_le_card hsub
  have hpt : ∀ C ∈ closedComps L,
      4 ≤ (compSet L C).card + if (compSet L C).card = 2 then 2 else 0 := by
    intro C hC
    have hcl := mem_closedComps.mp hC
    obtain ⟨k, hk⟩ := closedComp_even_card h hcl
    have hlo := closedComp_two_le_card h hcl
    split_ifs <;> omega
  have hsum := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
    mul_comm, closedComps_card_two_eq_gridCount h L] at hsum
  omega

theorem full_partner_rank_of_no_grid_card_le_seven (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hng : ((grids G).filter fun R => L.val ⊆ R).card = 0)
    (hsat : (saturatedPartners L).card ≤ 7) :
    (residual L ^ 2).rank = Fintype.card (Partners L) := by
  rw [full_partner_rank_iff h L]
  have := four_mul_closedComps_le h L
  omega

theorem rank_deficit_le_two_of_gridCount_le_one (h : G.IsSRGWith 99 14 1 2) (L : Lines G)
    (hg : ((grids G).filter fun R => L.val ⊆ R).card ≤ 1) :
    Fintype.card (Partners L) - (residual L ^ 2).rank ≤ 2 := by
  rw [rank_deficit_eq_closedComps h L]
  have h1 := four_mul_closedComps_le h L
  have h2 := card_saturated_add_unsaturated L
  have h3 := card_partners_le_twelve h L
  omega

theorem four_mul_square_rank_lower (h : G.IsSRGWith 99 14 1 2) (L : Lines G) :
    3 * Fintype.card (Partners L) + (unsaturatedPartners L).card ≤
      4 * (residual L ^ 2).rank + 2 * ((grids G).filter fun R => L.val ⊆ R).card := by
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  have h2 := four_mul_closedComps_le h L
  have h3 := card_saturated_add_unsaturated L
  omega

lemma sum_card_partners (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, Fintype.card (Partners L) = 2 * (prismPairs G).card := by
  rw [← four_count h, fours, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun L _ => ?_
  rw [← card_filter]
  exact Fintype.card_subtype _

theorem global_square_rank_identity (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, (residual L ^ 2).rank + ∑ L : Lines G, ((closedComps L).card - 1) =
      2 * (prismPairs G).card := by
  rw [← sum_add_distrib, ← sum_card_partners h]
  refine sum_congr rfl fun L _ => ?_
  have h1 := square_rank_add_deficit h L
  rw [finrank_partnerKernel h L, finrank_partnerKernel_inf_dotOrth h L, add_zero] at h1
  exact h1

theorem global_square_rank_lower (h : G.IsSRGWith 99 14 1 2) :
    2 * (prismPairs G).card + ∑ L : Lines G, (unsaturatedPartners L).card ≤
      2 * ∑ L : Lines G, (residual L ^ 2).rank := by
  rw [← sum_card_partners h, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun L _ => square_rank_lower_unsaturated h L

lemma sum_gridCount (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, ((grids G).filter fun R => L.val ⊆ R).card = 6 * (grids G).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have h1 : ∀ R ∈ grids G, ∑ L : Lines G, (if L.val ⊆ R then 1 else 0) = 6 := by
    intro R gR
    rw [← card_filter]
    exact grid_line_count h gR
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

theorem global_square_rank_grid_lower (h : G.IsSRGWith 99 14 1 2) :
    6 * (prismPairs G).card + ∑ L : Lines G, (unsaturatedPartners L).card ≤
      4 * ∑ L : Lines G, (residual L ^ 2).rank + 12 * (grids G).card := by
  have hsum := sum_le_sum (s := (univ : Finset (Lines G))) fun L _ =>
    four_mul_square_rank_lower h L
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_card_partners h, sum_gridCount h] at hsum
  omega

theorem global_square_rank_grid_bound (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, (residual L ^ 2).rank + 6 * (grids G).card ≤
      2 * (prismPairs G).card + 231 := by
  have h1 : ∀ L : Lines G,
      ((grids G).filter fun R => L.val ⊆ R).card ≤ ((closedComps L).card - 1) + 1 := by
    intro L
    have := gridCount_le_closedComps h L
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Lines G))) fun L _ => h1 L
  rw [sum_gridCount h, sum_add_distrib, sum_const, card_univ, card_lines_eq h, smul_eq_mul,
    mul_one] at hsum
  have hid := global_square_rank_identity h
  omega

theorem global_square_rank_le_1617 (h : G.IsSRGWith 99 14 1 2) :
    ∑ L : Lines G, (residual L ^ 2).rank ≤ 1617 := by
  have h1 := global_square_rank_grid_bound h
  have h2 := (prism_balance h).1
  omega

theorem all_eq_seven_or_exists_le_six (h : G.IsSRGWith 99 14 1 2) :
    (∀ L : Lines G, (residual L ^ 2).rank = 7) ∨ (∃ L : Lines G, (residual L ^ 2).rank ≤ 6) := by
  by_contra! hbad
  obtain ⟨⟨L₀, hL₀ne⟩, hge⟩ := hbad
  have hge7 : ∀ L : Lines G, 7 ≤ (residual L ^ 2).rank := fun L => by have := hge L; omega
  have hge8 : 8 ≤ (residual L₀ ^ 2).rank := by have := hge7 L₀; omega
  have hsum : 1618 ≤ ∑ L : Lines G, (residual L ^ 2).rank := by
    rw [← add_sum_erase _ _ (mem_univ L₀)]
    have hrest : ∑ L ∈ univ.erase L₀, 7 ≤ ∑ L ∈ univ.erase L₀, (residual L ^ 2).rank :=
      sum_le_sum fun L _ => hge7 L
    rw [sum_const, card_erase_of_mem (mem_univ L₀), card_univ, card_lines_eq h, smul_eq_mul] at hrest
    omega
  have := global_square_rank_le_1617 h
  omega

end Conway99.PrismRank
