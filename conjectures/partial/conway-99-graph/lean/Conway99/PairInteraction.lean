module

public import Conway99.BasisParity
public import Conway99.LinkedArea

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def crossEdges (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (L M : Face G) : Finset (V × V) :=
  (L.val ×ˢ M.val).filter fun e => G.Adj e.1 e.2

lemma inter_card_le_one_of_ne (h : G.IsSRGWith 99 14 1 2) {L M : Face G} (hLM : L ≠ M) :
    (L.val ∩ M.val).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  rw [Finset.mem_inter] at hx hy
  exact hLM (same_face h hx.1 hy.1 hx.2 hy.2 hxy)

lemma inter_or_disjoint_of_ne (h : G.IsSRGWith 99 14 1 2) {L M : Face G} (hLM : L ≠ M) :
    (L.val ∩ M.val).card = 1 ∨ Disjoint L.val M.val := by
  have hle := inter_card_le_one_of_ne h hLM
  by_cases h0 : (L.val ∩ M.val).card = 0
  · right
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] at h0
    exact h0
  · left
    omega

lemma card_crossEdges_eq_card_contacts (h : G.IsSRGWith 99 14 1 2) {L M : Face G}
    (hd : Disjoint L.val M.val) :
    (crossEdges G L M).card = (M.val.filter fun u => ∃ x ∈ L.val, G.Adj u x).card := by
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    rw [crossEdges, Finset.mem_filter, Finset.mem_product] at he
    exact Finset.mem_filter.mpr ⟨he.1.2, ⟨e.1, he.1.1, he.2.symm⟩⟩
  · intro e₁ he₁ e₂ he₂ hsnd
    rw [crossEdges, Finset.mem_filter, Finset.mem_product] at he₁ he₂
    have hnotL : e₁.2 ∉ L.val := fun hm => Finset.disjoint_left.mp hd hm he₁.1.2
    have hfst : e₁.1 = e₂.1 :=
      lone_contact h hnotL he₁.1.1 he₂.1.1 he₁.2.symm (hsnd ▸ he₂.2.symm)
    exact Prod.ext hfst hsnd
  · intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨x, hxL, hux⟩ := hu.2
    exact ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxL, hu.1⟩, hux.symm⟩, rfl⟩

lemma card_crossEdges_le_three_of_disjoint (h : G.IsSRGWith 99 14 1 2) {L M : Face G}
    (hd : Disjoint L.val M.val) : (crossEdges G L M).card ≤ 3 := by
  rw [card_crossEdges_eq_card_contacts h hd]
  exact (Finset.card_filter_le _ _).trans (triangle_face M).card_eq.le

lemma linked_iff_disjoint_and_two_le_crossEdges (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    linked L M ↔ Disjoint L.val M.val ∧ 2 ≤ (crossEdges G L M).card := by
  constructor
  · intro hlink
    refine ⟨hlink.1, ?_⟩
    rw [card_crossEdges_eq_card_contacts h hlink.1]
    obtain ⟨_, x, hxL, y, hyL, p, hpM, q, hqM, _, _, _, hpy, hpq, hqx⟩ := hlink
    have hpair : ({p, q} : Finset V) ⊆ M.val.filter fun w => ∃ z ∈ L.val, G.Adj w z := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hpM, ⟨y, hyL, hpy.symm⟩⟩
      · exact Finset.mem_filter.mpr ⟨hqM, ⟨x, hxL, hqx⟩⟩
    calc 2 = ({p, q} : Finset V).card := (Finset.card_pair hpq.ne).symm
      _ ≤ (M.val.filter fun w => ∃ z ∈ L.val, G.Adj w z).card := Finset.card_le_card hpair
  · rintro ⟨hd, h2⟩
    rw [card_crossEdges_eq_card_contacts h hd] at h2
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (M.val.filter fun w => ∃ z ∈ L.val, G.Adj w z).card)
    rw [Finset.mem_filter] at hu hv
    exact contacts_link h hd hu.1 hv.1 huv hu.2 hv.2

lemma sdiff_crossEdges_eq_empty_of_inter (h : G.IsSRGWith 99 14 1 2) {L M : Face G}
    (hinter : ¬ Disjoint L.val M.val) :
    (((L.val \ M.val) ×ˢ (M.val \ L.val)).filter fun e => G.Adj e.1 e.2) = ∅ := by
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨z, hzL, hzM⟩ := hinter
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff] at he
  rcases he with ⟨⟨⟨hxL, hxM⟩, ⟨hyM, hyL⟩⟩, hxy⟩
  have hyz : G.Adj e.2 z := side_mem hyM hzM (fun hEq => hyL (hEq ▸ hzL))
  have hxz : e.1 = z := lone_contact h hyL hxL hzL hxy.symm hyz
  exact hxM (hxz ▸ hzM)

lemma linked_iff_two_le_sdiff_crossEdges (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    linked L M ↔ 2 ≤ (((L.val \ M.val) ×ˢ (M.val \ L.val)).filter fun e => G.Adj e.1 e.2).card := by
  rw [linked_iff_disjoint_and_two_le_crossEdges h]
  by_cases hd : Disjoint L.val M.val
  · simp [hd, crossEdges, Finset.sdiff_eq_self_of_disjoint hd,
      Finset.sdiff_eq_self_of_disjoint hd.symm]
  · simp [hd, sdiff_crossEdges_eq_empty_of_inter h hd]

lemma interaction_det_eq_area_cast (c : Corners G) (L M : Face G) :
    ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det =
      (c.area M (Matrix.of (edge G) * c.directions L) : ZMod 2) := by
  rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, _root_.SimpleGraph.transpose_adjMatrix, Corners.area]
  change ((c.binaryBlock M)ᵀ * (G.adjMatrix (ZMod 2) * c.binaryBlock L)).det =
    binaryCast ((c.directions M)ᵀ * (Matrix.of (edge G) * c.directions L)).det
  rw [RingHom.map_det]
  congr 1
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    ← c.binaryBlock_eq_map M, ← c.binaryBlock_eq_map L, binaryAdj_eq_map, RingHom.mapMatrix_apply]

theorem interaction_det_eq_one_iff_linked (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 1 ↔ linked L M := by
  rw [interaction_det_eq_area_cast, ZMod.intCast_eq_one_iff_odd]
  exact (c.exterior_rows h L).area_link h hLM

theorem interaction_det_eq_one_iff_graph (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 1 ↔
      Disjoint L.val M.val ∧ 2 ≤ (crossEdges G L M).card := by
  rw [interaction_det_eq_one_iff_linked h c hLM, linked_iff_disjoint_and_two_le_crossEdges h]

theorem interaction_det_eq_zero_iff_graph (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 0 ↔
      (L.val ∩ M.val).card = 1 ∨ (Disjoint L.val M.val ∧ (crossEdges G L M).card ≤ 1) := by
  have h1 := interaction_det_eq_one_iff_graph h c hLM
  have h01 := zmod2_eq_zero_or_one ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det
  have hcases := inter_or_disjoint_of_ne h hLM
  constructor
  · intro hdet0
    have hnot : ¬ (Disjoint L.val M.val ∧ 2 ≤ (crossEdges G L M).card) := by
      intro hp
      have hdet1 := h1.mpr hp
      rw [hdet0] at hdet1
      exact zero_ne_one hdet1
    rcases hcases with hinter | hdisj
    · exact Or.inl hinter
    · right
      refine ⟨hdisj, ?_⟩
      by_contra hgt
      exact hnot ⟨hdisj, by omega⟩
  · intro hgraph
    rcases h01 with h0 | hdet1
    · exact h0
    · exfalso
      obtain ⟨hdisj, hge⟩ := h1.mp hdet1
      rcases hgraph with hinter | ⟨_, hle⟩
      · rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
        simp [hdisj] at hinter
      · omega

lemma binaryRow_adj_directions_inside (c : Corners G) {L : Face G} {v : V} (hv : v ∈ L.val) :
    binaryRow (Matrix.of (edge G) * c.directions L) v = binaryRow (c.directions L) v := by
  obtain ⟨hxy, hxz, hyz⟩ := c.sides L
  have hmul : ∀ u : V, binaryRow (Matrix.of (edge G) * c.directions L) u =
      (G.adjMatrix (ZMod 2) * c.binaryBlock L).row u := by
    intro u
    have hmap : (Matrix.of (edge G) * c.directions L).map binaryCast =
        G.adjMatrix (ZMod 2) * c.binaryBlock L := by
      rw [Matrix.map_mul, ← c.binaryBlock_eq_map L, binaryAdj_eq_map, RingHom.mapMatrix_apply]
    funext k
    exact congrFun (congrFun hmap u) k
  rw [hmul]
  have hr : ∀ u : V, (G.adjMatrix (ZMod 2) * c.binaryBlock L).row u =
      ![G.adjMatrix (ZMod 2) u (c.x L) + G.adjMatrix (ZMod 2) u (c.z L),
        G.adjMatrix (ZMod 2) u (c.y L) + G.adjMatrix (ZMod 2) u (c.z L)] := by
    intro u
    funext k
    fin_cases k <;>
      simp [Matrix.row_apply, Matrix.mul_apply, Corners.binaryBlock, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [c.points L] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  funext k
  rw [hr v]
  rcases hv with rfl | rfl | rfl <;> fin_cases k <;>
    simp [binaryRow, Corners.directions, pulse, mark, binaryCast, hxy, hxy.symm,
      hxz, hxz.symm, hyz, hyz.symm, hxy.ne, hxy.ne.symm, hxz.ne, hxz.ne.symm, hyz.ne, hyz.ne.symm]
    <;> decide

lemma interaction_row_eq_diff (c : Corners G) (L M : Face G) :
    ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 0 =
      binaryRow (Matrix.of (edge G) * c.directions L) (c.x M) +
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) ∧
    ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 1 =
      binaryRow (Matrix.of (edge G) * c.directions L) (c.y M) +
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) := by
  have hmul : (c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L =
      ((c.directions M)ᵀ * (Matrix.of (edge G) * c.directions L)).map binaryCast := by
    rw [Matrix.mul_assoc, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      ← c.binaryBlock_eq_map M, ← c.binaryBlock_eq_map L, binaryAdj_eq_map,
      RingHom.mapMatrix_apply]
  constructor <;> funext j <;> rw [hmul]
  · change binaryCast (∑ k, pulse (c.x M) (c.z M) k * (Matrix.of (edge G) * c.directions L) k j) =
      binaryRow (Matrix.of (edge G) * c.directions L) (c.x M) j +
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j
    rw [pulse_sum, map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    rfl
  · change binaryCast (∑ k, pulse (c.y M) (c.z M) k * (Matrix.of (edge G) * c.directions L) k j) =
      binaryRow (Matrix.of (edge G) * c.directions L) (c.y M) j +
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j
    rw [pulse_sum, map_sub, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    rfl

theorem interaction_eq_zero_of_inter (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) (hinter : ¬ Disjoint L.val M.val) :
    (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M = 0 := by
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨z, hzL, hzM⟩ := hinter
  have hall : ∀ u ∈ M.val,
      binaryRow (Matrix.of (edge G) * c.directions L) u = binaryRow (c.directions L) z := by
    intro u huM
    by_cases huz : u = z
    · rw [huz]
      exact binaryRow_adj_directions_inside c hzL
    · have huL : u ∉ L.val := fun hm => hLM (same_face h hm hzL huM hzM huz)
      exact (c.exterior_rows h L).near huL hzL (side_mem huM hzM huz)
  have hML : (c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L = 0 := by
    have ⟨h0, h1⟩ := interaction_row_eq_diff c L M
    have hxM : c.x M ∈ M.val := by rw [c.points M]; simp
    have hyM : c.y M ∈ M.val := by rw [c.points M]; simp
    have hzM' : c.z M ∈ M.val := by rw [c.points M]; simp
    ext i j
    fin_cases i
    · change ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 0 j = 0
      rw [h0]
      simp [hall _ hxM, hall _ hzM', zmod2_add_self]
    · change ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 1 j = 0
      rw [h1]
      simp [hall _ hyM, hall _ hzM', zmod2_add_self]
  have ht := congrArg Matrix.transpose hML
  simpa [Matrix.transpose_mul, _root_.SimpleGraph.transpose_adjMatrix, Matrix.mul_assoc] using ht

theorem interaction_eq_zero_of_disjoint_zero (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hd : Disjoint L.val M.val) (h0 : (crossEdges G L M).card = 0) :
    (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M = 0 := by
  rw [card_crossEdges_eq_card_contacts h hd, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h0
  have hall : ∀ u ∈ M.val, binaryRow (Matrix.of (edge G) * c.directions L) u = 0 := by
    intro u huM
    exact (c.exterior_rows h L).far (fun hm => Finset.disjoint_left.mp hd hm huM) (h0 huM)
  have hML : (c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L = 0 := by
    have ⟨hr0, hr1⟩ := interaction_row_eq_diff c L M
    have hxM : c.x M ∈ M.val := by rw [c.points M]; simp
    have hyM : c.y M ∈ M.val := by rw [c.points M]; simp
    have hzM : c.z M ∈ M.val := by rw [c.points M]; simp
    ext i j
    fin_cases i
    · change ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 0 j = 0
      rw [hr0]
      simp [hall _ hxM, hall _ hzM]
    · change ((c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L).row 1 j = 0
      rw [hr1]
      simp [hall _ hyM, hall _ hzM]
  have ht := congrArg Matrix.transpose hML
  simpa [Matrix.transpose_mul, _root_.SimpleGraph.transpose_adjMatrix, Matrix.mul_assoc] using ht

theorem interaction_ne_zero_of_disjoint_one (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hd : Disjoint L.val M.val) (h1 : (crossEdges G L M).card = 1) :
    (c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M ≠ 0 ∧
      ((c.binaryBlock L)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock M).det = 0 := by
  have hLM : L ≠ M := by
    rintro rfl
    have hc := (triangle_face L).card_eq
    simp at hd
    simp [hd] at hc
  refine ⟨?_, ?_⟩
  · intro hzero
    have hML : (c.binaryBlock M)ᵀ * G.adjMatrix (ZMod 2) * c.binaryBlock L = 0 := by
      have ht := congrArg Matrix.transpose hzero
      simpa [Matrix.transpose_mul, _root_.SimpleGraph.transpose_adjMatrix, Matrix.mul_assoc] using ht
    rw [card_crossEdges_eq_card_contacts h hd] at h1
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hu_mem : u ∈ M.val.filter fun w => ∃ z ∈ L.val, G.Adj w z := by rw [hu]; simp
    rw [Finset.mem_filter] at hu_mem
    obtain ⟨huM, x, hxL, hux⟩ := hu_mem
    obtain ⟨v, hvM, _, _, hvu, _, _⟩ := two_others huM
    have hv_not : ¬ contact L v := by
      intro hcv
      have : v ∈ M.val.filter fun w => ∃ z ∈ L.val, G.Adj w z := Finset.mem_filter.mpr ⟨hvM, hcv⟩
      rw [hu, Finset.mem_singleton] at this
      exact hvu this
    have hru : binaryRow (Matrix.of (edge G) * c.directions L) u = binaryRow (c.directions L) x :=
      (c.exterior_rows h L).near (fun hm => Finset.disjoint_left.mp hd hm huM) hxL hux
    have hrv : binaryRow (Matrix.of (edge G) * c.directions L) v = 0 :=
      (c.exterior_rows h L).far (fun hm => Finset.disjoint_left.mp hd hm hvM) hv_not
    obtain ⟨y, hyL, _, _, hyx, _, _⟩ := two_others hxL
    have hne0 : binaryRow (c.directions L) x ≠ 0 := (c.corner_separate hxL hyL hyx.symm).2
    have ⟨hr0, hr1⟩ := interaction_row_eq_diff c L M
    have hxz : binaryRow (Matrix.of (edge G) * c.directions L) (c.x M) =
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) := by
      funext j
      have h0j : binaryRow (Matrix.of (edge G) * c.directions L) (c.x M) j +
          binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j = 0 :=
        (congrFun hr0 j).symm.trans (by rw [hML]; rfl)
      have hadd := congrArg (· + binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j) h0j
      simpa [add_assoc, zmod2_add_self] using hadd
    have hyz : binaryRow (Matrix.of (edge G) * c.directions L) (c.y M) =
        binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) := by
      funext j
      have h1j : binaryRow (Matrix.of (edge G) * c.directions L) (c.y M) j +
          binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j = 0 :=
        (congrFun hr1 j).symm.trans (by rw [hML]; rfl)
      have hadd := congrArg (· + binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) j) h1j
      simpa [add_assoc, zmod2_add_self] using hadd
    have heq_all : ∀ w ∈ M.val,
        binaryRow (Matrix.of (edge G) * c.directions L) w =
          binaryRow (Matrix.of (edge G) * c.directions L) (c.z M) := by
      intro w hw
      rw [c.points M] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hxz
      · exact hyz
      · rfl
    have huv_row : binaryRow (Matrix.of (edge G) * c.directions L) u =
        binaryRow (Matrix.of (edge G) * c.directions L) v :=
      (heq_all u huM).trans (heq_all v hvM).symm
    rw [hru, hrv] at huv_row
    exact hne0 huv_row
  · exact (interaction_det_eq_zero_iff_graph h c hLM).mpr (Or.inr ⟨hd, by omega⟩)

theorem odd_card_pairTriangleBases_iff_graph (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    Odd (pairTriangleBases c L M).card ↔
      (L.val ∩ M.val).card = 1 ∨ (Disjoint L.val M.val ∧ (crossEdges G L M).card ≤ 1) := by
  rw [odd_card_pairTriangleBases_iff h c hLM, interaction_det_eq_zero_iff_graph h c hLM]

theorem even_card_pairTriangleBases_iff_graph (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    Even (pairTriangleBases c L M).card ↔
      Disjoint L.val M.val ∧ 2 ≤ (crossEdges G L M).card := by
  rw [even_card_pairTriangleBases_iff h c hLM, interaction_det_eq_one_iff_graph h c hLM]

theorem even_card_pairTriangleBases_iff_linked (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    {L M : Face G} (hLM : L ≠ M) :
    Even (pairTriangleBases c L M).card ↔ linked L M := by
  rw [even_card_pairTriangleBases_iff h c hLM, interaction_det_eq_one_iff_linked h c hLM]

theorem even_card_pairTriangleBases_iff_sdiff_crossEdges (h : G.IsSRGWith 99 14 1 2)
    (c : Corners G) {L M : Face G} (hLM : L ≠ M) :
    Even (pairTriangleBases c L M).card ↔
      2 ≤ (((L.val \ M.val) ×ˢ (M.val \ L.val)).filter fun e => G.Adj e.1 e.2).card := by
  rw [even_card_pairTriangleBases_iff_linked h c hLM, linked_iff_two_le_sdiff_crossEdges h]

end Conway99.Transport
