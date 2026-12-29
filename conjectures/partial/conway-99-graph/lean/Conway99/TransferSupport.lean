module

public import Conway99.ResponseBasis

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

open TriangleForest

variable {c : Corners G} {U : Finset (Face G)}

def Corners.binaryColumns (c : Corners G) (U : Finset (Face G)) :
    Matrix V (U × Fin 2) (ZMod 2) :=
  Matrix.of fun i p => c.binaryBlock p.1.val i p.2

lemma binary_columns_injective (b : IsBinaryTriangleBasis c U)
    {T : Finset (Face G)} (ht : T ⊆ U) : Function.Injective (c.binaryColumns T).mulVec := by
  let j : ↥T → ↥U := fun L => ⟨L.val, ht L.property⟩
  have hj : Function.Injective j := fun _ _ he => Subtype.ext (congrArg (fun t : ↥U => t.val) he)
  have hi : Function.Injective (G.adjMatrix (ZMod 2) * c.binaryColumns T).mulVec := by
    exact Matrix.mulVec_injective_iff.mpr
      (b.2.1.comp (Prod.map j id) (hj.prodMap Function.injective_id))
  intro v w he
  apply hi
  rw [← mulVec_mulVec, ← mulVec_mulVec, he]

lemma transfer_reduction (h : G.IsSRGWith 99 14 1 2) (c : Corners G)
    (T : Finset (Face G)) (o : Face G → Finset (Face G)) :
    (c.transferBlock T o).map binaryCast = binaryOp G * c.binaryColumns T := by
  ext i p
  have k := c.transfer_parity h (o p.1.val) p.1.val
  rw [Matrix.map_mul, ← c.binaryBlock_eq_map] at k
  exact congrFun (congrFun k i) p.2

lemma binary_block_support (c : Corners G) (L : Face G) (v : Fin 2 → ZMod 2) :
    ∃ a ∈ L.val, ∃ b ∈ L.val, ∀ i, i ∉ ({a,b} : Finset V) →
      (c.binaryBlock L *ᵥ v) i = 0 := by
  have k (i : V) :
      (c.binaryBlock L *ᵥ v) i =
        ((if i = c.x L then 1 else 0) + (if i = c.z L then 1 else 0)) * v 0 +
        ((if i = c.y L then 1 else 0) + (if i = c.z L then 1 else 0)) * v 1 := by
    simp [Corners.binaryBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  by_cases a : v 0 = 0
  · refine ⟨c.y L, by simp [c.points], c.z L, by simp [c.points], ?_⟩
    intro i hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [k, hi, a]
  by_cases b : v 1 = 0
  · refine ⟨c.x L, by simp [c.points], c.z L, by simp [c.points], ?_⟩
    intro i hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [k, hi, b]
  refine ⟨c.x L, by simp [c.points], c.y L, by simp [c.points], ?_⟩
  intro i hi
  simp only [mem_insert, mem_singleton, not_or] at hi
  have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have zero : ∀ t : ZMod 2, t + t = 0 := by decide
  simp [k, hi, one _ a, one _ b, zero]

lemma binary_columns_support (c : Corners G) (T : Finset (Face G)) (v : T × Fin 2 → ZMod 2) :
    ∃ S : Finset V, c.binaryColumns T *ᵥ v = indicator S ∧ S.card ≤ 2 * T.card := by
  let w := c.binaryColumns T *ᵥ v
  let S := univ.filter fun i => w i ≠ 0
  have hw : w = indicator S := by
    have one : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
    funext i
    by_cases hz : w i = 0
    · simp [indicator, S, hz]
    · simp [indicator, S, one _ hz]
  refine ⟨S, hw, ?_⟩
  have hex (L : T) := binary_block_support c L.val (fun k => v (L,k))
  choose a ha b hb hz using hex
  have sub : S ⊆ (univ : Finset T).biUnion (fun L => ({a L, b L} : Finset V)) := by
    intro i hi
    by_contra ng
    apply (mem_filter.mp hi).2
    change (∑ p : T × Fin 2, c.binaryBlock p.1.val i p.2 * v p) = 0
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun L hL => hz L i fun hn => ng (mem_biUnion.mpr ⟨L,hL,hn⟩)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum (s := (univ : Finset T)) (fun L _ =>
    (card_le_two (a := a L) (b := b L)))).trans (by
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe, mul_comm])

theorem transfer_kernel_support (h : G.IsSRGWith 99 14 1 2)
    (b : IsBinaryTriangleBasis c U) {T : Finset (Face G)} (ht : T ⊆ U)
    (o : Face G → Finset (Face G)) {v : T × Fin 2 → ZMod 2} (hv : v ≠ 0)
    (hk : (c.transferBlock T o).map binaryCast *ᵥ v = 0) :
    ∃ S : Finset V, c.binaryColumns T *ᵥ v = indicator S ∧ binaryOp G *ᵥ indicator S = 0 ∧
      8 ≤ S.card ∧ S.card ≤ 2 * T.card := by
  obtain ⟨S, he, hc⟩ := binary_columns_support c T v
  rw [transfer_reduction h, ← mulVec_mulVec, he] at hk
  have hn : S.Nonempty := by
    by_contra! hS
    apply hv
    apply binary_columns_injective b ht
    rw [he, hS, mulVec_zero]
    ext i
    simp [indicator]
  exact ⟨S, he, hk, ker_weight_ge_eight h hk hn, hc⟩

theorem transfer_three_independent (h : G.IsSRGWith 99 14 1 2)
    (b : IsBinaryTriangleBasis c U) {T : Finset (Face G)} (ht : T ⊆ U)
    (hc : T.card ≤ 3) (o : Face G → Finset (Face G)) :
    LinearIndependent (ZMod 2) ((c.transferBlock T o).map binaryCast).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro v w he
  by_contra ne
  have hk : (c.transferBlock T o).map binaryCast *ᵥ (v - w) = 0 := by
    rw [mulVec_sub, he, sub_self]
  obtain ⟨_, _, _, klo, khi⟩ := transfer_kernel_support h b ht o (sub_ne_zero.mpr ne) hk
  omega

theorem crossing_three_rank (h : G.IsSRGWith 99 14 1 2)
    (b : IsBinaryTriangleBasis c U) {T : Finset (Face G)} (ht : T ⊆ U)
    (hc : T.card ≤ 3) (o : Face G → Finset (Face G)) :
    ((c.crossingBlock T o).map (Int.castRingHom ℚ)).rank = 2 * T.card := by
  rw [← finrank_range_mulVecLin, c.crossing_range_eq h, finrank_range_mulVecLin]
  have hc' : Fintype.card (T × Fin 2) = 2 * T.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  refine le_antisymm ((rank_le_card_width _).trans hc'.le)
    (le_trans ?_ (rank_zmod_le_rank_rat (p := 2) _))
  change 2 * T.card ≤ ((c.transferBlock T o).map binaryCast).rank
  rw [← finrank_span_range_col, finrank_span_eq_card (transfer_three_independent h b ht hc o),
    hc']

end Conway99.Transport
