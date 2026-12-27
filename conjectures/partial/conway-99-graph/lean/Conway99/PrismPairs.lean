module

public import Conway99.PrismCounts
public import Conway99.TrianglePairs

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem forall_lt_six {P : Fin 6 → Fin 6 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h04 : P 0 4) (h05 : P 0 5) (h12 : P 1 2) (h13 : P 1 3) (h14 : P 1 4) (h15 : P 1 5)
    (h23 : P 2 3) (h24 : P 2 4) (h25 : P 2 5) (h34 : P 3 4) (h35 : P 3 5) (h45 : P 4 5) :
    ∀ i j : Fin 6, i < j → P i j := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

theorem exists_neighbor_of_cross (hG : IsConway99 G) (L M : Triangle G) (hd : Disjoint L.1 M.1)
    (hc : crossEdges G L.1 M.1 = 3) {u : V} (hu : u ∈ L.1) : ∃ v ∈ M.1, G.Adj u v := by
  by_contra hcon
  push Not at hcon
  have h0 : neighborsIn G u M.1 = 0 := by
    unfold neighborsIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun v hv => hcon v hv
  have h1 : ∑ w ∈ L.1.erase u, neighborsIn G w M.1 ≤ (L.1.erase u).card • 1 :=
    Finset.sum_le_card_nsmul _ _ _ fun w hw =>
      neighborsIn_le_one hG M (Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hw))
  rw [crossEdges_eq_sum, ← Finset.add_sum_erase _ _ hu, h0] at hc
  rw [Finset.card_erase_of_mem hu, triangle_card, smul_eq_mul] at h1
  omega

theorem not_adj_of_cross (hG : IsConway99 G) (M : Triangle G) {u v w : V} (hu : u ∉ M.1)
    (hv : v ∈ M.1) (hw : w ∈ M.1) (hvw : v ≠ w) (huv : G.Adj u v) : ¬ G.Adj u w := by
  intro huw
  have h := neighborsIn_le_one hG M hu
  unfold neighborsIn at h
  exact hvw (Finset.card_le_one.mp h v (Finset.mem_filter.mpr ⟨hv, huv⟩) w
    (Finset.mem_filter.mpr ⟨hw, huw⟩))

theorem exists_prism_copy (hG : IsConway99 G) (L M : Triangle G) (hd : Disjoint L.1 M.1)
    (hc : crossEdges G L.1 M.1 = 3) :
    ∃ φ ∈ copies G 6 [0, 1, 3, 1, 10, 28],
      Finset.image φ {0, 1, 2} = L.1 ∧ Finset.image φ {3, 4, 5} = M.1 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hL⟩ := Finset.card_eq_three.mp (triangle_card L)
  have hx : x ∈ L.1 := by
    rw [hL]
    simp
  have hy : y ∈ L.1 := by
    rw [hL]
    simp
  have hz : z ∈ L.1 := by
    rw [hL]
    simp
  obtain ⟨x', hx', hxx⟩ := exists_neighbor_of_cross hG L M hd hc hx
  obtain ⟨y', hy', hyy⟩ := exists_neighbor_of_cross hG L M hd hc hy
  obtain ⟨z', hz', hzz⟩ := exists_neighbor_of_cross hG L M hd hc hz
  have hnotM : ∀ {a : V}, a ∈ L.1 → a ∉ M.1 := fun ha => Finset.disjoint_left.mp hd ha
  have hLM : ∀ {a b : V}, a ∈ L.1 → b ∈ M.1 → a ≠ b := fun ha hb e => hnotM ha (e ▸ hb)
  have hx'y' : x' ≠ y' := by
    intro e
    rw [← e] at hyy
    exact hnotM (mem_of_two_adj hG L hx hy hxy (G.symm hxx) (G.symm hyy)) hx'
  have hx'z' : x' ≠ z' := by
    intro e
    rw [← e] at hzz
    exact hnotM (mem_of_two_adj hG L hx hz hxz (G.symm hxx) (G.symm hzz)) hx'
  have hy'z' : y' ≠ z' := by
    intro e
    rw [← e] at hzz
    exact hnotM (mem_of_two_adj hG L hy hz hyz (G.symm hyy) (G.symm hzz)) hy'
  have hM : M.1 = {x', y', z'} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · rw [triangle_card, Finset.card_eq_three.mpr ⟨x', y', z', hx'y', hx'z', hy'z', rfl⟩]
  refine ⟨![x, y, z, x', y', z'], mem_copies.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Function.Injective.of_lt_imp_ne (forall_lt_six hxy hxz (hLM hx hx') (hLM hx hy') (hLM hx hz')
      hyz (hLM hy hx') (hLM hy hy') (hLM hy hz') (hLM hz hx') (hLM hz hy') (hLM hz hz')
      hx'y' hx'z' hy'z')
  · exact forall_lt_six
      (iff_of_true (triangle_adj L hx hy hxy) (by decide))
      (iff_of_true (triangle_adj L hx hz hxz) (by decide))
      (iff_of_true hxx (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hx) hx' hy' hx'y' hxx) (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hx) hx' hz' hx'z' hxx) (by decide))
      (iff_of_true (triangle_adj L hy hz hyz) (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hy) hy' hx' (Ne.symm hx'y') hyy) (by decide))
      (iff_of_true hyy (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hy) hy' hz' hy'z' hyy) (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hz) hz' hx' (Ne.symm hx'z') hzz) (by decide))
      (iff_of_false (not_adj_of_cross hG M (hnotM hz) hz' hy' (Ne.symm hy'z') hzz) (by decide))
      (iff_of_true hzz (by decide))
      (iff_of_true (triangle_adj M hx' hy' hx'y') (by decide))
      (iff_of_true (triangle_adj M hx' hz' hx'z') (by decide))
      (iff_of_true (triangle_adj M hy' hz' hy'z') (by decide))
  · rw [hL]
    simp
  · rw [hM]
    simp

def prismPair (φ : Fin 6 → V) : Finset V × Finset V :=
  (Finset.image φ {0, 1, 2}, Finset.image φ {3, 4, 5})

def prismPerm : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 2, 1, 3, 5, 4], [1, 0, 2, 4, 3, 5], [1, 2, 0, 4, 5, 3],
    [2, 0, 1, 5, 3, 4], [2, 1, 0, 5, 4, 3]]

def prismTau (k i : Fin 6) : Fin 6 :=
  ⟨((prismPerm.getD k []).getD i 0) % 6, Nat.mod_lt _ (by norm_num)⟩

theorem prismTau_injective : ∀ k : Fin 6, Function.Injective (prismTau k) := by decide +kernel

theorem prismTau_adj : ∀ k i j : Fin 6, i < j →
    patNb [0, 1, 3, 1, 10, 28] (prismTau k i) (prismTau k j) = patAdj [0, 1, 3, 1, 10, 28] i j := by
  decide +kernel

theorem prismTau_image : ∀ k : Fin 6, Finset.image (prismTau k) {0, 1, 2} = {0, 1, 2} ∧
    Finset.image (prismTau k) {3, 4, 5} = {3, 4, 5} := by decide +kernel

theorem prismTau_eq : ∀ k k' : Fin 6, (∀ i, prismTau k i = prismTau k' i) → k = k' := by
  decide +kernel

theorem six_le_fiber (hG : IsConway99 G) (L M : Triangle G) (hd : Disjoint L.1 M.1)
    (hc : crossEdges G L.1 M.1 = 3) :
    6 ≤ ((copies G 6 [0, 1, 3, 1, 10, 28]).filter fun φ => prismPair φ = (L.1, M.1)).card := by
  obtain ⟨φ, hφ, h1, h2⟩ := exists_prism_copy hG L M hd hc
  have hinj := (mem_copies.mp hφ).1
  have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  refine le_trans (le_of_eq hcard.symm) ?_
  refine Finset.card_le_card_of_injOn (fun k => φ ∘ prismTau k) ?_ ?_
  · intro k _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨comp_mem_copies (prismTau k) (prismTau_injective k) (prismTau_adj k) hφ, ?_⟩
    unfold prismPair
    rw [← Finset.image_image, ← Finset.image_image, (prismTau_image k).1, (prismTau_image k).2,
      h1, h2]
  · intro k _ k' _ hkk
    apply prismTau_eq
    intro i
    exact hinj (congrFun hkk i)

theorem twelve_mul_trianglePairs_le (hG : IsConway99 G) :
    12 * ((trianglePairs G 3).card : ℤ) ≤ cnt G 6 [0, 1, 3, 1, 10, 28] := by
  have hsum := sum_linked (G := G) 3
  have hle : ∀ L M : Triangle G, 6 * linked G 3 L M ≤
      (((copies G 6 [0, 1, 3, 1, 10, 28]).filter
        fun φ => prismPair φ = (L.1, M.1)).card : ℤ) := by
    intro L M
    unfold linked
    split_ifs with h
    · have h6 := six_le_fiber hG L M h.1 h.2
      omega
    · omega
  have hdisj : ((Finset.univ : Finset (Triangle G × Triangle G)) :
      Set (Triangle G × Triangle G)).PairwiseDisjoint
      (fun p => (copies G 6 [0, 1, 3, 1, 10, 28]).filter
        fun φ => prismPair φ = (p.1.1, p.2.1)) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro φ hp hq
    apply hpq
    have e := ((Finset.mem_filter.mp hp).2).symm.trans (Finset.mem_filter.mp hq).2
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have htot : ∑ p : Triangle G × Triangle G,
      ((copies G 6 [0, 1, 3, 1, 10, 28]).filter
        fun φ => prismPair φ = (p.1.1, p.2.1)).card ≤ (copies G 6 [0, 1, 3, 1, 10, 28]).card := by
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun φ hφ => ?_
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hφ
    exact (Finset.mem_filter.mp hp).1
  have hstep : 6 * (∑ L : Triangle G, ∑ M : Triangle G, linked G 3 L M) ≤
      ∑ L : Triangle G, ∑ M : Triangle G,
        (((copies G 6 [0, 1, 3, 1, 10, 28]).filter
          fun φ => prismPair φ = (L.1, M.1)).card : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun L _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun M _ => hle L M
  have hprod : ∑ L : Triangle G, ∑ M : Triangle G,
      (((copies G 6 [0, 1, 3, 1, 10, 28]).filter
        fun φ => prismPair φ = (L.1, M.1)).card : ℤ) =
      ((∑ p : Triangle G × Triangle G,
        ((copies G 6 [0, 1, 3, 1, 10, 28]).filter
          fun φ => prismPair φ = (p.1.1, p.2.1)).card : ℕ) : ℤ) := by
    rw [Fintype.sum_prod_type, Nat.cast_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Nat.cast_sum]
  have hcast : ((∑ p : Triangle G × Triangle G,
        ((copies G 6 [0, 1, 3, 1, 10, 28]).filter
          fun φ => prismPair φ = (p.1.1, p.2.1)).card : ℕ) : ℤ) ≤
      cnt G 6 [0, 1, 3, 1, 10, 28] := by
    unfold cnt
    exact_mod_cast htot
  rw [hsum, hprod] at hstep
  linarith

theorem card_trianglePairs_three_le (hG : IsConway99 G) : (trianglePairs G 3).card ≤ 852 := by
  have h1 := twelve_mul_trianglePairs_le hG
  have h2 := cnt_prism_le hG
  omega

theorem card_trianglePairs_two_ge (hG : IsConway99 G) : 1602 ≤ (trianglePairs G 2).card := by
  have h1 := trianglePairs_identity hG
  have h2 := card_trianglePairs_three_le hG
  omega

end Conway99
