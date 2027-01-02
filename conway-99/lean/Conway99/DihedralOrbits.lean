module

public import Conway99.NoOrderSix
public import Conway99.ThreeAction
public import Conway99.InvolutionOrbits

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section DihedralCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure DihedralData (N : Fin 33 → Fin 33 → ℕ) (π : Fin 33 → Fin 33) (p : Fin 33) : Prop where
  symm : ∀ i j, N i j = N j i
  row : ∀ i, ∑ j, N i j = 14
  quad : ∀ i j, ∑ k, N i k * N j k + N i j = 6 + if i = j then 12 else 0
  diag : ∀ i, N i i = 0 ∨ N i i = 2
  invol : ∀ i, π (π i) = i
  fixed : ∀ i, π i = i ↔ i = p
  equiv : ∀ i j, N (π i) (π j) = N i j
  flip : ∀ i, N i (π i) = N i p

theorem exists_dihedralChart (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (C : FreeChart G 33 (ZMod 3)) (π : Fin 33 → Fin 33) (p : Fin 33),
      C.act = threeAct c ∧ C.rest = ∅ ∧ (∀ u, a u = u → ∃ e, C.Ψ (p, e) = u) ∧
        DihedralData C.R π p := by
  classical
  have hc3 : c ^ 3 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have hfree : fixedFinset c = ∅ := fixedFinset_eq_empty_of_order_two_three hG a c ha hc
  have hcv : ∀ v, c v ≠ v := by
    intro v hv
    have h0 : v ∈ fixedFinset c := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hfree] at h0
    exact absurd h0 (Finset.notMem_empty v)
  have hc2v : ∀ v, (c ^ 2) v ≠ v := by
    intro v hv
    apply hcv v
    have h1 : (c ^ 3) v = v := by rw [hc3]; rfl
    have h2 : c ((c ^ 2) v) = (c ^ 3) v := by
      rw [show c ^ 3 = c * c ^ 2 from pow_succ' c 2]
      rfl
    rw [hv] at h2
    rw [h2, h1]
  obtain ⟨n, C, hact, hrest⟩ := exists_freeChart (threeAct c) (threeAct_add c hc3)
  have hfull : C.rest = ∅ := by
    ext v
    rw [hrest v]
    constructor
    · rintro ⟨t, ht, htv⟩
      rcases zmod_three_cases t with rfl | rfl | rfl
      · exact absurd rfl ht
      · rw [threeAct_one] at htv
        exact absurd htv (hcv v)
      · rw [threeAct_two] at htv
        exact absurd htv (hc2v v)
    · intro h
      exact absurd h (Finset.notMem_empty v)
  have hcard := C.card_eq
  rw [hG.card_eq, hfull, Finset.card_empty, ZMod.card] at hcard
  obtain rfl : n = 33 := by omega
  have hsurj : ∀ v, ∃ x, C.Ψ x = v := by
    intro v
    by_contra hcon
    push Not at hcon
    have h0 : v ∈ C.rest := (C.mem_rest v).mpr hcon
    rw [hfull] at h0
    exact absurd h0 (Finset.notMem_empty v)
  choose loc hloc using hsurj
  have ha2 : a ^ 2 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have haa : ∀ v, a (a v) = v := by
    intro v
    have h2 := congrArg (fun τ : SimpleGraph.Aut G => τ v) ha2
    simpa [pow_two] using h2
  have hinv := conj_eq_inv_of_order_two_three hG a c ha hc
  have hac : ∀ v, a (c v) = (c ^ 2) (a v) := by
    intro v
    have hci : c⁻¹ = c ^ 2 := inv_eq_of_mul_eq_one_left (by
      have h : c ^ 2 * c = c ^ 3 := (pow_succ c 2).symm
      rw [h, hc3])
    have h1 : a * c = c ^ 2 * a := by
      have h0 := congrArg (fun τ => τ * a) hinv
      simp only [inv_mul_cancel_right] at h0
      rw [h0, hci]
    exact congrArg (fun τ : SimpleGraph.Aut G => τ v) h1
  have hact0 : C.act 0 = 1 := C.act_zero
  have hact1 : C.act 1 = c := by rw [hact, threeAct_one]
  have hact2 : C.act 2 = c ^ 2 := by rw [hact, threeAct_two]
  have hsq : ∀ v, (c ^ 2) ((c ^ 2) v) = c v := by
    intro v
    have h : c ^ 2 * c ^ 2 = c := by
      calc c ^ 2 * c ^ 2 = c ^ 4 := (pow_add c 2 2).symm
        _ = c ^ 3 * c := pow_succ c 3
        _ = c := by rw [hc3, one_mul]
    exact congrArg (fun τ : SimpleGraph.Aut G => τ v) h
  have htw : ∀ (t : ZMod 3) (v : V), a (C.act t v) = C.act (-t) (a v) := by
    intro t v
    rcases zmod_three_cases t with rfl | rfl | rfl
    · rw [neg_zero, hact0]
      rfl
    · rw [show (-1 : ZMod 3) = 2 from by decide, hact1, hact2]
      exact hac v
    · rw [show (-2 : ZMod 3) = 1 from by decide, hact1, hact2]
      have h1 : (c ^ 2) v = c (c v) := by rw [pow_two]; rfl
      rw [h1, hac (c v), hac v]
      exact hsq (a v)
  obtain ⟨π, s, hπs⟩ : ∃ (π : Fin 33 → Fin 33) (s : Fin 33 → ZMod 3),
      ∀ i, C.Ψ (π i, s i) = a (C.Ψ (i, 0)) :=
    ⟨fun i => (loc (a (C.Ψ (i, 0)))).1, fun i => (loc (a (C.Ψ (i, 0)))).2,
      fun i => hloc (a (C.Ψ (i, 0)))⟩
  have hA : ∀ (i : Fin 33) (t : ZMod 3), a (C.Ψ (i, t)) = C.Ψ (π i, s i - t) := by
    intro i t
    have h1 : C.Ψ (i, t) = C.act t (C.Ψ (i, 0)) := by rw [C.shift, zero_add]
    rw [h1, htw, ← hπs i, C.shift, sub_eq_add_neg]
  have hinvol : ∀ i, π (π i) = i := by
    intro i
    have h1 : a (a (C.Ψ (i, 0))) = C.Ψ (i, 0) := haa _
    rw [← hπs i, hA] at h1
    exact (Prod.mk.inj (C.inj h1)).1
  obtain ⟨hfix1, -, -⟩ := involution_fixed_structure hG a ha
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have hau : a u = u := by
    have h0 : u ∈ fixedFinset a := by rw [hu]; exact mem_singleton_self u
    exact (mem_filter.mp h0).2
  have honly : ∀ v, a v = v → v = u := by
    intro v hv
    have h0 : v ∈ fixedFinset a := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [hu] at h0
    exact mem_singleton.mp h0
  obtain ⟨p, e, hpe⟩ : ∃ (p : Fin 33) (e : ZMod 3), C.Ψ (p, e) = u :=
    ⟨(loc u).1, (loc u).2, hloc u⟩
  have hfixed : ∀ i, π i = i ↔ i = p := by
    intro i
    constructor
    · intro hi
      have h1 := hA i (2 * s i)
      have key : ∀ x : ZMod 3, x - 2 * x = 2 * x := by decide
      rw [hi, key (s i)] at h1
      have h2 := honly _ h1
      rw [← hpe] at h2
      exact (Prod.mk.inj (C.inj h2)).1
    · intro hi
      rw [hi]
      have h1 := hA p e
      rw [hpe, hau] at h1
      have h2 : C.Ψ (p, e) = C.Ψ (π p, s p - e) := hpe.trans h1
      exact (Prod.mk.inj (C.inj h2)).1.symm
  have hS : ∀ (i j : Fin 33) (t : ZMod 3),
      t ∈ C.S i j ↔ s j - s i - t ∈ C.S (π i) (π j) := by
    intro i j t
    have h1 : G.Adj (C.Ψ (i, 0)) (C.Ψ (j, t)) ↔
        G.Adj (C.Ψ (π i, s i - 0)) (C.Ψ (π j, s j - t)) := by
      rw [← hA i 0, ← hA j t]
      exact (a.map_rel_iff).symm
    have h2 : s j - t - (s i - 0) = s j - s i - t := by ring
    rw [C.mem_S i j t, h1, C.adj_iff_sub_mem, h2]
  have hequiv : ∀ i j, C.R (π i) (π j) = C.R i j := by
    intro i j
    symm
    unfold FreeChart.R
    refine Finset.card_bij (fun t _ => s j - s i - t) ?_ ?_ ?_
    · intro t ht
      exact (hS i j t).mp ht
    · intro t₁ _ t₂ _ h
      have h' : s j - s i - t₁ = s j - s i - t₂ := h
      have key : ∀ x y z : ZMod 3, x - y = x - z → y = z := by decide
      exact key _ _ _ h'
    · intro t' ht'
      have key : ∀ x y : ZMod 3, x - (x - y) = y := by decide
      refine ⟨s j - s i - t', ?_, key _ _⟩
      rw [hS i j, key]
      exact ht'
  have hadjfix := involution_adj_iff hG a ha u hau
  have hT : ∀ (i : Fin 33) (k : ZMod 3),
      s i + 2 * k ∈ C.S i (π i) ↔ e + k ∈ C.S i p := by
    intro i k
    have h1 := hadjfix (C.Ψ (i, -k))
    rw [hA i (-k), ← hpe, G.adj_comm (C.Ψ (p, e)) (C.Ψ (i, -k)),
      C.adj_iff_sub_mem i (π i) (-k) (s i - -k), C.adj_iff_sub_mem i p (-k) e] at h1
    have e1 : s i - -k - -k = s i + 2 * k := by ring
    have e2 : e - -k = e + k := by ring
    rw [e1, e2] at h1
    exact h1
  have hflip : ∀ i, C.R i (π i) = C.R i p := by
    intro i
    symm
    unfold FreeChart.R
    refine Finset.card_bij (fun t _ => s i + 2 * (t - e)) ?_ ?_ ?_
    · intro t ht
      have key : ∀ x y : ZMod 3, x + (y - x) = y := by decide
      exact (hT i (t - e)).mpr (by rw [key]; exact ht)
    · intro t₁ _ t₂ _ h
      have h' : s i + 2 * (t₁ - e) = s i + 2 * (t₂ - e) := h
      have key : ∀ x y z w : ZMod 3, x + 2 * (y - w) = x + 2 * (z - w) → y = z := by decide
      exact key _ _ _ _ h'
    · intro t' ht'
      have key1 : ∀ x y : ZMod 3, x + 2 * (2 * (y - x)) = y := by decide
      have key2 : ∀ x y w : ZMod 3, x + 2 * (w + 2 * (y - x) - w) = y := by decide
      refine ⟨e + 2 * (t' - s i), ?_, key2 _ _ _⟩
      exact (hT i (2 * (t' - s i))).mp (by rw [key1]; exact ht')
  have hdiag : ∀ i, C.R i i = 0 ∨ C.R i i = 2 := fun i =>
    card_neg_closed_three (C.S i i) (C.zero_notMem_S i) (fun t => C.mem_S_neg i i t)
  refine ⟨C, π, p, hact, hfull, fun u' hu' => ⟨e, by rw [honly u' hu']; exact hpe⟩, ?_⟩
  exact
    { symm := C.R_comm
      row := fun i => by
        have h := C.sum_R hG i
        rw [C.restNb_eq_zero hfull, add_zero] at h
        exact h
      quad := fun i j => by
        have h := C.quadratic hG i j
        simp only [C.restCommon_eq_zero hfull, Finset.sum_const_zero, add_zero, ZMod.card] at h
        omega
      diag := hdiag
      invol := hinvol
      fixed := hfixed
      equiv := hequiv
      flip := hflip }

theorem exists_dihedralData (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (N : Fin 33 → Fin 33 → ℕ) (π : Fin 33 → Fin 33) (p : Fin 33), DihedralData N π p := by
  obtain ⟨C, π, p, -, -, -, h⟩ := exists_dihedralChart hG a c ha hc
  exact ⟨C.R, π, p, h⟩

end DihedralCounts

end Conway99
