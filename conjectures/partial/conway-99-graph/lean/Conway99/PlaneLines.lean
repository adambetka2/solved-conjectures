module

public import Conway99.PlaneFixed

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section PlaneLines

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {n : ℕ}

def lineDir (i : Fin 3) : ZMod 3 × ZMod 3 := (1, (i.val : ZMod 3))

theorem plane_cases : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 →
    (c = (0, 1) ∨ c = -(0, 1)) ∨ ∃ i : Fin 3, c = lineDir i ∨ c = -lineDir i := by decide

theorem lineDir_sub : ∀ i j : Fin 3, i ≠ j →
    lineDir i - lineDir j = (0, 1) ∨ lineDir i - lineDir j = -(0, 1) := by decide

theorem zmod_sub_cases : ∀ l l' : ZMod 3, l ≠ l' →
    ((0 : ZMod 3), l) - (0, l') = (0, 1) ∨ ((0 : ZMod 3), l) - (0, l') = -(0, 1) := by decide

theorem lineDir_not_free : ∀ i : Fin 3, ¬ (lineDir i = (0, 1) ∨ lineDir i = -(0, 1)) := by
  decide

theorem neg_lineDir_not_free :
    ∀ i : Fin 3, ¬ (-lineDir i = (0, 1) ∨ -lineDir i = -(0, 1)) := by decide

theorem lineDir_ne_zero : ∀ i : Fin 3, lineDir i ≠ 0 := by decide

structure LineSetup (C : FreeChart G n (ZMod 3 × ZMod 3)) : Prop where
  rest : ∀ v, v ∈ C.rest ↔ ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ C.act c v = v
  free : fixedFinset (C.act (0, 1)) = ∅
  line : ∀ i : Fin 3, (fixedFinset (C.act (lineDir i))).card = 3

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem FreeChart.act_neg (C : FreeChart G n (ZMod 3 × ZMod 3)) (c : ZMod 3 × ZMod 3) :
    C.act (-c) = (C.act c)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← C.act_add, neg_add_cancel, C.act_zero]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem FreeChart.act_comm (C : FreeChart G n (ZMod 3 × ZMod 3)) (c e : ZMod 3 × ZMod 3)
    (v : V) : C.act c (C.act e v) = C.act e (C.act c v) := by
  rw [← SimpleGraph.Aut.mul_apply, ← SimpleGraph.Aut.mul_apply, ← C.act_add, ← C.act_add,
    add_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem FreeChart.act_cube (C : FreeChart G n (ZMod 3 × ZMod 3)) (c : ZMod 3 × ZMod 3) :
    C.act c ^ 3 = 1 := by
  have h3 : c + c + c = 0 := by
    revert c
    decide
  rw [pow_succ, pow_two, ← C.act_add, ← C.act_add, h3, C.act_zero]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem FreeChart.act_sub_fixed (C : FreeChart G n (ZMod 3 × ZMod 3)) (c e : ZMod 3 × ZMod 3)
    (v : V) (hc : C.act c v = v) (he : C.act e v = v) : C.act (c - e) v = v := by
  have he' : C.act (-e) v = v := by
    have h := C.act_neg_act e v
    rw [he] at h
    exact h
  rw [sub_eq_add_neg, C.act_add, SimpleGraph.Aut.mul_apply, he', hc]

namespace LineSetup

variable {C : FreeChart G n (ZMod 3 × ZMod 3)}

def L (C : FreeChart G n (ZMod 3 × ZMod 3)) (i : Fin 3) : Finset V :=
  fixedFinset (C.act (lineDir i))

omit [DecidableRel G.Adj] in
theorem mem_L (i : Fin 3) (v : V) : v ∈ L C i ↔ C.act (lineDir i) v = v := by
  simp [L, fixedFinset]

omit [DecidableRel G.Adj] in
theorem act_mem_L (i : Fin 3) (c : ZMod 3 × ZMod 3) (v : V) (hv : v ∈ L C i) :
    C.act c v ∈ L C i := by
  rw [mem_L] at hv ⊢
  rw [C.act_comm, hv]

omit [DecidableRel G.Adj] in
theorem free_neg (h : LineSetup C) : fixedFinset (C.act (-(0, 1))) = ∅ := by
  rw [C.act_neg, fixedFinset_inv_eq]
  exact h.free

omit [DecidableRel G.Adj] in
theorem not_fixed (h : LineSetup C) (c : ZMod 3 × ZMod 3)
    (hc : c = (0, 1) ∨ c = -(0, 1)) (v : V) : C.act c v ≠ v := by
  intro hv
  have hmem : v ∈ fixedFinset (C.act c) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  rcases hc with rfl | rfl
  · rw [h.free] at hmem
    exact Finset.notMem_empty v hmem
  · rw [h.free_neg] at hmem
    exact Finset.notMem_empty v hmem

omit [DecidableRel G.Adj] in
theorem disjoint (h : LineSetup C) (i j : Fin 3) (hij : i ≠ j) (v : V) (hi : v ∈ L C i)
    (hj : v ∈ L C j) : False := by
  rw [mem_L] at hi hj
  exact h.not_fixed _ (lineDir_sub i j hij) v (C.act_sub_fixed _ _ v hi hj)

omit [DecidableRel G.Adj] in
theorem mem_rest_iff (h : LineSetup C) (v : V) : v ∈ C.rest ↔ ∃ i : Fin 3, v ∈ L C i := by
  rw [h.rest]
  constructor
  · rintro ⟨c, hc, hcv⟩
    rcases plane_cases c hc with hd | ⟨i, rfl | rfl⟩
    · exact (h.not_fixed c hd v hcv).elim
    · exact ⟨i, (mem_L i v).mpr hcv⟩
    · refine ⟨i, (mem_L i v).mpr ?_⟩
      have h2 := C.act_neg_act (-lineDir i) v
      rw [hcv, neg_neg] at h2
      exact h2
  · rintro ⟨i, hi⟩
    exact ⟨lineDir i, lineDir_ne_zero i, (mem_L i v).mp hi⟩

omit [DecidableRel G.Adj] in
theorem rest_filter_card (h : LineSetup C) (p : V → Prop) [DecidablePred p] :
    (C.rest.filter p).card = ∑ i : Fin 3, ((L C i).filter p).card := by
  have hrest : C.rest = (Finset.univ : Finset (Fin 3)).biUnion (L C) := by
    ext v
    simp only [h.mem_rest_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [hrest, Finset.filter_biUnion, Finset.card_biUnion]
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
  exact h.disjoint i j hij v (Finset.mem_filter.mp hvi).1 (Finset.mem_filter.mp hvj).1

omit [DecidableRel G.Adj] in
theorem card_rest (h : LineSetup C) : C.rest.card = 9 := by
  have h1 := h.rest_filter_card fun _ => True
  simp only [Finset.filter_true_of_mem, implies_true] at h1
  rw [h1]
  have h2 : ∀ i : Fin 3, (L C i).card = 3 := h.line
  simp [h2]

omit [DecidableRel G.Adj] in
theorem orbit (h : LineSetup C) (i : Fin 3) (x y : V) (hx : x ∈ L C i) (hy : y ∈ L C i) :
    ∃ l : ZMod 3, C.act (0, l) x = y := by
  have hinj : Function.Injective fun l : ZMod 3 => C.act (0, l) x := by
    intro l l' hl
    by_contra hne
    have hl' : C.act (0, l) x = C.act (0, l') x := hl
    have hfix : C.act ((0, l) - (0, l')) x = x := by
      have h1 : C.act (-(0, l')) (C.act (0, l) x) = x := by
        rw [hl', C.act_neg_act]
      rw [sub_eq_add_neg, add_comm, C.act_add, SimpleGraph.Aut.mul_apply]
      exact h1
    exact h.not_fixed _ (zmod_sub_cases l l' hne) x hfix
  have hsub : (Finset.univ.image fun l : ZMod 3 => C.act (0, l) x) ⊆ L C i := by
    intro v hv
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hv
    exact act_mem_L i _ x hx
  have hcard : (Finset.univ.image fun l : ZMod 3 => C.act (0, l) x).card = 3 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact (h.line i).le)
  rw [← heq] at hy
  obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hy
  exact ⟨l, hl⟩

theorem clique (h : LineSetup C) (hG : IsConway99 G) (i : Fin 3) (x y : V) (hx : x ∈ L C i)
    (hy : y ∈ L C i) (hxy : x ≠ y) : G.Adj x y := by
  have h3 : (fixedFinset (C.act (lineDir i))).card = 3 := h.line i
  exact adj_of_fixed_of_pow_three hG (C.act (lineDir i)) (C.act_cube (lineDir i)) (le_of_eq h3)
    ((mem_L i x).mp hx) ((mem_L i y).mp hy) hxy

theorem no_cross (h : LineSetup C) (hG : IsConway99 G) (i j : Fin 3) (hij : i ≠ j) (x y : V)
    (hx : x ∈ L C i) (hy : y ∈ L C j) : ¬ G.Adj x y := by
  intro hadj
  have hx' := (mem_L i x).mp hx
  have hy1 : C.act (lineDir i) y ∈ L C j := act_mem_L j _ y hy
  have hne : C.act (lineDir i) y ≠ y := fun e => h.disjoint i j hij y ((mem_L i y).mpr e) hy
  have hadj1 : G.Adj x (C.act (lineDir i) y) := by
    have := (C.act (lineDir i)).map_rel_iff.mpr hadj
    rwa [hx'] at this
  have hyy : G.Adj y (C.act (lineDir i) y) := h.clique hG j _ _ hy hy1 (Ne.symm hne)
  have hy2 : C.act (lineDir i) (C.act (lineDir i) y) ∈ L C j := act_mem_L j _ _ hy1
  have hne2 : C.act (lineDir i) (C.act (lineDir i) y) ≠ y := by
    intro e
    have hcube := C.act_cube (lineDir i)
    have h3 : (C.act (lineDir i) ^ 3) y = C.act (lineDir i) y := by
      rw [pow_succ', pow_two, SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.mul_apply, e]
    rw [hcube] at h3
    exact hne h3.symm
  have hne3 : C.act (lineDir i) (C.act (lineDir i) y) ≠ C.act (lineDir i) y := fun e =>
    hne ((C.act (lineDir i)).toEquiv.injective e)
  have hcard := hG.card_commonNeighborFinset_adj hyy
  have hsub : ({x, C.act (lineDir i) (C.act (lineDir i) y)} : Finset V) ⊆
      G.commonNeighborFinset y (C.act (lineDir i) y) := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [SimpleGraph.mem_commonNeighborFinset]
    rcases hv with rfl | rfl
    · exact ⟨(G.adj_comm _ _).mp hadj, (G.adj_comm _ _).mp hadj1⟩
    · exact ⟨h.clique hG j _ _ hy hy2 (Ne.symm hne2), h.clique hG j _ _ hy1 hy2 (Ne.symm hne3)⟩
  have hxne : x ≠ C.act (lineDir i) (C.act (lineDir i) y) := fun e =>
    h.disjoint i j hij x hx (e ▸ hy2)
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hxne, hcard] at this
  omega

def B (C : FreeChart G n (ZMod 3 × ZMod 3)) (a : Fin n) (i : Fin 3) : ℕ :=
  ((L C i).filter fun w => G.Adj (C.Ψ (a, 0)) w).card

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem adj_act_neg (a : Fin n) (t : ZMod 3 × ZMod 3) (w : V) :
    G.Adj (C.Ψ (a, t)) w ↔ G.Adj (C.Ψ (a, 0)) (C.act (-t) w) := by
  have h1 := (C.act (-t)).map_rel_iff (a := C.Ψ (a, t)) (b := w)
  rw [C.shift, add_neg_cancel] at h1
  exact h1.symm

theorem card_filter_shift (a : Fin n) (i : Fin 3) (t : ZMod 3 × ZMod 3) :
    ((L C i).filter fun w => G.Adj (C.Ψ (a, t)) w).card = B C a i := by
  unfold B
  refine Finset.card_bij (fun w _ => C.act (-t) w) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨act_mem_L i _ w hw.1, (adj_act_neg a t w).mp hw.2⟩
  · intro w₁ _ w₂ _ e
    exact (C.act (-t)).toEquiv.injective e
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨C.act t u, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨act_mem_L i _ u hu.1, ?_⟩
      rw [adj_act_neg, C.act_neg_act]
      exact hu.2
    · exact C.act_neg_act t u

omit [DecidableRel G.Adj] in
theorem ne_of_mem_L (i : Fin 3) (w : V) (hw : w ∈ L C i) (h : LineSetup C)
    (x : Fin n × (ZMod 3 × ZMod 3)) : C.Ψ x ≠ w :=
  (C.mem_rest w).mp ((h.mem_rest_iff w).mpr ⟨i, hw⟩) x

theorem B_le_one (h : LineSetup C) (hG : IsConway99 G) (a : Fin n) (i : Fin 3) :
    B C a i ≤ 1 := by
  by_contra hcon
  have h2 : 1 < ((L C i).filter fun w => G.Adj (C.Ψ (a, 0)) w).card := by
    unfold B at hcon
    omega
  obtain ⟨w, hw, w', hw', hne⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hw hw'
  have hcard2 : ({w, w'} : Finset V).card < (L C i).card := by
    have h3 : (L C i).card = 3 := h.line i
    rw [Finset.card_pair hne, h3]
    norm_num
  obtain ⟨u, hu, hunot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hunot
  have hadj := h.clique hG i w w' hw.1 hw'.1 hne
  have hcard := hG.card_commonNeighborFinset_adj hadj
  have hsub : ({C.Ψ (a, 0), u} : Finset V) ⊆ G.commonNeighborFinset w w' := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [SimpleGraph.mem_commonNeighborFinset]
    rcases hv with rfl | rfl
    · exact ⟨(G.adj_comm _ _).mp hw.2, (G.adj_comm _ _).mp hw'.2⟩
    · exact ⟨h.clique hG i w v hw.1 hu (Ne.symm hunot.1),
        h.clique hG i w' v hw'.1 hu (Ne.symm hunot.2)⟩
  have hvu : C.Ψ (a, 0) ≠ u := ne_of_mem_L i u hu h (a, 0)
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hvu, hcard] at this
  omega

theorem row (h : LineSetup C) (hG : IsConway99 G) (a : Fin n) :
    ∑ b, C.R a b + ∑ i : Fin 3, B C a i = 14 := by
  have h1 := C.sum_R hG a
  unfold FreeChart.restNb at h1
  rw [h.rest_filter_card] at h1
  exact h1

def N (C : FreeChart G n (ZMod 3 × ZMod 3)) (a : Fin n) (w : V) : ℕ :=
  (univ.filter fun t : ZMod 3 × ZMod 3 => G.Adj (C.Ψ (a, t)) w).card

omit [Fintype V] [DecidableEq V] in
theorem N_act (a : Fin n) (c : ZMod 3 × ZMod 3) (w : V) : N C a (C.act c w) = N C a w := by
  unfold N
  refine Finset.card_bij (fun t _ => t + -c) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := (C.act (-c)).map_rel_iff (a := C.Ψ (a, t)) (b := C.act c w)
    rw [C.shift, C.act_neg_act] at h1
    exact h1.mpr ht.2
  · intro t₁ _ t₂ _ e
    exact add_right_cancel e
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨u + c, ?_, by rw [add_neg_cancel_right]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := (C.act c).map_rel_iff (a := C.Ψ (a, u)) (b := w)
    rw [C.shift] at h1
    exact h1.mpr hu.2

theorem sum_N (a : Fin n) (i : Fin 3) : ∑ w ∈ L C i, N C a w = 9 * B C a i := by
  unfold N
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ t : ZMod 3 × ZMod 3,
      ∑ w ∈ L C i, (if G.Adj (C.Ψ (a, t)) w then 1 else 0) = B C a i := by
    intro t
    rw [← Finset.card_filter]
    exact card_filter_shift a i t
  rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, smul_eq_mul]

theorem N_eq (h : LineSetup C) (a : Fin n) (i : Fin 3) (w : V) (hw : w ∈ L C i) :
    N C a w = 3 * B C a i := by
  have h1 := sum_N (C := C) a i
  have h2 : ∑ u ∈ L C i, N C a u = ∑ _u ∈ L C i, N C a w := by
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨l, hl⟩ := h.orbit i w u hw hu
    rw [← hl, N_act]
  have h3 : (L C i).card = 3 := h.line i
  rw [h2, Finset.sum_const, h3, smul_eq_mul] at h1
  omega

theorem quad (h : LineSetup C) (hG : IsConway99 G) (a b : Fin n) :
    ∑ c, C.R a c * C.R b c + C.R a b + 3 * ∑ i : Fin 3, B C a i * B C b i =
      18 + if a = b then 12 else 0 := by
  have h1 := C.quadratic hG a b
  simp only [Fintype.card_prod, ZMod.card] at h1
  have h2 : ∑ t : ZMod 3 × ZMod 3, C.restCommon a b t =
      3 * ∑ i : Fin 3, B C a i * B C b i := by
    unfold FreeChart.restCommon
    simp_rw [h.rest_filter_card]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hw : ∀ w ∈ L C i, ∑ t : ZMod 3 × ZMod 3,
        (if G.Adj (C.Ψ (a, 0)) w ∧ G.Adj (C.Ψ (b, t)) w then 1 else 0) =
          (if G.Adj (C.Ψ (a, 0)) w then 1 else 0) * (3 * B C b i) := by
      intro w hw
      by_cases hp : G.Adj (C.Ψ (a, 0)) w
      · simp only [hp, true_and, ↓reduceIte, one_mul]
        rw [← Finset.card_filter]
        exact h.N_eq b i w hw
      · simp [hp]
    rw [Finset.sum_congr rfl hw, ← Finset.sum_mul, ← Finset.card_filter]
    change B C a i * (3 * B C b i) = 3 * (B C a i * B C b i)
    ring
  rw [h2] at h1
  omega

omit [DecidableRel G.Adj] in
theorem nonempty_L (h : LineSetup C) (i : Fin 3) : (L C i).Nonempty := by
  refine Finset.card_pos.mp ?_
  have h3 : (L C i).card = 3 := h.line i
  omega

theorem colB (h : LineSetup C) (hG : IsConway99 G) (i : Fin 3) : ∑ a, B C a i = 4 := by
  obtain ⟨w, hw⟩ := h.nonempty_L i
  have hdeg := hG.degree_eq w
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at hdeg
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type] at hdeg
  have hrest : ∑ u ∈ C.rest, (if G.Adj w u then 1 else 0) = 2 := by
    rw [← Finset.card_filter, h.rest_filter_card, Finset.sum_eq_single i]
    · have : (L C i).filter (fun u => G.Adj w u) = (L C i).erase w := by
        ext u
        rw [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hu, hadj⟩
          exact ⟨fun e => G.not_adj_self w (e ▸ hadj), hu⟩
        · rintro ⟨hne, hu⟩
          exact ⟨hu, h.clique hG i w u hw hu (Ne.symm hne)⟩
      have h3 : (L C i).card = 3 := h.line i
      rw [this, Finset.card_erase_of_mem hw, h3]
    · intro j _ hji
      rw [Finset.card_eq_zero]
      refine Finset.filter_eq_empty_iff.mpr fun u hu hadj => ?_
      exact h.no_cross hG i j (Ne.symm hji) w u hw hu hadj
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hreg : ∑ a : Fin n, ∑ t : ZMod 3 × ZMod 3,
      (if G.Adj w (C.Ψ (a, t)) then 1 else 0) = 3 * ∑ a, B C a i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← h.N_eq a i w hw]
    unfold N
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [G.adj_comm w]
  rw [hrest, hreg] at hdeg
  omega

theorem sum_adj_eq_N (h : LineSetup C) (a : Fin n) (i : Fin 3) (w : V) (hw : w ∈ L C i) :
    ∑ t : ZMod 3 × ZMod 3, (if G.Adj w (C.Ψ (a, t)) then 1 else 0) = 3 * B C a i := by
  rw [← h.N_eq a i w hw]
  unfold N
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [G.adj_comm w]

theorem pairB (h : LineSetup C) (hG : IsConway99 G) (i j : Fin 3) (hij : i ≠ j) :
    ∑ a, B C a i * B C a j = 2 := by
  obtain ⟨w, hw⟩ := h.nonempty_L i
  have hcn : ∀ w' ∈ L C j, (G.commonNeighborFinset w w').card = 2 := fun w' hw' =>
    hG.card_commonNeighborFinset_not_adj (fun e => h.disjoint i j hij w hw (e ▸ hw'))
      (h.no_cross hG i j hij w w' hw hw')
  have h3 : (L C j).card = 3 := h.line j
  have hsum : ∑ w' ∈ L C j, (G.commonNeighborFinset w w').card = 6 := by
    rw [Finset.sum_congr rfl hcn, Finset.sum_const, h3, smul_eq_mul]
  have hexp : ∀ w' ∈ L C j, (G.commonNeighborFinset w w').card =
      ∑ a : Fin n, ∑ t : ZMod 3 × ZMod 3,
        (if G.Adj w (C.Ψ (a, t)) then 1 else 0) * (if G.Adj w' (C.Ψ (a, t)) then 1 else 0) := by
    intro w' hw'
    have hset : G.commonNeighborFinset w w' = univ.filter fun x => G.Adj w x ∧ G.Adj w' x := by
      ext x
      simp
    rw [hset, Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]
    have hrest0 : ∑ u ∈ C.rest, (if G.Adj w u ∧ G.Adj w' u then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain ⟨k, hk⟩ := (h.mem_rest_iff u).mp hu
      have hnot : ¬ (G.Adj w u ∧ G.Adj w' u) := by
        rintro ⟨h1, h2⟩
        by_cases hki : k = i
        · subst hki
          exact h.no_cross hG j k (Ne.symm hij) w' u hw' hk h2
        · exact h.no_cross hG i k (Ne.symm hki) w u hw hk h1
      simp [hnot]
    rw [hrest0, zero_add]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : G.Adj w (C.Ψ (a, t)) <;> by_cases h2 : G.Adj w' (C.Ψ (a, t)) <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm] at hsum
  have hinner : ∀ a : Fin n, ∑ w' ∈ L C j, ∑ t : ZMod 3 × ZMod 3,
      (if G.Adj w (C.Ψ (a, t)) then 1 else 0) * (if G.Adj w' (C.Ψ (a, t)) then 1 else 0) =
        3 * (B C a i * B C a j) := by
    intro a
    rw [Finset.sum_comm]
    have ht : ∀ t : ZMod 3 × ZMod 3, ∑ w' ∈ L C j,
        (if G.Adj w (C.Ψ (a, t)) then 1 else 0) * (if G.Adj w' (C.Ψ (a, t)) then 1 else 0) =
          (if G.Adj w (C.Ψ (a, t)) then 1 else 0) * B C a j := by
      intro t
      rw [← Finset.mul_sum]
      congr 1
      rw [← card_filter_shift (C := C) a j t, Finset.card_filter]
      refine Finset.sum_congr rfl fun w' _ => ?_
      simp only [G.adj_comm w']
    rw [Finset.sum_congr rfl fun t _ => ht t, ← Finset.sum_mul, h.sum_adj_eq_N a i w hw]
    ring
  rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.mul_sum] at hsum
  omega

theorem cross (h : LineSetup C) (hG : IsConway99 G) (a : Fin n) (i : Fin 3) :
    ∑ c, C.R a c * B C c i + 3 * B C a i = 6 := by
  have h3 : (L C i).card = 3 := h.line i
  have hcn : ∀ w ∈ L C i, (G.commonNeighborFinset (C.Ψ (a, 0)) w).card +
      (if G.Adj (C.Ψ (a, 0)) w then 1 else 0) = 2 := by
    intro w hw
    have h1 := OrbitChart.card_common_add_adj hG (C.Ψ (a, 0)) w
    have hne : C.Ψ (a, 0) ≠ w := ne_of_mem_L i w hw h (a, 0)
    simp only [hne, ↓reduceIte, add_zero] at h1
    exact h1
  have hsum := Finset.sum_congr (s₁ := L C i) rfl hcn
  rw [Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.card_filter] at hsum
  have hexp : ∀ w ∈ L C i, (G.commonNeighborFinset (C.Ψ (a, 0)) w).card =
      ((L C i).filter fun u => G.Adj (C.Ψ (a, 0)) u ∧ G.Adj w u).card +
      ∑ c : Fin n, ∑ t : ZMod 3 × ZMod 3,
        (if t ∈ C.S a c then 1 else 0) * (if G.Adj w (C.Ψ (c, t)) then 1 else 0) := by
    intro w hw
    have hset : G.commonNeighborFinset (C.Ψ (a, 0)) w =
        univ.filter fun x => G.Adj (C.Ψ (a, 0)) x ∧ G.Adj w x := by
      ext x
      simp
    rw [hset, Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]
    congr 1
    · rw [← Finset.card_filter, h.rest_filter_card, Finset.sum_eq_single i]
      · intro k _ hki
        rw [Finset.card_eq_zero]
        refine Finset.filter_eq_empty_iff.mpr fun u hu hadj => ?_
        exact h.no_cross hG i k (Ne.symm hki) w u hw hu hadj.2
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
      have e1 : G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ↔ t ∈ C.S a c := (C.mem_S a c t).symm
      by_cases h1 : t ∈ C.S a c <;> by_cases h2 : G.Adj w (C.Ψ (c, t)) <;> simp [h1, h2, e1]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib] at hsum
  have hline : ∑ w ∈ L C i,
      ((L C i).filter fun u => G.Adj (C.Ψ (a, 0)) u ∧ G.Adj w u).card = 2 * B C a i := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hu : ∀ u ∈ L C i, ∑ w ∈ L C i,
        (if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj w u then 1 else 0) =
          (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) * 2 := by
      intro u hu
      by_cases hp : G.Adj (C.Ψ (a, 0)) u
      · simp only [hp, true_and, ↓reduceIte, one_mul]
        rw [← Finset.card_filter]
        have : (L C i).filter (fun w => G.Adj w u) = (L C i).erase u := by
          ext w
          rw [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hw, hadj⟩
            exact ⟨fun e => G.not_adj_self u (e ▸ hadj), hw⟩
          · rintro ⟨hne, hw⟩
            exact ⟨hw, h.clique hG i w u hw hu hne⟩
        rw [this, Finset.card_erase_of_mem hu, h3]
      · simp [hp]
    rw [Finset.sum_congr rfl hu, ← Finset.sum_mul, ← Finset.card_filter]
    change B C a i * 2 = 2 * B C a i
    ring
  have hreg : ∑ w ∈ L C i, ∑ c : Fin n, ∑ t : ZMod 3 × ZMod 3,
      (if t ∈ C.S a c then 1 else 0) * (if G.Adj w (C.Ψ (c, t)) then 1 else 0) =
        ∑ c, C.R a c * B C c i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    have ht : ∀ t : ZMod 3 × ZMod 3, ∑ w ∈ L C i,
        (if t ∈ C.S a c then 1 else 0) * (if G.Adj w (C.Ψ (c, t)) then 1 else 0) =
          (if t ∈ C.S a c then 1 else 0) * B C c i := by
      intro t
      rw [← Finset.mul_sum]
      congr 1
      rw [← card_filter_shift (C := C) c i t, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [G.adj_comm w]
    rw [Finset.sum_congr rfl fun t _ => ht t, ← Finset.sum_mul, FreeChart.sum_boole_mem]
    rfl
  have hB : ((L C i).filter fun w => G.Adj (C.Ψ (a, 0)) w).card = B C a i := rfl
  rw [hline, hreg, hB] at hsum
  simp only [smul_eq_mul] at hsum
  omega

theorem fixed_add_moved (h : LineSetup C) (hG : IsConway99 G) (c : ZMod 3 × ZMod 3)
    (hc : c ≠ 0) :
    (C.rest.filter fun w => G.Adj w (C.act c w)).card + (fixedFinset (C.act c)).card = 9 := by
  have h1 : fixedFinset (C.act c) = C.rest.filter fun w => C.act c w = w := by
    ext w
    simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      exact ⟨(h.rest w).mpr ⟨c, hc, hw⟩, hw⟩
    · intro hw
      exact hw.2
  have h2 : (C.rest.filter fun w => G.Adj w (C.act c w)) =
      C.rest.filter fun w => ¬ C.act c w = w := by
    refine Finset.filter_congr fun w hw => ?_
    obtain ⟨i, hi⟩ := (h.mem_rest_iff w).mp hw
    constructor
    · intro hadj e
      rw [e] at hadj
      exact G.not_adj_self w hadj
    · intro hne
      exact h.clique hG i w _ hi (act_mem_L i c w hi) (Ne.symm hne)
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, h.card_rest]

theorem count_mod (h : LineSetup C) (hG : IsConway99 G) (c : ZMod 3 × ZMod 3) (hc : c ≠ 0) :
    (∑ a : Fin n, (if c ∈ C.S a a then 1 else 0)) % 7 =
      if c = (0, 1) ∨ c = -(0, 1) then 1 else 0 := by
  obtain ⟨m, hm⟩ := C.trace_count hG c
  have h9 := h.fixed_add_moved hG c hc
  rcases plane_cases c hc with hd | ⟨i, hi⟩
  · have hf : (fixedFinset (C.act c)).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun v hv =>
        h.not_fixed c hd v (Finset.mem_filter.mp hv).2
    rw [ite_eq_left hd]
    omega
  · have hf : (fixedFinset (C.act c)).card = 3 := by
      rcases hi with rfl | rfl
      · exact h.line i
      · rw [C.act_neg, fixedFinset_inv_eq]
        exact h.line i
    have hnd : ¬ (c = (0, 1) ∨ c = -(0, 1)) := by
      rcases hi with rfl | rfl
      · exact lineDir_not_free i
      · exact neg_lineDir_not_free i
    rw [ite_eq_right hnd]
    omega

theorem trace_mod (h : LineSetup C) (hG : IsConway99 G) : (∑ a : Fin n, C.R a a) % 7 = 2 := by
  have h1 : ∑ a : Fin n, C.R a a =
      ∑ c : ZMod 3 × ZMod 3, ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (FreeChart.sum_boole_mem (C.S a a)).symm
  have h2 : ∀ c : ZMod 3 × ZMod 3,
      (∑ a : Fin n, (if c ∈ C.S a a then 1 else 0)) % 7 =
        if c = 0 then 0 else if c = (0, 1) ∨ c = -(0, 1) then 1 else 0 := by
    intro c
    by_cases h0 : c = 0
    · subst h0
      have : ∑ a : Fin n, (if (0 : ZMod 3 × ZMod 3) ∈ C.S a a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have := C.zero_notMem_S a
          simp [this]
      rw [this]
      rfl
    · rw [ite_eq_right h0]
      exact h.count_mod hG c h0
  rw [h1, Finset.sum_nat_mod, Finset.sum_congr rfl fun c _ => h2 c]
  decide

theorem card_orbits (h : LineSetup C) (hG : IsConway99 G) : n = 10 := by
  have h1 := C.card_eq
  rw [hG.card_eq, h.card_rest] at h1
  simp only [Fintype.card_prod, ZMod.card] at h1
  omega

end LineSetup

end PlaneLines

end Conway99
