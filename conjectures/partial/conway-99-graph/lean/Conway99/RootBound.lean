module

public import Conway99.RootFrames

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure ZeroConfig (G : SimpleGraph V) [DecidableRel G.Adj] (b : Fin 4 → V → ℤ) (o x y : V)
    (R : Fin 4 → Fin 4 → V) : Prop where
  frame : RootFrame G b
  zero : ∀ i, b i o = 0
  far : ∀ i, farIndicator G (b i) o = 0
  pos : ∀ i, b i x = 1
  neg : ∀ i, b i y = -1
  adjx : G.Adj o x
  adjy : G.Adj o y
  rest : ∀ v, v ≠ o → v ≠ x → v ≠ y → frameFar G b v = 0 →
    frameWeight b v = 1 ∨ frameWeight b v = 2
  arc : ∀ i j, i ≠ j → b i (R i j) = 1 ∧ b j (R i j) = -1
  arc_unique : ∀ i j u, i ≠ j → b i u = 1 → b j u = -1 → u = R i j

theorem fin_four_sum {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (f : Fin 4 → ℕ) :
    ∑ m ∈ univ.erase i, f m = f j + f k + f l := by
  have h : (univ : Finset (Fin 4)).erase i = {j, k, l} := by
    revert i j k l
    decide
  rw [h, Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl, add_assoc]

theorem fin_four_cases {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (m : Fin 4) : m = i ∨ m = j ∨ m = k ∨ m = l := by
  revert i j k l m
  decide

def link (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ := if G.Adj u v then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem link_eq_one {u v : V} : link G u v = 1 ↔ G.Adj u v := by
  unfold link
  split_ifs with h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem link_eq_zero {u v : V} : link G u v = 0 ↔ ¬ G.Adj u v := by
  unfold link
  split_ifs with h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem link_le_one (u v : V) : link G u v ≤ 1 := by
  unfold link
  split_ifs <;> norm_num

namespace ZeroConfig

variable {b : Fin 4 → V → ℤ} {o x y : V} {R : Fin 4 → Fin 4 → V}

omit [DecidableEq V] in
theorem dual (C : ZeroConfig G b o x y R) :
    ZeroConfig G (fun i => -b i) o y x fun i j => R j i where
  frame := by
    have h := C.frame.flip (fun _ => -1) (fun _ => Or.inr rfl)
    have h2 : (fun (i : Fin 4) (v : V) => (-1 : ℤ) * b i v) = fun i => -b i := by
      funext i v
      simp
    rwa [h2] at h
  zero i := by simp [C.zero i]
  far i := by
    rw [(C.frame.root i).farIndicator_neg]
    exact C.far i
  pos i := by simp [C.neg i]
  neg i := by simp [C.pos i]
  adjx := C.adjy
  adjy := C.adjx
  rest v h1 h2 h3 h4 := by
    have h5 : frameFar G (fun i => -b i) v = frameFar G b v :=
      Finset.sum_congr rfl fun i _ => by rw [(C.frame.root i).farIndicator_neg]
    have h6 : frameWeight (fun i => -b i) v = frameWeight b v :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [h6]
    exact C.rest v h1 h3 h2 (by rwa [h5] at h4)
  arc i j hij := by
    have h := C.arc j i hij.symm
    simp [h.1, h.2]
  arc_unique i j u hij h1 h2 := by
    refine C.arc_unique j i u hij.symm ?_ ?_
    · simpa using h2
    · simp only [Pi.neg_apply] at h1
      omega

theorem not_adj_pos (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i : Fin 4} {u v : V}
    (hu : b i u = 1) (hv : b i v = 1) : ¬ G.Adj u v :=
  (C.frame.root i).neg.not_adj hG (by simp [hu]) (by simp [hv])

theorem not_adj_neg (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i : Fin 4} {u v : V}
    (hu : b i u = -1) (hv : b i v = -1) : ¬ G.Adj u v :=
  (C.frame.root i).not_adj hG hu hv

theorem common_of_pos (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i : Fin 4} {u v w : V}
    (huv : u ≠ v) (hu : b i u = 1) (hv : b i v = 1) (hwu : G.Adj w u) (hwv : G.Adj w v) :
    b i w = -1 := by
  have h := (C.frame.root i).neg.common_neighbor hG huv (by simp [hu]) (by simp [hv]) hwu hwv
  simp only [Pi.neg_apply] at h
  omega

theorem card_neg_nbrs (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i : Fin 4} {v : V}
    (hv : b i v = 1) : (univ.filter fun u => G.Adj v u ∧ b i u = -1).card = 4 := by
  have h := ((C.frame.root i).negSum_values hG).1 v hv
  rw [neighborSum_negPart_card hG (C.frame.root i)] at h
  exact_mod_cast h

theorem far_of_ne (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i : Fin 4} {v : V}
    (hv : b i v ≠ 0) : frameFar G b v = 0 ∧ ∀ j, farIndicator G (b j) v = 0 := by
  rcases C.frame.far_cases hG v with h | ⟨j, h, -, -⟩
  · exact h
  · exact absurd (C.frame.far_zero hG h i) hv

omit [DecidableEq V] in
theorem arc_ne (C : ZeroConfig G b o x y R) {i j : Fin 4} (hij : i ≠ j) :
    R i j ≠ o ∧ R i j ≠ x ∧ R i j ≠ y := by
  have h := C.arc i j hij
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rw [e, C.zero i] at h
    omega
  · rw [e, C.pos j] at h
    omega
  · rw [e, C.neg i] at h
    omega

theorem arc_other (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k : Fin 4}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : b k (R i j) = 0 := by
  have h := C.arc i j hij
  have h1 := C.arc_ne hij
  have h2 := C.rest (R i j) h1.1 h1.2.1 h1.2.2 (C.far_of_ne hG (i := i) (by omega)).1
  by_contra hk
  have h3 : b k (R i j) ^ 2 = 1 :=
    (C.frame.sq_mem hG k (R i j)).resolve_left (pow_ne_zero 2 hk)
  have h4 : ∑ m ∈ ({i, j, k} : Finset (Fin 4)), b m (R i j) ^ 2 ≤ frameWeight b (R i j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => sq_nonneg _
  rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hkj.symm, h.1, h.2, h3] at h4
  norm_num at h4
  omega

theorem arc_inj (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i k l : Fin 4}
    (hk : k ≠ i) (hl : l ≠ i) (h : R k i = R l i) : k = l := by
  by_contra hkl
  have h1 := C.arc_other hG hk (Ne.symm hkl) hl
  rw [h, (C.arc l i hl).1] at h1
  omega

theorem far_block (C : ZeroConfig G b o x y R) (hG : IsConway99 G) (i : Fin 4) :
    (univ.filter fun u => b i u = -1 ∧ ¬ G.Adj x u) =
      (univ.erase i).image fun k => R k i := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    have hki := Finset.ne_of_mem_erase hk
    have h := C.arc k i hki
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2, C.not_adj_pos hG (C.pos k) h.1⟩
  · rw [Finset.card_image_of_injOn]
    · have h1 := (C.frame.root i).card_neg hG
      have h2 := C.card_neg_nbrs hG (C.pos i)
      have h3 := Finset.card_filter_add_card_filter_not (s := univ.filter fun u => b i u = -1)
        (fun u => G.Adj x u)
      rw [h1, Finset.filter_filter, Finset.filter_filter] at h3
      have h4 : (univ.filter fun u => b i u = -1 ∧ G.Adj x u) =
          univ.filter fun u => G.Adj x u ∧ b i u = -1 :=
        Finset.filter_congr fun u _ => and_comm
      rw [h4, h2] at h3
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    · intro k hk l hl h
      exact C.arc_inj hG (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase hl) h

theorem count_block (C : ZeroConfig G b o x y R) (hG : IsConway99 G) (i : Fin 4) (r : V) :
    (univ.filter fun u => G.Adj r u ∧ b i u = -1 ∧ ¬ G.Adj x u).card =
      ∑ k ∈ univ.erase i, link G r (R k i) := by
  have h1 : (univ.filter fun u => G.Adj r u ∧ b i u = -1 ∧ ¬ G.Adj x u) =
      ((univ.erase i).image fun k => R k i).filter fun u => G.Adj r u := by
    rw [← C.far_block hG i, Finset.filter_filter]
    exact Finset.filter_congr fun u _ => by tauto
  rw [h1, Finset.card_filter, Finset.sum_image]
  · rfl
  · intro k hk l hl h
    exact C.arc_inj hG (Finset.ne_of_mem_erase hk) (Finset.ne_of_mem_erase hl) h

theorem chain_sum (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    link G (R i j) (R j i) + link G (R i j) (R k i) + link G (R i j) (R l i) = 2 := by
  have h := C.arc i j hij
  have hne := (C.arc_ne hij).2.1
  have h1 := C.count_block hG i (R i j)
  rw [fin_four_sum hij hik hil hjk hjl hkl] at h1
  rw [← h1]
  have h2 := C.card_neg_nbrs hG h.1
  have h3 := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun u => G.Adj (R i j) u ∧ b i u = -1) (fun u => G.Adj x u)
  rw [h2, Finset.filter_filter, Finset.filter_filter] at h3
  have h4 : (univ.filter fun u => (G.Adj (R i j) u ∧ b i u = -1) ∧ G.Adj x u) =
      G.commonNeighborFinset (R i j) x := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_commonNeighborFinset]
    constructor
    · rintro ⟨⟨h5, -⟩, h6⟩
      exact ⟨h5, h6⟩
    · rintro ⟨h5, h6⟩
      exact ⟨⟨h5, C.common_of_pos hG hne h.1 (C.pos i) (G.symm h5) (G.symm h6)⟩, h6⟩
  rw [h4, hG.card_commonNeighborFinset_not_adj hne (C.not_adj_pos hG h.1 (C.pos i))] at h3
  have h5 : (univ.filter fun u => (G.Adj (R i j) u ∧ b i u = -1) ∧ ¬ G.Adj x u) =
      univ.filter fun u => G.Adj (R i j) u ∧ b i u = -1 ∧ ¬ G.Adj x u :=
    Finset.filter_congr fun u _ => and_assoc
  rw [h5] at h3
  omega

theorem cross_sum (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    link G (R i j) (R j k) + link G (R i j) (R l k) = 1 := by
  have h := C.arc i j hij
  have h1 := C.count_block hG k (R i j)
  rw [fin_four_sum hik.symm hjk.symm hkl hij hil hjl] at h1
  have h2 : link G (R i j) (R i k) = 0 :=
    link_eq_zero.mpr (C.not_adj_pos hG h.1 (C.arc i k hik).1)
  have hk0 := C.arc_other hG hij hik.symm hjk.symm
  have h3 : neighborSum G (negPart (b k)) (R i j) = 1 := by
    rw [(C.frame.root k).negSum_eq hG, (C.far_of_ne hG (i := i) (by omega)).2 k]
    simp [negPart, hk0]
  rw [neighborSum_negPart_card hG (C.frame.root k)] at h3
  have h4 : (univ.filter fun u => G.Adj (R i j) u ∧ b k u = -1 ∧ ¬ G.Adj x u) =
      univ.filter fun u => G.Adj (R i j) u ∧ b k u = -1 := by
    refine Finset.filter_congr fun u _ => ⟨fun h5 => ⟨h5.1, h5.2.1⟩, fun h5 => ⟨h5.1, h5.2, ?_⟩⟩
    intro h6
    have h7 := C.common_of_pos hG (C.arc_ne hij).2.1 h.1 (C.pos i) (G.symm h5.1) (G.symm h6)
    by_cases huy : u = y
    · subst huy
      exact C.not_adj_neg hG h.2 (C.neg j) h5.1
    · have h8 := (C.far_of_ne hG (i := i) (v := u) (by omega)).1
      have hq := root_quadrant hG (C.frame.root i).neg (C.frame.root k).neg (by
        simpa using C.frame.orth i k hik)
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hq
      have h9 : u ∈ univ.filter fun v => (-b i) v = 1 ∧ (-b k) v = 1 := by
        simp [h7, h5.2]
      have h10 : y ∈ univ.filter fun v => (-b i) v = 1 ∧ (-b k) v = 1 := by
        simp [C.neg i, C.neg k]
      rw [hq, Finset.mem_singleton] at h9 h10
      exact huy (h9.trans h10.symm)
  rw [h4] at h1
  have h5 : (univ.filter fun u => G.Adj (R i j) u ∧ b k u = -1).card = 1 := by exact_mod_cast h3
  omega

omit [Fintype V] [DecidableEq V] in
theorem link_comm (u v : V) : link G u v = link G v u := by
  unfold link
  simp only [G.adj_comm u v]

theorem arc_equations (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    link G (R i j) (R j i) + link G (R i j) (R k i) + link G (R i j) (R l i) = 2 ∧
    link G (R i j) (R j i) + link G (R i j) (R j k) + link G (R i j) (R j l) = 2 ∧
    link G (R i j) (R j k) + link G (R i j) (R l k) = 1 ∧
    link G (R i j) (R j l) + link G (R i j) (R k l) = 1 ∧
    link G (R i j) (R k i) + link G (R i j) (R k l) = 1 ∧
    link G (R i j) (R l i) + link G (R i j) (R l k) = 1 :=
  ⟨C.chain_sum hG hij hik hil hjk hjl hkl,
    C.dual.chain_sum hG hij.symm hjk hjl hik hil hkl,
    C.cross_sum hG hij hik hil hjk hjl hkl,
    C.cross_sum hG hij hil hik hjl hjk hkl.symm,
    C.dual.cross_sum hG hij.symm hjk hjl hik hil hkl,
    C.dual.cross_sum hG hij.symm hjl hjk hil hik hkl.symm⟩

theorem adj_two_common (hG : IsConway99 G) {u v w w' : V} (huv : G.Adj u v) (h1 : G.Adj u w)
    (h2 : G.Adj v w) (h3 : G.Adj u w') (h4 : G.Adj v w') : w = w' :=
  common_unique hG huv h1 h2 h3 h4

theorem no_reverse_aux (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h1 : link G (R i j) (R j i) = 1) (h2 : link G (R i j) (R k l) = 1) : False := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := C.arc_equations hG hij hik hil hjk hjl hkl
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ :=
    C.arc_equations hG hkl hik.symm hjk.symm hil.symm hjl.symm hij
  have h3 : link G (R k l) (R i j) = 1 := by rw [link_comm]; exact h2
  have n1 := link_le_one (G := G) (R k l) (R l k)
  have n2 := link_le_one (G := G) (R k l) (R i k)
  have n3 := link_le_one (G := G) (R k l) (R l j)
  have g1 : link G (R i j) (R j k) = 1 := by omega
  have g2 : link G (R i j) (R l i) = 1 := by omega
  have g3 : link G (R k l) (R j k) = 1 := by omega
  have g4 : link G (R k l) (R l i) = 1 := by omega
  rw [link_eq_one] at h2 g1 g2 g3 g4
  have h4 := adj_two_common hG h2 g1 g3 g2 g4
  have h5 := (C.arc j k hjk).1
  rw [h4, C.arc_other hG hil.symm hjl hij.symm] at h5
  norm_num at h5

theorem no_reverse (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    link G (R i j) (R j i) = 0 := by
  by_contra h
  have h1 : link G (R i j) (R j i) = 1 := by
    have := link_le_one (G := G) (R i j) (R j i)
    omega
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := C.arc_equations hG hij hik hil hjk hjl hkl
  rcases Nat.lt_or_ge 0 (link G (R i j) (R k l)) with h2 | h2
  · have := link_le_one (G := G) (R i j) (R k l)
    exact C.no_reverse_aux hG hij hik hil hjk hjl hkl h1 (by omega)
  · have := link_le_one (G := G) (R i j) (R l k)
    exact C.no_reverse_aux hG hij hil hik hjl hjk hkl.symm h1 (by omega)

theorem chain_adj (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    G.Adj (R i j) (R k i) ∧ G.Adj (R i j) (R j k) := by
  have h := C.no_reverse hG hij hik hil hjk hjl hkl
  obtain ⟨e1, e2, -, -, -, -⟩ := C.arc_equations hG hij hik hil hjk hjl hkl
  have n1 := link_le_one (G := G) (R i j) (R l i)
  have n2 := link_le_one (G := G) (R i j) (R j l)
  have n3 := link_le_one (G := G) (R i j) (R k i)
  have n4 := link_le_one (G := G) (R i j) (R j k)
  exact ⟨link_eq_one.mp (by omega), link_eq_one.mp (by omega)⟩

theorem adj_ends (C : ZeroConfig G b o x y R) (hG : IsConway99 G) : G.Adj x y := by
  by_contra hxy
  have hne : x ≠ y := by
    intro e
    have h1 := C.pos 0
    rw [e, C.neg 0] at h1
    omega
  have h1 := hG.card_commonNeighborFinset_not_adj hne hxy
  have h2 : G.commonNeighborFinset x y ⊆ {o} := by
    intro u hu
    rw [G.mem_commonNeighborFinset] at hu
    rw [Finset.mem_singleton]
    by_contra huo
    have hux : u ≠ x := (G.ne_of_adj hu.1).symm
    have huy : u ≠ y := (G.ne_of_adj hu.2).symm
    have hb : ∀ i, b i u = 0 := by
      intro i
      rcases (C.frame.root i).values hG u with h | h | h
      · exact h
      · exact absurd hu.1 (C.not_adj_pos hG (C.pos i) h)
      · exact absurd hu.2 (C.not_adj_neg hG (C.neg i) h)
    have hw : frameWeight b u = 0 := Finset.sum_eq_zero fun i _ => by rw [hb i]; norm_num
    rcases C.frame.far_cases hG u with ⟨h, -⟩ | ⟨i, h, -, -⟩
    · rcases C.rest u huo hux huy h with h3 | h3 <;> omega
    · refine (C.frame.root i).coclique hG (x := x) (y := u) ?_ ?_ hu.1
      · rw [(C.far_of_ne hG (i := i) (v := x) (by rw [C.pos i]; norm_num)).2 i]
        simp [posPart, C.pos i]
      · rw [h]
        simp [posPart, hb i]
  have h3 := Finset.card_le_card h2
  rw [h1, Finset.card_singleton] at h3
  omega

theorem card_pos_far (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {a c : Fin 4} {t : V}
    (ht : farIndicator G (b a) t = 1) :
    ((univ.filter fun u => G.Adj t u ∧ b c u = 1).card : ℤ) = 1 - farIndicator G (b c) t := by
  have h1 := (C.frame.root c).eigen.neighborSum_negPart t
  have h2 := C.frame.far_zero hG ht c
  rw [(C.frame.root c).negSum_eq hG, neighborSum_posPart_card hG (C.frame.root c), h2] at h1
  simp only [negPart, h2] at h1
  norm_num at h1
  linarith

theorem common_reverse (C : ZeroConfig G b o x y R) (hG : IsConway99 G) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) {t : V}
    (hto : G.Adj t o) (htr : G.Adj t (R i j)) (hl : farIndicator G (b l) t = 1) :
    G.Adj t (R j i) := by
  have hb := C.frame.far_zero hG hl
  have hbt : ∀ c, b c t ≠ 1 := fun c => by rw [hb c]; norm_num
  have hsum := C.frame.adj_sum_far hG hl
  have htx : ¬ G.Adj t x := by
    intro h
    have h1 := common_unique hG C.adjx (G.symm hto) (G.symm h) C.adjy (C.adj_ends hG)
    have h2 := hb 0
    rw [h1, C.neg 0] at h2
    norm_num at h2
  have hty : ¬ G.Adj t y := by
    intro h
    have h1 := common_unique hG C.adjy (G.symm hto) (G.symm h) C.adjx (G.symm (C.adj_ends hG))
    have h2 := hb 0
    rw [h1, C.pos 0] at h2
    norm_num at h2
  let e : V → ℤ := fun u => frameWeight b u - 1 + frameFar G b u
  have heo : e o = -1 := by
    have h1 : frameWeight b o = 0 := Finset.sum_eq_zero fun i _ => by rw [C.zero i]; norm_num
    have h2 : frameFar G b o = 0 := Finset.sum_eq_zero fun i _ => C.far i
    simp [e, h1, h2]
  have harc := C.arc i j hij
  have hRfar := (C.far_of_ne hG (i := i) (v := R i j) (by omega)).1
  have heR : e (R i j) ≤ 1 := by
    have h1 := C.arc_ne hij
    have h2 := C.rest (R i j) h1.1 h1.2.1 h1.2.2 hRfar
    simp only [e, hRfar]
    omega
  have hoR : o ≠ R i j := (C.arc_ne hij).1.symm
  obtain ⟨z, hz⟩ : ∃ z, z ≠ o ∧ z ≠ R i j ∧ G.Adj t z ∧ 0 < e z := by
    by_contra hno
    push Not at hno
    have h1 : ∑ u, G.adjMatrix ℤ t u * e u ≤ ∑ u ∈ ({o, R i j} : Finset V),
        G.adjMatrix ℤ t u * e u := by
      rw [← Finset.sum_add_sum_compl ({o, R i j} : Finset V) (fun u => G.adjMatrix ℤ t u * e u)]
      have h2 : ∑ u ∈ ({o, R i j} : Finset V)ᶜ, G.adjMatrix ℤ t u * e u ≤ 0 := by
        refine Finset.sum_nonpos fun u hu => ?_
        rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [SimpleGraph.adjMatrix_apply]
        by_cases ha : G.Adj t u
        · rw [ite_eq_left ha, one_mul]
          exact hno u hu.1 hu.2 ha
        · rw [ite_eq_right ha, zero_mul]
      linarith
    rw [Finset.sum_pair hoR] at h1
    simp only [SimpleGraph.adjMatrix_apply, hto, htr, ↓reduceIte, one_mul, heo] at h1
    change ∑ u, G.adjMatrix ℤ t u * e u = 1 at hsum
    simp only [SimpleGraph.adjMatrix_apply] at hsum
    rw [hsum] at h1
    linarith
  obtain ⟨hzo, hzR, htz, hez⟩ := hz
  have hzx : z ≠ x := fun h => htx (h ▸ htz)
  have hzy : z ≠ y := fun h => hty (h ▸ htz)
  have hzfar : frameFar G b z = 0 := by
    rcases C.frame.far_cases hG z with ⟨h, -⟩ | ⟨c, -, h, h'⟩
    · exact h
    · simp [e, h, h'] at hez
  have hz2 : frameWeight b z = 2 := by
    rcases C.rest z hzo hzx hzy hzfar with h | h
    · simp [e, h, hzfar] at hez
    · exact h
  have hquad : ∀ c d, c ≠ d → b c z = b d z → b c z = 0 := by
    intro c d hcd h
    rcases (C.frame.root c).values hG z with h1 | h1 | h1
    · exact h1
    · exfalso
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp
        (root_quadrant hG (C.frame.root c) (C.frame.root d) (C.frame.orth c d hcd))
      have h2 : z ∈ univ.filter fun v => b c v = 1 ∧ b d v = 1 := by simp [h1, ← h]
      have h3 : x ∈ univ.filter fun v => b c v = 1 ∧ b d v = 1 := by simp [C.pos c, C.pos d]
      rw [hq, Finset.mem_singleton] at h2 h3
      exact hzx (h2.trans h3.symm)
    · exfalso
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp
        (root_quadrant hG (C.frame.root c).neg (C.frame.root d).neg
          (by simpa using C.frame.orth c d hcd))
      have h2 : z ∈ univ.filter fun v => (-b c) v = 1 ∧ (-b d) v = 1 := by simp [h1, ← h]
      have h3 : y ∈ univ.filter fun v => (-b c) v = 1 ∧ (-b d) v = 1 := by
        simp [C.neg c, C.neg d]
      rw [hq, Finset.mem_singleton] at h2 h3
      exact hzy (h2.trans h3.symm)
  obtain ⟨c, d, hcd, hc, hd⟩ : ∃ c d, c ≠ d ∧ b c z = 1 ∧ b d z = -1 := by
    have h1 : ∃ c, b c z ≠ 0 := by
      by_contra hno
      push Not at hno
      have : frameWeight b z = 0 := Finset.sum_eq_zero fun i _ => by rw [hno i]; norm_num
      omega
    obtain ⟨c, hc⟩ := h1
    have h2 : ∃ d, d ≠ c ∧ b d z ≠ 0 := by
      by_contra hno
      push Not at hno
      have h3 : frameWeight b z = b c z ^ 2 :=
        Finset.sum_eq_single c (fun d _ hd => by rw [hno d hd]; norm_num)
          (fun h => absurd (Finset.mem_univ c) h)
      rcases C.frame.sq_mem hG c z with h4 | h4 <;> omega
    obtain ⟨d, hdc, hd⟩ := h2
    rcases (C.frame.root c).values hG z with h3 | h3 | h3
    · exact absurd h3 hc
    · rcases (C.frame.root d).values hG z with h4 | h4 | h4
      · exact absurd h4 hd
      · exact absurd (hquad c d hdc.symm (h3.trans h4.symm)) hc
      · exact ⟨c, d, hdc.symm, h3, h4⟩
    · rcases (C.frame.root d).values hG z with h4 | h4 | h4
      · exact absurd h4 hd
      · exact ⟨d, c, hdc, h4, h3⟩
      · exact absurd (hquad c d hdc.symm (h3.trans h4.symm)) hc
  have hzcd := C.arc_unique c d z hcd hc hd
  have hpos : ∀ m u v, G.Adj t u → G.Adj t v → b m u = 1 → b m v = 1 →
      u = v ∧ m ≠ l := by
    intro m u v h1 h2 h3 h4
    have h5 := C.card_pos_far hG (c := m) hl
    have hu : u ∈ univ.filter fun w => G.Adj t w ∧ b m w = 1 := by simp [h1, h3]
    have hv : v ∈ univ.filter fun w => G.Adj t w ∧ b m w = 1 := by simp [h2, h4]
    have h6 : 0 ≤ farIndicator G (b m) t := by
      rcases farIndicator_mem (G := G) (b m) t with h | h <;> omega
    constructor
    · exact Finset.card_le_one.mp (by omega) u hu v hv
    · rintro rfl
      rw [hl] at h5
      have := Finset.card_pos.mpr ⟨u, hu⟩
      omega
  have hneg : ∀ m u v, G.Adj t u → G.Adj t v → b m u = -1 → b m v = -1 →
      u = v ∧ m ≠ l := by
    intro m u v h1 h2 h3 h4
    have hl' : farIndicator G (-b l) t = 1 := by
      rw [(C.frame.root l).farIndicator_neg]
      exact hl
    have h5 := C.dual.card_pos_far hG (a := l) (c := m) hl'
    rw [(C.frame.root m).farIndicator_neg] at h5
    have hu : u ∈ univ.filter fun w => G.Adj t w ∧ (-b m) w = 1 := by simp [h1, h3]
    have hv : v ∈ univ.filter fun w => G.Adj t w ∧ (-b m) w = 1 := by simp [h2, h4]
    have h6 : 0 ≤ farIndicator G (b m) t := by
      rcases farIndicator_mem (G := G) (b m) t with h | h <;> omega
    constructor
    · exact Finset.card_le_one.mp (by omega) u hu v hv
    · rintro rfl
      rw [hl] at h5
      have := Finset.card_pos.mpr ⟨u, hu⟩
      omega
  have hcl := (hpos c z z htz htz hc hc).2
  have hdl := (hneg d z z htz htz hd hd).2
  have hci : c ≠ i := by
    rintro rfl
    exact hzR (hpos c z (R c j) htz htr hc harc.1).1
  have hdj : d ≠ j := by
    rintro rfl
    exact hzR (hneg d z (R i d) htz htr hd harc.2).1
  rcases fin_four_cases hij hik hil hjk hjl hkl c with rfl | rfl | rfl | rfl
  · exact absurd rfl hci
  · rcases fin_four_cases hij hik hil hjk hjl hkl d with rfl | rfl | rfl | rfl
    · rw [← hzcd]
      exact htz
    · exact absurd rfl hdj
    · exfalso
      have h1 := C.chain_adj hG hij hik hil hjk hjl hkl
      have h2 := C.chain_adj hG hjk hij.symm hjl hik.symm hkl hil
      rw [hzcd] at htz
      have h3 := common_unique hG h1.2 (G.symm htr) (G.symm htz) h1.1 h2.2
      have h4 := hb d
      rw [h3, (C.arc d i hik.symm).1] at h4
      norm_num at h4
    · exact absurd rfl hdl
  · rcases fin_four_cases hij hik hil hjk hjl hkl d with rfl | rfl | rfl | rfl
    · exfalso
      have h1 := C.chain_adj hG hij hik hil hjk hjl hkl
      have h2 := C.chain_adj hG hik.symm hjk.symm hkl hij hil hjl
      rw [hzcd] at htz
      have h3 := common_unique hG h1.1 (G.symm htr) (G.symm htz) h1.2 h2.1
      have h4 := hb j
      rw [h3, (C.arc j c hjk).1] at h4
      norm_num at h4
    · exact absurd rfl hdj
    · exact absurd rfl hcd
    · exact absurd rfl hdl
  · exact absurd rfl hcl

theorem false (C : ZeroConfig G b o x y R) (hG : IsConway99 G) : False := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have harc := C.arc 0 1 h01
  have hne : o ≠ R 0 1 := (C.arc_ne h01).1.symm
  have hfar : ∀ t, G.Adj o t → G.Adj (R 0 1) t →
      ∃ l, farIndicator G (b l) t = 1 := by
    intro t h1 h2
    by_contra hno
    push Not at hno
    have hall : ∀ i, farIndicator G (b i) t = 0 := fun i =>
      (farIndicator_mem (b i) t).resolve_right (hno i)
    have h3 : t ≠ x := by
      rintro rfl
      exact C.not_adj_pos hG harc.1 (C.pos 0) h2
    have h4 : t ≠ y := by
      rintro rfl
      exact C.not_adj_neg hG harc.2 (C.neg 1) h2
    have hw : ∃ i, b i t ≠ 0 := by
      by_contra hno'
      push Not at hno'
      have h5 : frameWeight b t = 0 := Finset.sum_eq_zero fun i _ => by rw [hno' i]; norm_num
      have h6 : frameFar G b t = 0 := Finset.sum_eq_zero fun i _ => hall i
      rcases C.rest t (G.ne_of_adj h1).symm h3 h4 h6 with h | h <;> omega
    obtain ⟨i, hi⟩ := hw
    have hfo : neighborSum G (negPart (b i)) o = 1 := by
      rw [(C.frame.root i).negSum_eq hG, C.far i]
      simp [negPart, C.zero i]
    have hfo' := (C.frame.root i).eigen.neighborSum_negPart o
    rw [hfo, C.zero i, neighborSum_posPart_card hG (C.frame.root i)] at hfo'
    rw [neighborSum_negPart_card hG (C.frame.root i)] at hfo
    rcases (C.frame.root i).values hG t with h | h | h
    · exact hi h
    · have ht : t ∈ univ.filter fun u => G.Adj o u ∧ b i u = 1 := by simp [h1, h]
      have hx : x ∈ univ.filter fun u => G.Adj o u ∧ b i u = 1 := by simp [C.adjx, C.pos i]
      exact h3 (Finset.card_le_one.mp (by omega) t ht x hx)
    · have ht : t ∈ univ.filter fun u => G.Adj o u ∧ b i u = -1 := by simp [h1, h]
      have hy : y ∈ univ.filter fun u => G.Adj o u ∧ b i u = -1 := by simp [C.adjy, C.neg i]
      exact h4 (Finset.card_le_one.mp (by omega) t ht y hy)
  have hrev : ∀ t, G.Adj o t → G.Adj (R 0 1) t → G.Adj t (R 1 0) := by
    intro t h1 h2
    obtain ⟨l, hl⟩ := hfar t h1 h2
    have hzero : ∀ m, b m (R 0 1) ≠ 0 → m ≠ l := by
      rintro m hm rfl
      have h3 : farIndicator G (b m) t + posPart (b m) t = 1 := by
        rw [hl]
        simp [posPart, C.frame.far_zero hG hl m]
      have hF := (C.far_of_ne hG hm).2 m
      rcases (C.frame.root m).values hG (R 0 1) with h | h | h
      · exact hm h
      · refine (C.frame.root m).coclique hG (x := R 0 1) (y := t) ?_ h3 h2
        rw [hF]
        simp [posPart, h]
      · have h3' : farIndicator G (-b m) t + posPart (-b m) t = 1 := by
          rw [(C.frame.root m).farIndicator_neg, hl]
          simp [posPart, C.frame.far_zero hG hl m]
        refine (C.frame.root m).neg.coclique hG (x := R 0 1) (y := t) ?_ h3' h2
        rw [(C.frame.root m).farIndicator_neg, hF]
        simp [posPart, h]
    have hl0 := hzero 0 (by omega)
    have hl1 := hzero 1 (by omega)
    obtain ⟨k, hk0, hk1, hkl⟩ : ∃ k : Fin 4, 0 ≠ k ∧ 1 ≠ k ∧ k ≠ l := by
      revert hl0 hl1
      clear * -
      revert l
      decide
    exact C.common_reverse hG h01 hk0 hl0 hk1 hl1 hkl (G.symm h1) (G.symm h2) hl
  have hnadj : ¬ G.Adj o (R 0 1) := by
    intro h
    have h1 := hG.card_commonNeighborFinset_adj h
    have hfo : neighborSum G (negPart (b 0)) o = 1 := by
      rw [(C.frame.root 0).negSum_eq hG, C.far 0]
      simp [negPart, C.zero 0]
    have hfo' := (C.frame.root 0).eigen.neighborSum_negPart o
    rw [hfo, C.zero 0, neighborSum_posPart_card hG (C.frame.root 0)] at hfo'
    have ht : R 0 1 ∈ univ.filter fun u => G.Adj o u ∧ b 0 u = 1 := by simp [h, harc.1]
    have hx : x ∈ univ.filter fun u => G.Adj o u ∧ b 0 u = 1 := by simp [C.adjx, C.pos 0]
    exact (C.arc_ne h01).2.1 (Finset.card_le_one.mp (by omega) _ ht x hx)
  have hcard := hG.card_commonNeighborFinset_not_adj hne hnadj
  obtain ⟨t, t', htt, hset⟩ := Finset.card_eq_two.mp hcard
  have ht : t ∈ G.commonNeighborFinset o (R 0 1) := by rw [hset]; simp
  have ht' : t' ∈ G.commonNeighborFinset o (R 0 1) := by rw [hset]; simp
  rw [G.mem_commonNeighborFinset] at ht ht'
  have h1 := hrev t ht.1 ht.2
  have h2 := hrev t' ht'.1 ht'.2
  have hR : R 0 1 ≠ R 1 0 := by
    intro e
    have h3 := (C.arc 1 0 h01.symm).2
    rw [← e, harc.1] at h3
    norm_num at h3
  have hoR : o ≠ R 1 0 := (C.arc_ne h01.symm).1.symm
  have hsub : ({o, R 0 1, R 1 0} : Finset V) ⊆ G.commonNeighborFinset t t' := by
    intro u hu
    rw [G.mem_commonNeighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨G.symm ht.1, G.symm ht'.1⟩
    · exact ⟨G.symm ht.2, G.symm ht'.2⟩
    · exact ⟨h1, h2⟩
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne, hoR]), Finset.card_pair hR] at h3
  by_cases hadj : G.Adj t t'
  · rw [hG.card_commonNeighborFinset_adj hadj] at h3
    omega
  · rw [hG.card_commonNeighborFinset_not_adj htt hadj] at h3
    omega

end ZeroConfig

theorem RootFrame.false {b : Fin 4 → V → ℤ} (F : RootFrame G b) (hG : IsConway99 G) : False := by
  obtain ⟨o, ho, hb⟩ := F.exists_zero hG
  obtain ⟨x, y, hx, hy, hxy⟩ := F.zero_neighbors hG ho hb
  have hs : ∀ i, b i x = 1 ∨ b i x = -1 := fun i => (hxy i).imp And.left And.left
  have F' := F.flip (fun i => b i x) hs
  have hpos : ∀ i, b i x * b i x = 1 := fun i => by
    rcases hs i with h | h <;> rw [h] <;> norm_num
  have hneg : ∀ i, b i x * b i y = -1 := fun i => by
    rcases hxy i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> norm_num
  have hzero : ∀ i, b i x * b i o = 0 := fun i => by rw [hb i, mul_zero]
  set c : Fin 4 → V → ℤ := fun i v => b i x * b i v with hc
  have hWo : frameWeight c o = 0 := Finset.sum_eq_zero fun i _ => by rw [hc]; simp [hb i]
  have hFar : frameFar G c = frameFar G b := by
    funext v
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hs i with h | h
    · simp [hc, h]
    · have h1 : c i = -b i := by
        funext w
        simp [hc, h]
      rw [h1, (F.root i).farIndicator_neg]
  have hFo : frameFar G c o = 0 := by rw [hFar, ho]
  have hW4 : ∀ v, (∀ i, c i v = 1 ∨ c i v = -1) → frameWeight c v = 4 ∧ frameFar G c v = 0 := by
    intro v hv
    constructor
    · have h1 : ∀ i, c i v ^ 2 = 1 := fun i => by rcases hv i with h | h <;> rw [h] <;> norm_num
      unfold frameWeight
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      norm_num
    · rcases F'.far_cases hG v with ⟨h, -⟩ | ⟨i, h, -, -⟩
      · exact h
      · have h1 := F'.far_zero hG h 0
        rcases hv 0 with h2 | h2
        · exact absurd (h2.symm.trans h1) (by norm_num)
        · exact absurd (h2.symm.trans h1) (by norm_num)
  have hx4 := hW4 x fun i => Or.inl (hpos i)
  have hy4 := hW4 y fun i => Or.inr (hneg i)
  have hoxne : o ≠ x := G.ne_of_adj hx
  have hoyne : o ≠ y := G.ne_of_adj hy
  have hxyne : x ≠ y := by
    intro e
    have h1 := hpos 0
    have h2 := hneg 0
    rw [← e] at h2
    omega
  have hrest : ∀ v, v ≠ o → v ≠ x → v ≠ y → frameFar G c v = 0 →
      frameWeight c v = 1 ∨ frameWeight c v = 2 := by
    intro v hvo hvx hvy hv
    let g : V → ℤ := fun v => (frameWeight c v - 1) * (frameWeight c v - 2) - 2 * frameFar G c v
    have hg : ∀ v, 0 ≤ g v := by
      intro v
      rcases F'.far_cases hG v with ⟨h, -⟩ | ⟨i, -, h, h'⟩
      · have h1 := F'.weight_range hG v
        simp only [g, h]
        obtain ⟨h2, h3⟩ := h1
        interval_cases frameWeight c v <;> norm_num
      · simp only [g, h, h']
        norm_num
    have h1 : ∑ u ∈ ({v, o, x, y} : Finset V), g u ≤ 14 := by
      rw [← F'.sum_excess hG]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hg u
    rw [Finset.sum_insert (by simp [hvo, hvx, hvy]), Finset.sum_insert (by simp [hoxne, hoyne]),
      Finset.sum_pair hxyne] at h1
    have h2 := hg v
    have h3 := F'.weight_range hG v
    simp only [g, hWo, hFo, hx4.1, hx4.2, hy4.1, hy4.2, hv] at h1 h2
    obtain ⟨h4, h5⟩ := h3
    interval_cases frameWeight c v <;> simp_all
  have hR : ∀ i j, ∃ r, i ≠ j → (c i r = 1 ∧ c j r = -1 ∧
      ∀ u, c i u = 1 → c j u = -1 → u = r) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨o, fun h => absurd hij h⟩
    · have h1 := root_quadrant hG (F'.root i) (F'.root j).neg (by
        have := F'.orth i j hij
        simpa using this)
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
      have hmem : ∀ u, c i u = 1 ∧ c j u = -1 ↔ u = r := by
        intro u
        rw [show u = r ↔ u ∈ ({r} : Finset V) from Finset.mem_singleton.symm, ← hr,
          Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Pi.neg_apply]
        constructor
        · rintro ⟨h2, h3⟩
          exact ⟨h2, by omega⟩
        · rintro ⟨h2, h3⟩
          exact ⟨h2, by omega⟩
      exact ⟨r, fun _ => ⟨((hmem r).mpr rfl).1, ((hmem r).mpr rfl).2,
        fun u h2 h3 => (hmem u).mp ⟨h2, h3⟩⟩⟩
  choose R hR using hR
  have hfaro : ∀ i, farIndicator G (c i) o = 0 := by
    rcases F'.far_cases hG o with ⟨-, h⟩ | ⟨i, -, h, -⟩
    · exact h
    · omega
  exact ZeroConfig.false (b := c) (o := o) (x := x) (y := y) (R := R)
    { frame := F'
      zero := hzero
      far := hfaro
      pos := hpos
      neg := hneg
      adjx := hx
      adjy := hy
      rest := hrest
      arc := fun i j hij => ⟨(hR i j hij).1, (hR i j hij).2.1⟩
      arc_unique := fun i j u hij h1 h2 => (hR i j hij).2.2 u h1 h2 } hG

theorem root_of_lattice_vector (hG : IsConway99 G) {z : V → ℤ} (h : IsEigenvector G z)
    (hmod : ∀ u v, (3 : ℤ) ∣ z u - z v) (hz : ∑ v, z v ^ 2 = 126) :
    ∃ b, IsRoot G b ∧ ∀ v, z v = 3 * b v := by
  obtain ⟨b, hb⟩ := eq_three_mul_of_norm_lt hG h hmod (by rw [hz]; norm_num)
  refine ⟨b, ⟨?_, ?_⟩, hb⟩
  · intro v
    have h1 := h v
    have h2 : neighborSum G z v = 3 * neighborSum G b v := by
      unfold neighborSum
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [hb w]; ring
    rw [h2, hb v] at h1
    linarith
  · have h2 : ∑ v, z v ^ 2 = 9 * ∑ v, b v ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [hb v]; ring
    linarith

theorem lattice_roots_orthogonal (hG : IsConway99 G) {z w : V → ℤ} (hz : IsEigenvector G z)
    (hw : IsEigenvector G w) (hzm : ∀ u v, (3 : ℤ) ∣ z u - z v)
    (hwm : ∀ u v, (3 : ℤ) ∣ w u - w v) (hzn : ∑ v, z v ^ 2 = 126) (hwn : ∑ v, w v ^ 2 = 126)
    (hint : (63 : ℤ) ∣ ∑ v, z v * w v) : ∑ v, z v * w v = 0 ∨ z = w ∨ z = -w := by
  obtain ⟨b, hb, hbz⟩ := root_of_lattice_vector hG hz hzm hzn
  obtain ⟨c, hc, hcw⟩ := root_of_lattice_vector hG hw hwm hwn
  have h1 : ∑ v, z v * w v = 9 * ∑ v, b v * c v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hbz v, hcw v]; ring
  rw [h1] at hint ⊢
  rcases root_inner hG hb hc (by omega) with h2 | rfl | rfl
  · exact Or.inl (by rw [h2]; norm_num)
  · exact Or.inr (Or.inl (funext fun v => by rw [hbz v, hcw v]))
  · refine Or.inr (Or.inr (funext fun v => ?_))
    have h2 := hbz v
    have h3 := hcw v
    simp only [Pi.neg_apply] at h2 ⊢
    linarith

theorem no_four_lattice_roots (hG : IsConway99 G) (z : Fin 4 → V → ℤ)
    (hz : ∀ i, IsEigenvector G (z i)) (hmod : ∀ i u v, (3 : ℤ) ∣ z i u - z i v)
    (hnorm : ∀ i, ∑ v, z i v ^ 2 = 126) (hint : ∀ i j, (63 : ℤ) ∣ ∑ v, z i v * z j v)
    (hne : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) : False := by
  choose b hb hbz using fun i => root_of_lattice_vector hG (hz i) (hmod i) (hnorm i)
  refine RootFrame.false (b := b) ⟨hb, fun i j hij => ?_⟩ hG
  have h1 : ∑ v, z i v * z j v = 9 * ∑ v, b i v * b j v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [hbz i v, hbz j v]; ring
  rcases lattice_roots_orthogonal hG (hz i) (hz j) (hmod i) (hmod j) (hnorm i) (hnorm j)
    (hint i j) with h | h | h
  · omega
  · exact absurd h (hne i j hij).1
  · exact absurd h (hne i j hij).2

end Conway99
