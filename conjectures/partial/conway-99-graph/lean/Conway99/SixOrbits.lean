module

public import Conway99.OrderSix

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SixChart

variable {V : Type*} {G : SimpleGraph V}

def sixAct (ρ : SimpleGraph.Aut G) (c : ZMod 6) : SimpleGraph.Aut G := ρ ^ c.val

theorem sixAct_add (ρ : SimpleGraph.Aut G) (h6 : ρ ^ 6 = 1) (c d : ZMod 6) :
    sixAct ρ (c + d) = sixAct ρ c * sixAct ρ d := by
  unfold sixAct
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h6]

theorem sixAct_one (ρ : SimpleGraph.Aut G) : sixAct ρ 1 = ρ := by
  unfold sixAct
  rw [show (1 : ZMod 6).val = 1 from rfl, pow_one]

theorem sixAct_two (ρ : SimpleGraph.Aut G) : sixAct ρ 2 = ρ ^ 2 := by
  unfold sixAct
  rw [show (2 : ZMod 6).val = 2 from rfl]

theorem sixAct_three (ρ : SimpleGraph.Aut G) : sixAct ρ 3 = ρ ^ 3 := by
  unfold sixAct
  rw [show (3 : ZMod 6).val = 3 from rfl]

theorem zmod_six_induction (P : ZMod 6 → Prop) (h0 : P 0) (hs : ∀ t, P t → P (t + 1)) :
    ∀ t, P t := by
  have h : ∀ k : ℕ, P (k : ZMod 6) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      exact h0
    | succ k ih =>
      rw [Nat.cast_succ]
      exact hs _ ih
  intro t
  have := h t.val
  rwa [ZMod.natCast_zmod_val] at this

end SixChart

section SixCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure SixSetup (C : FreeChart G 16 (ZMod 6)) (u x y : V) : Prop where
  rest : C.rest = {u, x, y}
  ux : u ≠ x
  uy : u ≠ y
  xy : x ≠ y
  adj_ux : G.Adj u x
  adj_uy : G.Adj u y
  adj_xy : G.Adj x y
  fix_u : C.act 1 u = u
  map_x : C.act 1 x = y
  map_y : C.act 1 y = x
  flip : ∀ v : V, G.Adj u v → G.Adj v (C.act 3 v)

namespace SixSetup

variable {C : FreeChart G 16 (ZMod 6)} {u x y : V}

def cnb (C : FreeChart G 16 (ZMod 6)) (u : V) (a : Fin 16) : ℕ :=
  if G.Adj (C.Ψ (a, 0)) u then 1 else 0

def bnb (C : FreeChart G 16 (ZMod 6)) (x y : V) (a : Fin 16) : ℕ :=
  (if G.Adj (C.Ψ (a, 0)) x then 1 else 0) + (if G.Adj (C.Ψ (a, 0)) y then 1 else 0)

omit [DecidableRel G.Adj] in
theorem adj_u_succ (h : SixSetup C u x y) (a : Fin 16) (t : ZMod 6) :
    G.Adj (C.Ψ (a, t + 1)) u ↔ G.Adj (C.Ψ (a, t)) u := by
  have h1 := (C.act 1).map_rel_iff (a := C.Ψ (a, t)) (b := u)
  rw [C.shift, h.fix_u] at h1
  exact h1

omit [DecidableRel G.Adj] in
theorem adj_x_succ (h : SixSetup C u x y) (a : Fin 16) (t : ZMod 6) :
    G.Adj (C.Ψ (a, t + 1)) y ↔ G.Adj (C.Ψ (a, t)) x := by
  have h1 := (C.act 1).map_rel_iff (a := C.Ψ (a, t)) (b := x)
  rw [C.shift, h.map_x] at h1
  exact h1

omit [DecidableRel G.Adj] in
theorem adj_y_succ (h : SixSetup C u x y) (a : Fin 16) (t : ZMod 6) :
    G.Adj (C.Ψ (a, t + 1)) x ↔ G.Adj (C.Ψ (a, t)) y := by
  have h1 := (C.act 1).map_rel_iff (a := C.Ψ (a, t)) (b := y)
  rw [C.shift, h.map_y] at h1
  exact h1

omit [DecidableRel G.Adj] in
theorem adj_u_all (h : SixSetup C u x y) (a : Fin 16) (t : ZMod 6) :
    G.Adj (C.Ψ (a, t)) u ↔ G.Adj (C.Ψ (a, 0)) u :=
  zmod_six_induction (fun t => G.Adj (C.Ψ (a, t)) u ↔ G.Adj (C.Ψ (a, 0)) u) Iff.rfl
    (fun t ih => (h.adj_u_succ a t).trans ih) t

theorem pair_all (h : SixSetup C u x y) (a : Fin 16) (t : ZMod 6) :
    (if G.Adj (C.Ψ (a, t)) x then 1 else 0) + (if G.Adj (C.Ψ (a, t)) y then 1 else 0) =
      bnb C x y a := by
  refine zmod_six_induction (fun t => (if G.Adj (C.Ψ (a, t)) x then 1 else 0) +
    (if G.Adj (C.Ψ (a, t)) y then 1 else 0) = bnb C x y a) rfl (fun t ih => ?_) t
  rw [← ih, add_comm]
  congr 1
  · exact if_congr (h.adj_x_succ a t) rfl rfl
  · exact if_congr (h.adj_y_succ a t) rfl rfl

omit [DecidableRel G.Adj] in
theorem sum_rest (h : SixSetup C u x y) (f : V → ℕ) :
    ∑ w ∈ C.rest, f w = f u + f x + f y := by
  have hu : u ∉ ({x, y} : Finset V) := by simp [h.ux, h.uy]
  rw [h.rest, Finset.sum_insert hu, Finset.sum_pair h.xy, add_assoc]

omit [DecidableRel G.Adj] in
theorem not_rest (h : SixSetup C u x y) (p : Fin 16 × ZMod 6) :
    C.Ψ p ≠ u ∧ C.Ψ p ≠ x ∧ C.Ψ p ≠ y := by
  have hu : u ∈ C.rest := by rw [h.rest]; simp
  have hx : x ∈ C.rest := by rw [h.rest]; simp
  have hy : y ∈ C.rest := by rw [h.rest]; simp
  exact ⟨(C.mem_rest u).mp hu p, (C.mem_rest x).mp hx p, (C.mem_rest y).mp hy p⟩

omit [Fintype V] [DecidableEq V] in
theorem cnb_le_one (a : Fin 16) : cnb C u a ≤ 1 := by
  unfold cnb
  split <;> omega

theorem bnb_le_one (h : SixSetup C u x y) (hG : IsConway99 G) (a : Fin 16) :
    bnb C x y a ≤ 1 := by
  unfold bnb
  by_cases h1 : G.Adj (C.Ψ (a, 0)) x
  · by_cases h2 : G.Adj (C.Ψ (a, 0)) y
    · exfalso
      have hcard := hG.card_commonNeighborFinset_adj h.adj_xy
      have hsub : ({C.Ψ (a, 0), u} : Finset V) ⊆ G.commonNeighborFinset x y := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_commonNeighborFinset]
        rcases hv with rfl | rfl
        · exact ⟨(G.adj_comm _ _).mp h1, (G.adj_comm _ _).mp h2⟩
        · exact ⟨(G.adj_comm _ _).mp h.adj_ux, (G.adj_comm _ _).mp h.adj_uy⟩
      have hne : C.Ψ (a, 0) ≠ u := (h.not_rest (a, 0)).1
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcard] at this
      omega
    · simp [h1, h2]
  · by_cases h2 : G.Adj (C.Ψ (a, 0)) y <;> simp [h1, h2]

theorem bnb_mul_cnb (h : SixSetup C u x y) (hG : IsConway99 G) (a : Fin 16) :
    bnb C x y a * cnb C u a = 0 := by
  unfold bnb cnb
  by_cases hu : G.Adj (C.Ψ (a, 0)) u
  · have hnx : ¬ G.Adj (C.Ψ (a, 0)) x := by
      intro hx
      have hcard := hG.card_commonNeighborFinset_adj h.adj_ux
      have hsub : ({C.Ψ (a, 0), y} : Finset V) ⊆ G.commonNeighborFinset u x := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_commonNeighborFinset]
        rcases hv with rfl | rfl
        · exact ⟨(G.adj_comm _ _).mp hu, (G.adj_comm _ _).mp hx⟩
        · exact ⟨h.adj_uy, h.adj_xy⟩
      have hne : C.Ψ (a, 0) ≠ y := (h.not_rest (a, 0)).2.2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcard] at this
      omega
    have hny : ¬ G.Adj (C.Ψ (a, 0)) y := by
      intro hy
      have hcard := hG.card_commonNeighborFinset_adj h.adj_uy
      have hsub : ({C.Ψ (a, 0), x} : Finset V) ⊆ G.commonNeighborFinset u y := by
        intro v hv
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [SimpleGraph.mem_commonNeighborFinset]
        rcases hv with rfl | rfl
        · exact ⟨(G.adj_comm _ _).mp hu, (G.adj_comm _ _).mp hy⟩
        · exact ⟨h.adj_ux, (G.adj_comm _ _).mp h.adj_xy⟩
      have hne : C.Ψ (a, 0) ≠ x := (h.not_rest (a, 0)).2.1
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne, hcard] at this
      omega
    simp [hnx, hny]
  · simp [hu]

theorem row (h : SixSetup C u x y) (hG : IsConway99 G) (a : Fin 16) :
    ∑ b, C.R a b + bnb C x y a + cnb C u a = 14 := by
  have h1 := C.sum_R hG a
  unfold FreeChart.restNb at h1
  rw [Finset.card_filter, h.sum_rest] at h1
  unfold bnb cnb
  omega

theorem sum_adj_u (h : SixSetup C u x y) (b : Fin 16) :
    ∑ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) u then 1 else 0) = 6 * cnb C u b := by
  have hterm : ∀ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) u then 1 else 0) = cnb C u b := fun t =>
    if_congr (h.adj_u_all b t) rfl rfl
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]

theorem sum_adj_x_eq_y (h : SixSetup C u x y) (b : Fin 16) :
    ∑ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) x then 1 else 0) =
      ∑ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) y then 1 else 0) := by
  have h1 := Equiv.sum_comp (Equiv.addRight (1 : ZMod 6))
    (fun t : ZMod 6 => if G.Adj (C.Ψ (b, t)) x then 1 else 0)
  simp only [Equiv.coe_addRight] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun t _ => if_congr (h.adj_y_succ b t) rfl rfl

theorem sum_adj_x (h : SixSetup C u x y) (b : Fin 16) :
    ∑ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) x then 1 else 0) = 3 * bnb C x y b := by
  have h1 := h.sum_adj_x_eq_y b
  have h2 : ∑ t : ZMod 6, ((if G.Adj (C.Ψ (b, t)) x then 1 else 0) +
      (if G.Adj (C.Ψ (b, t)) y then 1 else 0)) = 6 * bnb C x y b := by
    rw [Finset.sum_congr rfl fun t _ => h.pair_all b t, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul]
  rw [Finset.sum_add_distrib] at h2
  omega

theorem sum_adj_y (h : SixSetup C u x y) (b : Fin 16) :
    ∑ t : ZMod 6, (if G.Adj (C.Ψ (b, t)) y then 1 else 0) = 3 * bnb C x y b := by
  rw [← h.sum_adj_x_eq_y b]
  exact h.sum_adj_x b

theorem quad (h : SixSetup C u x y) (hG : IsConway99 G) (a b : Fin 16) :
    ∑ c, C.R a c * C.R b c + C.R a b + 6 * (cnb C u a * cnb C u b) +
      3 * (bnb C x y a * bnb C x y b) = 12 + if a = b then 12 else 0 := by
  have h1 := C.quadratic hG a b
  rw [ZMod.card] at h1
  have e1 : ∑ t : ZMod 6, (if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj (C.Ψ (b, t)) u then 1 else 0) =
      cnb C u a * (6 * cnb C u b) := by
    rw [← h.sum_adj_u b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold cnb
    by_cases hp : G.Adj (C.Ψ (a, 0)) u <;> simp [hp]
  have e2 : ∑ t : ZMod 6, (if G.Adj (C.Ψ (a, 0)) x ∧ G.Adj (C.Ψ (b, t)) x then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) x then 1 else 0) * (3 * bnb C x y b) := by
    rw [← h.sum_adj_x b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hp : G.Adj (C.Ψ (a, 0)) x <;> simp [hp]
  have e3 : ∑ t : ZMod 6, (if G.Adj (C.Ψ (a, 0)) y ∧ G.Adj (C.Ψ (b, t)) y then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) y then 1 else 0) * (3 * bnb C x y b) := by
    rw [← h.sum_adj_y b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hp : G.Adj (C.Ψ (a, 0)) y <;> simp [hp]
  have h2 : ∑ t : ZMod 6, C.restCommon a b t =
      6 * (cnb C u a * cnb C u b) + 3 * (bnb C x y a * bnb C x y b) := by
    unfold FreeChart.restCommon
    simp_rw [Finset.card_filter, h.sum_rest]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3]
    unfold bnb
    ring
  rw [h2] at h1
  omega

theorem free_sum_u (h : SixSetup C u x y) (a : Fin 16) :
    ∑ c : Fin 16, ∑ t : ZMod 6,
      (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj u (C.Ψ (c, t)) then 1 else 0) =
      ∑ c, C.R a c * cnb C u c := by
  refine Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ t : ZMod 6,
      (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj u (C.Ψ (c, t)) then 1 else 0) =
        (if t ∈ C.S a c then 1 else 0) * cnb C u c := by
    intro t
    have e1 : G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ↔ t ∈ C.S a c := (C.mem_S a c t).symm
    have e2 : G.Adj u (C.Ψ (c, t)) ↔ G.Adj (C.Ψ (c, 0)) u := by
      rw [G.adj_comm]
      exact h.adj_u_all c t
    unfold cnb
    by_cases h1 : t ∈ C.S a c <;> by_cases h2 : G.Adj (C.Ψ (c, 0)) u <;> simp [h1, h2, e1, e2]
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_mul, FreeChart.sum_boole_mem]
  rfl

theorem free_sum_xy (h : SixSetup C u x y) (a : Fin 16) :
    ∑ c : Fin 16, ∑ t : ZMod 6,
        (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj x (C.Ψ (c, t)) then 1 else 0) +
      ∑ c : Fin 16, ∑ t : ZMod 6,
        (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj y (C.Ψ (c, t)) then 1 else 0) =
      ∑ c, C.R a c * bnb C x y c := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ t : ZMod 6,
      (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj x (C.Ψ (c, t)) then 1 else 0) +
        (if G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ∧ G.Adj y (C.Ψ (c, t)) then 1 else 0) =
        (if t ∈ C.S a c then 1 else 0) * bnb C x y c := by
    intro t
    rw [← h.pair_all c t]
    have e1 : G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ↔ t ∈ C.S a c := (C.mem_S a c t).symm
    by_cases h1 : t ∈ C.S a c
    · simp [h1, e1, G.adj_comm x, G.adj_comm y]
    · simp [h1, e1]
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.sum_mul, FreeChart.sum_boole_mem]
  rfl

theorem common_split (C : FreeChart G 16 (ZMod 6)) (v w : V) :
    (G.commonNeighborFinset v w).card =
      ∑ z ∈ C.rest, (if G.Adj v z ∧ G.Adj w z then 1 else 0) +
        ∑ c : Fin 16, ∑ t : ZMod 6,
          (if G.Adj v (C.Ψ (c, t)) ∧ G.Adj w (C.Ψ (c, t)) then 1 else 0) := by
  have hset : G.commonNeighborFinset v w = univ.filter fun z => G.Adj v z ∧ G.Adj w z := by
    ext z
    simp
  rw [hset, Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]

theorem crossC (h : SixSetup C u x y) (hG : IsConway99 G) (a : Fin 16) :
    ∑ c, C.R a c * cnb C u c + bnb C x y a + cnb C u a = 2 := by
  have hne : C.Ψ (a, 0) ≠ u := (h.not_rest (a, 0)).1
  have h1 := OrbitChart.card_common_add_adj hG (C.Ψ (a, 0)) u
  simp only [hne, ↓reduceIte, add_zero] at h1
  rw [common_split C, h.sum_rest, h.free_sum_u a] at h1
  have r1 : (if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj u u then 1 else 0) = 0 := by
    simp [G.not_adj_self u]
  have r2 : (if G.Adj (C.Ψ (a, 0)) x ∧ G.Adj u x then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) x then 1 else 0) := by
    simp [h.adj_ux]
  have r3 : (if G.Adj (C.Ψ (a, 0)) y ∧ G.Adj u y then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) y then 1 else 0) := by
    simp [h.adj_uy]
  rw [r1, r2, r3] at h1
  unfold bnb
  have hc : cnb C u a = if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := rfl
  rw [hc]
  omega

theorem crossB (h : SixSetup C u x y) (hG : IsConway99 G) (a : Fin 16) :
    ∑ c, C.R a c * bnb C x y c + 2 * bnb C x y a + 2 * cnb C u a = 4 := by
  have hnx : C.Ψ (a, 0) ≠ x := (h.not_rest (a, 0)).2.1
  have hny : C.Ψ (a, 0) ≠ y := (h.not_rest (a, 0)).2.2
  have h1 := OrbitChart.card_common_add_adj hG (C.Ψ (a, 0)) x
  have h2 := OrbitChart.card_common_add_adj hG (C.Ψ (a, 0)) y
  simp only [hnx, ↓reduceIte, add_zero] at h1
  simp only [hny, ↓reduceIte, add_zero] at h2
  rw [common_split C, h.sum_rest] at h1 h2
  have hxu : G.Adj x u := (G.adj_comm _ _).mp h.adj_ux
  have hyu : G.Adj y u := (G.adj_comm _ _).mp h.adj_uy
  have hyx : G.Adj y x := (G.adj_comm _ _).mp h.adj_xy
  have rx1 : (if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj x u then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) := by
    simp [hxu]
  have rx2 : (if G.Adj (C.Ψ (a, 0)) x ∧ G.Adj x x then 1 else 0) = 0 := by
    simp [G.not_adj_self x]
  have rx3 : (if G.Adj (C.Ψ (a, 0)) y ∧ G.Adj x y then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) y then 1 else 0) := by
    simp [h.adj_xy]
  have ry1 : (if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj y u then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) := by
    simp [hyu]
  have ry2 : (if G.Adj (C.Ψ (a, 0)) x ∧ G.Adj y x then 1 else 0) =
      (if G.Adj (C.Ψ (a, 0)) x then 1 else 0) := by
    simp [hyx]
  have ry3 : (if G.Adj (C.Ψ (a, 0)) y ∧ G.Adj y y then 1 else 0) = 0 := by
    simp [G.not_adj_self y]
  rw [rx1, rx2, rx3] at h1
  rw [ry1, ry2, ry3] at h2
  have h3 := h.free_sum_xy a
  unfold bnb at h3 ⊢
  have hc : cnb C u a = if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := rfl
  rw [hc]
  omega

theorem colC (h : SixSetup C u x y) (hG : IsConway99 G) : ∑ a, cnb C u a = 2 := by
  have hdeg := hG.degree_eq u
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at hdeg
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type, h.sum_rest] at hdeg
  have r1 : (if G.Adj u u then 1 else 0) = 0 := by simp [G.not_adj_self u]
  have r2 : (if G.Adj u x then 1 else 0) = 1 := by simp [h.adj_ux]
  have r3 : (if G.Adj u y then 1 else 0) = 1 := by simp [h.adj_uy]
  have hfree : ∑ c : Fin 16, ∑ t : ZMod 6, (if G.Adj u (C.Ψ (c, t)) then 1 else 0) =
      6 * ∑ c, cnb C u c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← h.sum_adj_u c]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [G.adj_comm u]
  rw [r1, r2, r3, hfree] at hdeg
  omega

theorem colB (h : SixSetup C u x y) (hG : IsConway99 G) : ∑ a, bnb C x y a = 4 := by
  have hdeg := hG.degree_eq x
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at hdeg
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type, h.sum_rest] at hdeg
  have r1 : (if G.Adj x u then 1 else 0) = 1 := by simp [(G.adj_comm _ _).mp h.adj_ux]
  have r2 : (if G.Adj x x then 1 else 0) = 0 := by simp [G.not_adj_self x]
  have r3 : (if G.Adj x y then 1 else 0) = 1 := by simp [h.adj_xy]
  have hfree : ∑ c : Fin 16, ∑ t : ZMod 6, (if G.Adj x (C.Ψ (c, t)) then 1 else 0) =
      3 * ∑ c, bnb C x y c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← h.sum_adj_x c]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [G.adj_comm x]
  rw [r1, r2, r3, hfree] at hdeg
  omega

theorem diag (h : SixSetup C u x y) (a : Fin 16) (hc : cnb C u a = 1) : 1 ≤ C.R a a := by
  have hadj : G.Adj (C.Ψ (a, 0)) u := by
    unfold cnb at hc
    by_contra hn
    simp [hn] at hc
  have h3 := h.flip (C.Ψ (a, 0)) ((G.adj_comm _ _).mp hadj)
  rw [C.shift, zero_add] at h3
  have hmem : (3 : ZMod 6) ∈ C.S a a := (C.mem_S a a 3).mpr h3
  exact Finset.card_pos.mpr ⟨3, hmem⟩

end SixSetup

structure SixData (R : Fin 16 → Fin 16 → ℕ) (B C : Fin 16 → ℕ) : Prop where
  symm : ∀ a b, R a b = R b a
  leB : ∀ a, B a ≤ 1
  leC : ∀ a, C a ≤ 1
  disj : ∀ a, B a * C a = 0
  row : ∀ a, ∑ b, R a b + B a + C a = 14
  quad : ∀ a b, ∑ c, R a c * R b c + R a b + 6 * (C a * C b) + 3 * (B a * B b) =
    12 + if a = b then 12 else 0
  crossC : ∀ a, ∑ c, R a c * C c + B a + C a = 2
  crossB : ∀ a, ∑ c, R a c * B c + 2 * B a + 2 * C a = 4
  colC : ∑ a, C a = 2
  colB : ∑ a, B a = 4
  diag : ∀ a, C a = 1 → 1 ≤ R a a

theorem SixSetup.sixData {C : FreeChart G 16 (ZMod 6)} {u x y : V} (h : SixSetup C u x y)
    (hG : IsConway99 G) :
    SixData (fun a b => C.R a b) (SixSetup.bnb C x y) (SixSetup.cnb C u) where
  symm := C.R_comm
  leB := h.bnb_le_one hG
  leC := SixSetup.cnb_le_one
  disj := h.bnb_mul_cnb hG
  row := h.row hG
  quad := h.quad hG
  crossC := h.crossC hG
  crossB := h.crossB hG
  colC := h.colC hG
  colB := h.colB hG
  diag := h.diag

theorem exists_sixData (hG : IsConway99 G) (ρ : SimpleGraph.Aut G) (h6 : orderOf ρ = 6) :
    ∃ (R : Fin 16 → Fin 16 → ℕ) (B C : Fin 16 → ℕ), SixData R B C := by
  have h6' : ρ ^ 6 = 1 := by rw [← h6]; exact pow_orderOf_eq_one ρ
  have hτ : orderOf (ρ ^ 3) = 2 := by
    have h := orderOf_pow_of_dvd (x := ρ) (n := 3) (by norm_num) (by rw [h6]; norm_num)
    rw [h, h6]
  obtain ⟨u, x, y, hux, huy, hxy, aux, auy, axy, hρu, hρx, hρy, hfix3, hfix2, hfree⟩ :=
    order_six_structure hG ρ h6
  obtain ⟨n, C, hact, hrest⟩ := exists_freeChart (sixAct ρ) (sixAct_add ρ h6')
  have hx2 : (ρ ^ 2) x = x := by
    have : x ∈ fixedFinset (ρ ^ 2) := by rw [hfix2]; simp
    exact (mem_filter.mp this).2
  have hy2 : (ρ ^ 2) y = y := by
    have : y ∈ fixedFinset (ρ ^ 2) := by rw [hfix2]; simp
    exact (mem_filter.mp this).2
  have hu3 : (ρ ^ 3) u = u := by
    have : u ∈ fixedFinset (ρ ^ 3) := by rw [hfix3]; simp
    exact (mem_filter.mp this).2
  have hrestset : C.rest = {u, x, y} := by
    ext v
    rw [hrest v, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, hc, hcv⟩
      by_contra hcon
      push Not at hcon
      have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
      exact hfree v hcon.1 hcon.2.1 hcon.2.2 c.val hpos (ZMod.val_lt c) hcv
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by decide, by rw [sixAct_one]; exact hρu⟩
      · exact ⟨2, by decide, by rw [sixAct_two]; exact hx2⟩
      · exact ⟨2, by decide, by rw [sixAct_two]; exact hy2⟩
  have hcard := C.card_eq
  have h3 : C.rest.card = 3 := by
    have hu : u ∉ ({x, y} : Finset V) := by simp [hux, huy]
    rw [hrestset, Finset.card_insert_of_notMem hu, Finset.card_pair hxy]
  rw [hG.card_eq, h3, ZMod.card] at hcard
  obtain rfl : n = 16 := by omega
  have hflip := (involution_fixed_structure hG (ρ ^ 3) hτ).2.2
  have hsetup : SixSetup C u x y :=
    { rest := hrestset
      ux := hux
      uy := huy
      xy := hxy
      adj_ux := aux
      adj_uy := auy
      adj_xy := axy
      fix_u := by rw [hact, sixAct_one]; exact hρu
      map_x := by rw [hact, sixAct_one]; exact hρx
      map_y := by rw [hact, sixAct_one]; exact hρy
      flip := fun v hv => by
        rw [hact, sixAct_three]
        exact hflip u v hu3 hv }
  exact ⟨_, _, _, hsetup.sixData hG⟩

end SixCounts

end Conway99
