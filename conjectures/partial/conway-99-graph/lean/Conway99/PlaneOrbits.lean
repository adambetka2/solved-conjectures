module

public import Conway99.FreeChart
public import Conway99.CyclicTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section PlaneChart

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def planeAct (α β : SimpleGraph.Aut G) (c : ZMod 3 × ZMod 3) : SimpleGraph.Aut G :=
  α ^ c.1.val * β ^ c.2.val

omit [Fintype V] [DecidableEq V] in
theorem planeAct_zero (α β : SimpleGraph.Aut G) : planeAct α β 0 = 1 := by
  simp [planeAct]

omit [Fintype V] [DecidableEq V] in
theorem planeAct_add (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) (c d : ZMod 3 × ZMod 3) :
    planeAct α β (c + d) = planeAct α β c * planeAct α β d := by
  unfold planeAct
  have h1 : α ^ (c + d).1.val = α ^ c.1.val * α ^ d.1.val := by
    rw [← pow_add, Prod.fst_add, ZMod.val_add, ← pow_eq_pow_mod _ hα]
  have h2 : β ^ (c + d).2.val = β ^ c.2.val * β ^ d.2.val := by
    rw [← pow_add, Prod.snd_add, ZMod.val_add, ← pow_eq_pow_mod _ hβ]
  have hc : Commute (α ^ d.1.val) (β ^ c.2.val) := hcomm.pow_pow _ _
  rw [h1, h2]
  calc α ^ c.1.val * α ^ d.1.val * (β ^ c.2.val * β ^ d.2.val)
      = α ^ c.1.val * (α ^ d.1.val * β ^ c.2.val) * β ^ d.2.val := by simp only [mul_assoc]
    _ = α ^ c.1.val * (β ^ c.2.val * α ^ d.1.val) * β ^ d.2.val := by rw [hc.eq]
    _ = α ^ c.1.val * β ^ c.2.val * (α ^ d.1.val * β ^ d.2.val) := by simp only [mul_assoc]

theorem exists_freeChart_plane (α β : SimpleGraph.Aut G) (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1)
    (hcomm : Commute α β) :
    ∃ (n : ℕ) (C : FreeChart G n (ZMod 3 × ZMod 3)), C.act = planeAct α β ∧
      ∀ v, v ∈ C.rest ↔ ∃ c : ZMod 3 × ZMod 3, c ≠ 0 ∧ planeAct α β c v = v :=
  exists_freeChart (planeAct α β) (planeAct_add α β hα hβ hcomm)

end PlaneChart

section PlaneCounts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem neg_ne_self_plane : ∀ t : ZMod 3 × ZMod 3, t ≠ 0 → -t ≠ t := by decide

theorem even_card_of_neg_closed_plane (T : Finset (ZMod 3 × ZMod 3)) (hneg : ∀ t ∈ T, -t ∈ T)
    (h0 : (0 : ZMod 3 × ZMod 3) ∉ T) : Even T.card := by
  have hsum : ∑ t ∈ T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _ h
      exact neg_ne_self_plane t (fun h' => h0 (h' ▸ ht)) h
    · intro t ht
      exact hneg t ht
    · intro t _
      exact neg_neg t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

omit [DecidableRel G.Adj] in
theorem fixedFinset_one : fixedFinset (1 : SimpleGraph.Aut G) = univ := by
  ext v
  simp [fixedFinset]

omit [DecidableRel G.Adj] in
theorem fixedFinset_inv_eq (σ : SimpleGraph.Aut G) : fixedFinset σ⁻¹ = fixedFinset σ := by
  ext v
  simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have h2 := congrArg (fun w => σ w) h
    simp only [SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.apply_symm_apply] at h2
    exact h2.symm
  · intro h
    have h2 := congrArg (fun w => σ⁻¹ w) h
    simp only [SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply] at h2
    rw [SimpleGraph.Aut.inv_apply]
    exact h2.symm

omit [DecidableEq V] in
theorem card_moved_inv (σ : SimpleGraph.Aut G) :
    (movedToNeighborFinset σ⁻¹).card = (movedToNeighborFinset σ).card := by
  symm
  refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
  · intro v hv
    have hv' : G.Adj v (σ v) := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.symm_apply_apply, G.adj_comm]
    exact hv'
  · intro v₁ _ v₂ _ h
    exact σ.toEquiv.injective h
  · intro u hu
    have hu' : G.Adj u (σ⁻¹ u) := (Finset.mem_filter.mp hu).2
    refine ⟨σ⁻¹ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.apply_symm_apply, G.adj_comm,
        ← SimpleGraph.Aut.inv_apply]
      exact hu'
    · rw [SimpleGraph.Aut.inv_apply, SimpleGraph.Iso.apply_symm_apply]

variable {n : ℕ} (C : FreeChart G n (ZMod 3 × ZMod 3))

omit [Fintype V] [DecidableEq V] in
theorem FreeChart.even_R_self (a : Fin n) : Even (C.R a a) :=
  even_card_of_neg_closed_plane (C.S a a) (fun t ht => (C.mem_S_neg a a t).mp ht)
    (C.zero_notMem_S a)

theorem FreeChart.plane_card (hG : IsConway99 G) (hfull : C.rest = ∅) : n = 11 := by
  have h := C.card_eq
  rw [hG.card_eq, hfull] at h
  simp only [Fintype.card_prod, ZMod.card, Finset.card_empty] at h
  omega

theorem FreeChart.trace_count (hG : IsConway99 G) (c : ZMod 3 × ZMod 3) :
    ∃ m : ℕ, 2 * ((C.rest.filter fun w => G.Adj w (C.act c w)).card +
      9 * ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) +
      4 * (fixedFinset (C.act c)).card) + 342 = 21 * m := by
  have h3 : c + c + c = 0 := by
    revert c
    decide
  have hpow3 : C.act c ^ 3 = 1 := by
    rw [pow_succ, pow_two, ← C.act_add, ← C.act_add, h3, C.act_zero]
  obtain ⟨m, hm⟩ := cyclic_trace_identity hG (C.act c) (n := 3) (by norm_num) hpow3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hm
  have e0 : (C.act c) ^ 0 = 1 := pow_zero _
  have e1 : (C.act c) ^ 1 = C.act c := pow_one _
  have e2 : (C.act c) ^ 2 = (C.act c)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ]
    exact hpow3
  have hmoved1 : (movedToNeighborFinset (1 : SimpleGraph.Aut G)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.mpr fun v _ => ?_
    exact G.not_adj_self v
  rw [e0, e1, e2, card_moved_inv, fixedFinset_inv_eq, C.card_moved c, hmoved1, fixedFinset_one,
    Finset.card_univ, hG.card_eq] at hm
  simp only [Fintype.card_prod, ZMod.card] at hm
  exact ⟨m, by omega⟩

theorem FreeChart.count_spec (hG : IsConway99 G) (hfull : C.rest = ∅)
    (hfix : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 → fixedFinset (C.act c) = ∅)
    (c : ZMod 3 × ZMod 3) (hc : c ≠ 0) :
    2 ≤ ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) ∧
      (∑ a : Fin n, (if c ∈ C.S a a then 1 else 0)) % 7 = 2 := by
  obtain ⟨m, hm⟩ := C.trace_count hG c
  rw [hfull, Finset.filter_empty, Finset.card_empty, hfix c hc, Finset.card_empty] at hm
  constructor <;> omega

theorem FreeChart.sixteen_le_trace (hG : IsConway99 G) (hfull : C.rest = ∅)
    (hfix : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 → fixedFinset (C.act c) = ∅) :
    16 ≤ ∑ a : Fin n, C.R a a := by
  have h1 : ∑ a : Fin n, C.R a a =
      ∑ c : ZMod 3 × ZMod 3, ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (FreeChart.sum_boole_mem (C.S a a)).symm
  rw [h1]
  have h2 : ∀ c : ZMod 3 × ZMod 3,
      (if c = 0 then 0 else 2) ≤ ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) := by
    intro c
    split_ifs with h0
    · exact Nat.zero_le _
    · exact (C.count_spec hG hfull hfix c h0).1
  calc 16 = ∑ c : ZMod 3 × ZMod 3, (if c = 0 then 0 else 2) := by decide
    _ ≤ _ := Finset.sum_le_sum fun c _ => h2 c

theorem FreeChart.trace_mod (hG : IsConway99 G) (hfull : C.rest = ∅)
    (hfix : ∀ c : ZMod 3 × ZMod 3, c ≠ 0 → fixedFinset (C.act c) = ∅) :
    (∑ a : Fin n, C.R a a) % 7 = 2 := by
  have h1 : ∑ a : Fin n, C.R a a =
      ∑ c : ZMod 3 × ZMod 3, ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (FreeChart.sum_boole_mem (C.S a a)).symm
  have h2 : ∀ c : ZMod 3 × ZMod 3,
      (∑ a : Fin n, (if c ∈ C.S a a then 1 else 0)) % 7 = if c = 0 then 0 else 2 := by
    intro c
    split_ifs with h0
    · subst h0
      have : ∑ a : Fin n, (if (0 : ZMod 3 × ZMod 3) ∈ C.S a a then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have := C.zero_notMem_S a
          simp [this]
      rw [this]
    · exact (C.count_spec hG hfull hfix c h0).2
  rw [h1, Finset.sum_nat_mod, Finset.sum_congr rfl fun c _ => h2 c]
  decide

theorem FreeChart.clique_false (hG : IsConway99 G) (C : FreeChart G 11 (ZMod 3 × ZMod 3))
    (hfull : C.rest = ∅) (hdiag : ∀ a, C.R a a = 4) (hoff : ∀ a b, a ≠ b → C.R a b = 1) : False := by
  have h4 : ∀ x : ZMod 3 × ZMod 3, (4 : ℕ) • x = x := by decide
  have hsum0 : (∑ h : ZMod 3 × ZMod 3, h) = 0 := by decide
  have hR : ∀ (b c : Fin 11) (x : ZMod 3 × ZMod 3), C.R b c • x = x := by
    intro b c x
    by_cases hbc : b = c
    · subst hbc
      rw [hdiag, h4]
    · rw [hoff b c hbc, one_smul]
  have key : ∀ a b, a ≠ b → C.σ a b = ∑ c, C.σ b c - ∑ c, C.σ a c := by
    intro a b hab
    have hm := C.first_moment hG hfull a b hab
    rw [hsum0, smul_zero] at hm
    simp only [hR] at hm
    rw [Finset.sum_sub_distrib] at hm
    have h2 : C.σ a b + (∑ c, C.σ a c - ∑ c, C.σ b c) = 0 := hm.symm
    calc C.σ a b = C.σ a b + (∑ c, C.σ a c - ∑ c, C.σ b c) -
          (∑ c, C.σ a c - ∑ c, C.σ b c) := by abel
      _ = ∑ c, C.σ b c - ∑ c, C.σ a c := by rw [h2]; abel
  have hS : ∀ a b, a ≠ b → ∑ c, C.σ b c - ∑ c, C.σ a c ∈ C.S a b := by
    intro a b hab
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hoff a b hab : (C.S a b).card = 1)
    have hσ : C.σ a b = x := by
      unfold FreeChart.σ
      rw [hx, Finset.sum_singleton]
    rw [← key a b hab, hσ, hx]
    exact Finset.mem_singleton_self x
  have hadj : ∀ a b, a ≠ b →
      G.Adj (C.Ψ (a, ∑ c, C.σ a c)) (C.Ψ (b, ∑ c, C.σ b c)) :=
    fun a b hab => (C.adj_iff_sub_mem a b _ _).mpr (hS a b hab)
  have h01 := hadj 0 1 (by decide)
  have hcard := hG.card_commonNeighborFinset_adj h01
  have hsub : ({C.Ψ (2, ∑ c, C.σ 2 c), C.Ψ (3, ∑ c, C.σ 3 c)} : Finset V) ⊆
      G.commonNeighborFinset (C.Ψ (0, ∑ c, C.σ 0 c)) (C.Ψ (1, ∑ c, C.σ 1 c)) := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [SimpleGraph.mem_commonNeighborFinset]
    rcases hv with rfl | rfl
    · exact ⟨hadj 0 2 (by decide), hadj 1 2 (by decide)⟩
    · exact ⟨hadj 0 3 (by decide), hadj 1 3 (by decide)⟩
  have hne : C.Ψ (2, ∑ c, C.σ 2 c) ≠ C.Ψ (3, ∑ c, C.σ 3 c) := fun e =>
    absurd (Prod.mk.inj (C.inj e)).1 (by decide)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne, hcard] at hle
  omega

end PlaneCounts

end Conway99
