module

public import Conway99.Involutions
public import Conway99.ShiftForm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section OrbitChart

variable {V : Type*} [Fintype V] [DecidableEq V]

structure OrbitChart (G : SimpleGraph V) (n p : ℕ) where
  ρ : SimpleGraph.Aut G
  Ψ : Fin n × ZMod p → V
  inj : Function.Injective Ψ
  pow_eq : ρ ^ p = 1
  shift : ∀ (a : Fin n) (j c : ZMod p), (ρ ^ c.val) (Ψ (a, j)) = Ψ (a, j + c)
  cover : ∀ v : V, ρ v = v ∨ ∃ x, Ψ x = v
  moved : ∀ x, ρ (Ψ x) ≠ Ψ x

namespace OrbitChart

variable {G : SimpleGraph V} {n p : ℕ} [NeZero p] (C : OrbitChart G n p)

omit [Fintype V] [DecidableEq V] [NeZero p] in
theorem pow_fixed (w : V) (hw : C.ρ w = w) (k : ℕ) : (C.ρ ^ k) w = w := by
  rw [SimpleGraph.Aut.pow_apply]
  exact Function.iterate_fixed hw k

omit [Fintype V] [DecidableEq V] [NeZero p] in
theorem pow_natCast (k : ℕ) (a : Fin n) (j : ZMod p) :
    (C.ρ ^ k) (C.Ψ (a, j)) = C.Ψ (a, j + (k : ZMod p)) := by
  rw [← C.shift a j (k : ZMod p), ZMod.val_natCast, ← pow_eq_pow_mod k C.pow_eq]

omit [Fintype V] [DecidableEq V] [NeZero p] in
theorem adj_shift (c : ZMod p) (a b : Fin n) (i j : ZMod p) :
    G.Adj (C.Ψ (a, i + c)) (C.Ψ (b, j + c)) ↔ G.Adj (C.Ψ (a, i)) (C.Ψ (b, j)) := by
  rw [← C.shift a i c, ← C.shift b j c]
  exact (C.ρ ^ c.val).map_rel_iff

omit [Fintype V] [DecidableEq V] [NeZero p] in
theorem adj_fixed (w : V) (hw : C.ρ w = w) (a : Fin n) (i j : ZMod p) :
    G.Adj w (C.Ψ (a, i)) ↔ G.Adj w (C.Ψ (a, j)) := by
  have h := (C.ρ ^ (j - i).val).map_rel_iff (a := w) (b := C.Ψ (a, i))
  rw [C.pow_fixed w hw, C.shift a i (j - i), add_sub_cancel] at h
  exact h.symm

omit [Fintype V] [DecidableEq V] [NeZero p] in
theorem not_fixed_iff (v : V) : C.ρ v ≠ v ↔ ∃ x, C.Ψ x = v := by
  constructor
  · intro h
    rcases C.cover v with h1 | h1
    · exact (h h1).elim
    · exact h1
  · rintro ⟨x, rfl⟩
    exact C.moved x

theorem sum_eq (f : V → ℕ) :
    ∑ v, f v = ∑ w ∈ fixedFinset C.ρ, f w + ∑ x, f (C.Ψ x) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun v => C.ρ v = v) f
  have h2 : (Finset.univ.filter fun v => ¬ C.ρ v = v) = Finset.univ.image C.Ψ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact C.not_fixed_iff v
  rw [h2, Finset.sum_image (fun x _ y _ h => C.inj h)] at h1
  rw [← h1]
  rfl

variable [DecidableRel G.Adj]

def S (a b : Fin n) : Finset (ZMod p) := univ.filter fun t => G.Adj (C.Ψ (a, 0)) (C.Ψ (b, t))

def R (a b : Fin n) : ℕ := (C.S a b).card

def fixNb (a : Fin n) : ℕ := ((fixedFinset C.ρ).filter fun w => G.Adj (C.Ψ (a, 0)) w).card

def fixCommon (a b : Fin n) : ℕ :=
  ((fixedFinset C.ρ).filter fun w => G.Adj (C.Ψ (a, 0)) w ∧ G.Adj (C.Ψ (b, 0)) w).card

omit [Fintype V] [DecidableEq V] in
theorem mem_S (a b : Fin n) (t : ZMod p) : t ∈ C.S a b ↔ G.Adj (C.Ψ (a, 0)) (C.Ψ (b, t)) := by
  simp [S]

omit [Fintype V] [DecidableEq V] in
theorem adj_iff_sub_mem (a b : Fin n) (i j : ZMod p) :
    G.Adj (C.Ψ (a, i)) (C.Ψ (b, j)) ↔ j - i ∈ C.S a b := by
  have h := C.adj_shift i a b 0 (j - i)
  rw [zero_add, sub_add_cancel] at h
  rw [C.mem_S]
  exact h

omit [Fintype V] [DecidableEq V] in
theorem mem_S_neg (a b : Fin n) (t : ZMod p) : t ∈ C.S a b ↔ -t ∈ C.S b a := by
  rw [C.mem_S, G.adj_comm, C.adj_iff_sub_mem b a t 0, zero_sub]

omit [Fintype V] [DecidableEq V] in
theorem R_comm (a b : Fin n) : C.R a b = C.R b a := by
  unfold R
  refine Finset.card_bij (fun t _ => -t) ?_ ?_ ?_
  · intro t ht
    exact (C.mem_S_neg a b t).mp ht
  · intro t₁ _ t₂ _ h
    exact neg_injective h
  · intro t ht
    refine ⟨-t, ?_, neg_neg t⟩
    rw [C.mem_S_neg a b (-t), neg_neg]
    exact ht

omit [Fintype V] [DecidableEq V] in
theorem zero_notMem_S (a : Fin n) : (0 : ZMod p) ∉ C.S a a := by
  rw [C.mem_S]
  exact G.not_adj_self _

theorem sum_boole_mem (T : Finset (ZMod p)) :
    ∑ t : ZMod p, (if t ∈ T then 1 else 0) = T.card := by
  rw [Finset.sum_boole]
  simp

theorem sum_R (hG : IsConway99 G) (a : Fin n) : ∑ b, C.R a b + C.fixNb a = 14 := by
  have h := hG.degree_eq (C.Ψ (a, 0))
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type] at h
  rw [← h, add_comm]
  congr 1
  · unfold fixNb
    rw [Finset.card_filter]
  · refine Finset.sum_congr rfl fun b _ => ?_
    unfold R S
    rw [Finset.card_filter]

theorem card_common_add_adj (hG : IsConway99 G) (u w : V) :
    (G.commonNeighborFinset u w).card + (if G.Adj u w then 1 else 0) =
      2 + (if u = w then 12 else 0) := by
  by_cases huw : u = w
  · subst huw
    have h1 : G.commonNeighborFinset u u = G.neighborFinset u := by
      simp [SimpleGraph.commonNeighborFinset]
    have h2 := hG.degree_eq u
    unfold SimpleGraph.degree at h2
    rw [h1, h2]
    simp [G.not_adj_self]
  · by_cases hadj : G.Adj u w
    · rw [hG.card_commonNeighborFinset_adj hadj]
      simp [hadj, huw]
    · rw [hG.card_commonNeighborFinset_not_adj huw hadj]
      simp [hadj, huw]

theorem card_common (a b : Fin n) (j : ZMod p) :
    (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card =
      C.fixCommon a b + ∑ c : Fin n, ∑ t : ZMod p,
        (if t ∈ C.S a c then 1 else 0) * (if t - j ∈ C.S b c then 1 else 0) := by
  have hset : G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j)) =
      univ.filter fun x => G.Adj (C.Ψ (a, 0)) x ∧ G.Adj (C.Ψ (b, j)) x := by
    ext x
    simp
  rw [hset, Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]
  congr 1
  · unfold fixCommon
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw' : C.ρ w = w := (Finset.mem_filter.mp hw).2
    have e : G.Adj (C.Ψ (b, j)) w ↔ G.Adj (C.Ψ (b, 0)) w := by
      rw [G.adj_comm, G.adj_comm (C.Ψ (b, 0))]
      exact C.adj_fixed w hw' b j 0
    by_cases h1 : G.Adj (C.Ψ (a, 0)) w <;> by_cases h2 : G.Adj (C.Ψ (b, 0)) w <;>
      simp [h1, h2, e]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    have e1 : G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ↔ t ∈ C.S a c := (C.mem_S a c t).symm
    have e2 : G.Adj (C.Ψ (b, j)) (C.Ψ (c, t)) ↔ t - j ∈ C.S b c := C.adj_iff_sub_mem b c j t
    by_cases h1 : t ∈ C.S a c <;> by_cases h2 : t - j ∈ C.S b c <;> simp [h1, h2, e1, e2]

theorem sum_card_common (a b : Fin n) :
    ∑ j : ZMod p, (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card =
      p * C.fixCommon a b + ∑ c, C.R a c * C.R b c := by
  simp_rw [C.card_common a b]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ t : ZMod p,
      ∑ j : ZMod p, (if t ∈ C.S a c then 1 else 0) * (if t - j ∈ C.S b c then 1 else 0) =
      (if t ∈ C.S a c then 1 else 0) * C.R b c := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have h := Equiv.sum_comp (Equiv.subLeft t)
      (fun j : ZMod p => if j ∈ C.S b c then 1 else 0)
    simp only [Equiv.subLeft_apply] at h
    rw [h, sum_boole_mem]
    rfl
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_boole_mem]
  rfl

theorem quadratic (hG : IsConway99 G) (a b : Fin n) :
    ∑ c, C.R a c * C.R b c + C.R a b + p * C.fixCommon a b =
      2 * p + if a = b then 12 else 0 := by
  have h1 := C.sum_card_common a b
  have h2 : ∑ j : ZMod p, ((G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card +
      (if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, j)) then 1 else 0)) =
      ∑ j : ZMod p, (2 + (if C.Ψ (a, 0) = C.Ψ (b, j) then 12 else 0)) :=
    Finset.sum_congr rfl fun j _ => card_common_add_adj hG _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h2
  have h3 : ∑ j : ZMod p, (if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, j)) then 1 else 0) = C.R a b := by
    unfold R S
    rw [Finset.card_filter]
  have h4 : ∑ _j : ZMod p, 2 = 2 * p := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
  have h5 : ∑ j : ZMod p, (if C.Ψ (a, 0) = C.Ψ (b, j) then 12 else 0) =
      if a = b then 12 else 0 := by
    by_cases hab : a = b
    · subst hab
      have : ∀ j : ZMod p, (C.Ψ (a, 0) = C.Ψ (a, j)) ↔ (0 = j) := by
        intro j
        constructor
        · intro h
          exact (Prod.mk.inj (C.inj h)).2
        · intro h
          rw [h]
      simp [this]
    · have : ∀ j : ZMod p, ¬ (C.Ψ (a, 0) = C.Ψ (b, j)) := by
        intro j h
        exact hab (Prod.mk.inj (C.inj h)).1
      simp [this, hab]
  rw [h3, h4, h5] at h2
  omega

theorem card_filter_sub_le (a : Fin n) (j : ZMod p) :
    ((C.S a a).filter fun t => t - j ∈ C.S a a).card ≤
      (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (a, j))).card := by
  refine Finset.card_le_card_of_injOn (fun t => C.Ψ (a, t)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, SimpleGraph.mem_commonNeighborFinset]
    exact ⟨(C.mem_S a a t).mp ht.1, (C.adj_iff_sub_mem a a j t).mpr ht.2⟩
  · intro t₁ _ t₂ _ h
    exact (Prod.mk.inj (C.inj h)).2

theorem card_moved_pow (k : ℕ) :
    (movedToNeighborFinset (C.ρ ^ k)).card =
      p * ∑ a : Fin n, (if (k : ZMod p) ∈ C.S a a then 1 else 0) := by
  unfold movedToNeighborFinset
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]
  have hfix : ∑ w ∈ fixedFinset C.ρ, (if G.Adj w ((C.ρ ^ k) w) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw' : C.ρ w = w := (Finset.mem_filter.mp hw).2
    rw [C.pow_fixed w hw' k]
    simp [G.not_adj_self]
  rw [hfix, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∀ i : ZMod p,
      (if G.Adj (C.Ψ (a, i)) ((C.ρ ^ k) (C.Ψ (a, i))) then 1 else 0) =
        if (k : ZMod p) ∈ C.S a a then 1 else 0 := by
    intro i
    rw [C.pow_natCast]
    have h := C.adj_iff_sub_mem a a i (i + (k : ZMod p))
    rw [add_sub_cancel_left] at h
    by_cases hm : (k : ZMod p) ∈ C.S a a
    · simp [hm, h.mpr hm]
    · have hn : ¬ G.Adj (C.Ψ (a, i)) (C.Ψ (a, i + (k : ZMod p))) := fun hadj => hm (h.mp hadj)
      simp [hm, hn]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]

theorem sum_range_mem (T : Finset (ZMod p)) :
    ∑ j ∈ Finset.range p, (if (j : ZMod p) ∈ T then 1 else 0) = T.card := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij (fun j _ => (j : ZMod p)) ?_ ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j₁ h₁ j₂ h₂ h
    have hl₁ := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have hl₂ := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1
    have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ p).mp h
    rw [Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at hmod
    exact hmod
  · intro t ht
    refine ⟨t.val, ?_, ZMod.natCast_zmod_val t⟩
    rw [Finset.mem_filter, Finset.mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt t, ht⟩

end OrbitChart

theorem exists_orbitChart {G : SimpleGraph V} {p : ℕ} [NeZero p] (ρ : SimpleGraph.Aut G)
    (hρ : ρ ^ p = 1)
    (hfree : ∀ j : ℕ, 0 < j → j < p → ∀ v, ρ v ≠ v → (ρ ^ j) v ≠ v) :
    ∃ (n : ℕ) (C : OrbitChart G n p), C.ρ = ρ := by
  classical
  have hpos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmod : ∀ m : ℕ, ρ ^ m = ρ ^ (m % p) := fun m => pow_eq_pow_mod m hρ
  have hback := pow_back ρ hρ hpos
  let s : Setoid {v : V // ρ v ≠ v} :=
    { r := fun x y => ∃ j : ℕ, (ρ ^ j) x.1 = y.1
      iseqv := by
        refine ⟨fun x => ⟨0, rfl⟩, ?_, ?_⟩
        · rintro x y ⟨j, h⟩
          exact ⟨j * (p - 1), hback j x.1 y.1 h⟩
        · rintro x y z ⟨j, h1⟩ ⟨k, h2⟩
          exact ⟨k + j, by rw [pow_add, SimpleGraph.Aut.mul_apply, h1, h2]⟩ }
  let ψ : Quotient s × ZMod p → V := fun x => (ρ ^ x.2.val) (Quotient.out x.1).1
  have hshift : ∀ (ω : Quotient s) (j c : ZMod p), (ρ ^ c.val) (ψ (ω, j)) = ψ (ω, j + c) := by
    intro ω j c
    change (ρ ^ c.val) ((ρ ^ j.val) (Quotient.out ω).1) = (ρ ^ (j + c).val) (Quotient.out ω).1
    rw [← SimpleGraph.Aut.mul_apply, ← pow_add, ZMod.val_add, ← hmod, add_comm]
  have hmoved : ∀ x, ρ (ψ x) ≠ ψ x := by
    rintro ⟨ω, j⟩ h
    change ρ ((ρ ^ j.val) (Quotient.out ω).1) = (ρ ^ j.val) (Quotient.out ω).1 at h
    rw [← SimpleGraph.Aut.mul_apply, ← pow_succ', pow_succ, SimpleGraph.Aut.mul_apply] at h
    exact (Quotient.out ω).2 ((ρ ^ j.val).injective h)
  have hinj : Function.Injective ψ := by
    rintro ⟨ω, j⟩ ⟨ω', j'⟩ h
    change (ρ ^ j.val) (Quotient.out ω).1 = (ρ ^ j'.val) (Quotient.out ω').1 at h
    have hrel : s.r (Quotient.out ω) (Quotient.out ω') := by
      refine ⟨j'.val * (p - 1) + j.val, ?_⟩
      rw [pow_add, SimpleGraph.Aut.mul_apply, h]
      exact hback _ _ _ rfl
    have hω : ω = ω' := by
      have := Quotient.sound hrel
      simpa using this
    subst hω
    have hval : j.val = j'.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have hj' := ZMod.val_lt j'
        apply hfree (j'.val - j.val) (by omega) (by omega) (Quotient.out ω).1 (Quotient.out ω).2
        apply (ρ ^ j.val).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : j.val + (j'.val - j.val) = j'.val := by omega
        rw [this]
        exact h.symm
      · have hj := ZMod.val_lt j
        apply hfree (j.val - j'.val) (by omega) (by omega) (Quotient.out ω).1 (Quotient.out ω).2
        apply (ρ ^ j'.val).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : j'.val + (j.val - j'.val) = j.val := by omega
        rw [this]
        exact h
    have hjj : j = j' := ZMod.val_injective p hval
    rw [hjj]
  have hcover : ∀ v : V, ρ v = v ∨ ∃ x, ψ x = v := by
    intro v
    by_cases hv : ρ v = v
    · exact Or.inl hv
    · right
      obtain ⟨k, hk⟩ : s.r (Quotient.out (Quotient.mk s ⟨v, hv⟩)) ⟨v, hv⟩ := Quotient.mk_out _
      refine ⟨(Quotient.mk s ⟨v, hv⟩, (k : ZMod p)), ?_⟩
      change (ρ ^ (k : ZMod p).val) (Quotient.out (Quotient.mk s ⟨v, hv⟩)).1 = v
      rw [ZMod.val_natCast, ← hmod]
      exact hk
  have : Fintype (Quotient s) := Fintype.ofFinite _
  let e : Fin (Fintype.card (Quotient s)) × ZMod p ≃ Quotient s × ZMod p :=
    Equiv.prodCongr (Fintype.equivFin (Quotient s)).symm (Equiv.refl _)
  refine ⟨Fintype.card (Quotient s),
    { ρ := ρ
      Ψ := fun x => ψ (e x)
      inj := hinj.comp e.injective
      pow_eq := hρ
      shift := fun a j c => hshift _ j c
      cover := fun v => by
        rcases hcover v with h | ⟨x, hx⟩
        · exact Or.inl h
        · exact Or.inr ⟨e.symm x, by simp [hx]⟩
      moved := fun x => hmoved (e x) }, rfl⟩

end OrbitChart

end Conway99
