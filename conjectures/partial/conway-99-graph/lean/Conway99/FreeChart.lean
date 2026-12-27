module

public import Conway99.OrbitChart

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure FreeChart (G : SimpleGraph V) (n : ℕ) (A : Type) [AddCommGroup A] where
  act : A → SimpleGraph.Aut G
  act_add : ∀ c d : A, act (c + d) = act c * act d
  Ψ : Fin n × A → V
  inj : Function.Injective Ψ
  shift : ∀ (a : Fin n) (j c : A), act c (Ψ (a, j)) = Ψ (a, j + c)

namespace FreeChart

variable {G : SimpleGraph V} {n : ℕ} {A : Type} [AddCommGroup A] (C : FreeChart G n A)

omit [Fintype V] [DecidableEq V] in
theorem adj_shift (c : A) (a b : Fin n) (i j : A) :
    G.Adj (C.Ψ (a, i + c)) (C.Ψ (b, j + c)) ↔ G.Adj (C.Ψ (a, i)) (C.Ψ (b, j)) := by
  rw [← C.shift a i c, ← C.shift b j c]
  exact (C.act c).map_rel_iff

omit [Fintype V] [DecidableEq V] in
theorem act_zero : C.act 0 = 1 := by
  have h := C.act_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one (C.act 0)).symm)

omit [Fintype V] [DecidableEq V] in
theorem act_neg_act (c : A) (v : V) : C.act (-c) (C.act c v) = v := by
  rw [← SimpleGraph.Aut.mul_apply, ← C.act_add, neg_add_cancel, C.act_zero]
  rfl

variable [Fintype A] [DecidableEq A]

def rest : Finset V := univ.filter fun v => ∀ x, C.Ψ x ≠ v

omit [DecidableEq A] in
theorem mem_rest (v : V) : v ∈ C.rest ↔ ∀ x, C.Ψ x ≠ v := by
  simp [rest]

omit [DecidableEq A] in
theorem act_mem_rest (c : A) (w : V) (hw : w ∈ C.rest) : C.act c w ∈ C.rest := by
  rw [C.mem_rest] at hw ⊢
  rintro ⟨a, j⟩ h
  refine hw (a, j - c) ?_
  have h2 := congrArg (C.act (-c)) h
  rw [C.act_neg_act, C.shift] at h2
  rw [← h2, sub_eq_add_neg]

omit [DecidableEq A] in
theorem sum_eq (f : V → ℕ) : ∑ v, f v = ∑ w ∈ C.rest, f w + ∑ x, f (C.Ψ x) := by
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
    (fun v => ∀ x, C.Ψ x ≠ v) f
  have h2 : (Finset.univ.filter fun v => ¬ ∀ x, C.Ψ x ≠ v) = Finset.univ.image C.Ψ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_forall,
      not_not]
  rw [h2, Finset.sum_image (fun x _ y _ h => C.inj h)] at h1
  rw [← h1]
  rfl

omit [DecidableEq A] in
theorem card_eq : Fintype.card V = C.rest.card + n * Fintype.card A := by
  have h := C.sum_eq fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
    Fintype.card_fin] at h
  exact h

variable [DecidableRel G.Adj]

def S (a b : Fin n) : Finset A := univ.filter fun t => G.Adj (C.Ψ (a, 0)) (C.Ψ (b, t))

def R (a b : Fin n) : ℕ := (C.S a b).card

def restNb (a : Fin n) : ℕ := (C.rest.filter fun w => G.Adj (C.Ψ (a, 0)) w).card

def restCommon (a b : Fin n) (h : A) : ℕ :=
  (C.rest.filter fun w => G.Adj (C.Ψ (a, 0)) w ∧ G.Adj (C.Ψ (b, h)) w).card

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem mem_S (a b : Fin n) (t : A) : t ∈ C.S a b ↔ G.Adj (C.Ψ (a, 0)) (C.Ψ (b, t)) := by
  simp [S]

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem adj_iff_sub_mem (a b : Fin n) (i j : A) :
    G.Adj (C.Ψ (a, i)) (C.Ψ (b, j)) ↔ j - i ∈ C.S a b := by
  have h := C.adj_shift i a b 0 (j - i)
  rw [zero_add, sub_add_cancel] at h
  rw [C.mem_S]
  exact h

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem mem_S_neg (a b : Fin n) (t : A) : t ∈ C.S a b ↔ -t ∈ C.S b a := by
  rw [C.mem_S, G.adj_comm, C.adj_iff_sub_mem b a t 0, zero_sub]

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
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

omit [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem zero_notMem_S (a : Fin n) : (0 : A) ∉ C.S a a := by
  rw [C.mem_S]
  exact G.not_adj_self _

omit [AddCommGroup A] in
theorem sum_boole_mem (T : Finset A) : ∑ t : A, (if t ∈ T then 1 else 0) = T.card := by
  rw [Finset.sum_boole]
  simp

omit [DecidableEq A] in
theorem sum_R (hG : IsConway99 G) (a : Fin n) : ∑ b, C.R a b + C.restNb a = 14 := by
  have h := hG.degree_eq (C.Ψ (a, 0))
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type] at h
  rw [← h, add_comm]
  congr 1
  · unfold restNb
    rw [Finset.card_filter]
  · refine Finset.sum_congr rfl fun b _ => ?_
    unfold R S
    rw [Finset.card_filter]

theorem card_common (a b : Fin n) (j : A) :
    (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card =
      C.restCommon a b j + ∑ c : Fin n, ∑ t : A,
        (if t ∈ C.S a c then 1 else 0) * (if t - j ∈ C.S b c then 1 else 0) := by
  have hset : G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j)) =
      univ.filter fun x => G.Adj (C.Ψ (a, 0)) x ∧ G.Adj (C.Ψ (b, j)) x := by
    ext x
    simp
  rw [hset, Finset.card_filter, C.sum_eq, Fintype.sum_prod_type]
  congr 1
  · unfold restCommon
    rw [Finset.card_filter]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    have e1 : G.Adj (C.Ψ (a, 0)) (C.Ψ (c, t)) ↔ t ∈ C.S a c := (C.mem_S a c t).symm
    have e2 : G.Adj (C.Ψ (b, j)) (C.Ψ (c, t)) ↔ t - j ∈ C.S b c := C.adj_iff_sub_mem b c j t
    by_cases h1 : t ∈ C.S a c <;> by_cases h2 : t - j ∈ C.S b c <;> simp [h1, h2, e1, e2]

theorem sum_card_common (a b : Fin n) :
    ∑ j : A, (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card =
      ∑ j : A, C.restCommon a b j + ∑ c, C.R a c * C.R b c := by
  simp_rw [C.card_common a b]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ t : A,
      ∑ j : A, (if t ∈ C.S a c then 1 else 0) * (if t - j ∈ C.S b c then 1 else 0) =
      (if t ∈ C.S a c then 1 else 0) * C.R b c := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have h := Equiv.sum_comp (Equiv.subLeft t) (fun j : A => if j ∈ C.S b c then 1 else 0)
    simp only [Equiv.subLeft_apply] at h
    rw [h, sum_boole_mem]
    rfl
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_boole_mem]
  rfl

theorem quadratic (hG : IsConway99 G) (a b : Fin n) :
    ∑ c, C.R a c * C.R b c + C.R a b + ∑ h : A, C.restCommon a b h =
      2 * Fintype.card A + if a = b then 12 else 0 := by
  have h1 := C.sum_card_common a b
  have h2 : ∑ j : A, ((G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, j))).card +
      (if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, j)) then 1 else 0)) =
      ∑ j : A, (2 + (if C.Ψ (a, 0) = C.Ψ (b, j) then 12 else 0)) :=
    Finset.sum_congr rfl fun j _ => OrbitChart.card_common_add_adj hG _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h2
  have h3 : ∑ j : A, (if G.Adj (C.Ψ (a, 0)) (C.Ψ (b, j)) then 1 else 0) = C.R a b := by
    unfold R S
    rw [Finset.card_filter]
  have h4 : ∑ _j : A, 2 = 2 * Fintype.card A := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h5 : ∑ j : A, (if C.Ψ (a, 0) = C.Ψ (b, j) then 12 else 0) =
      if a = b then 12 else 0 := by
    by_cases hab : a = b
    · subst hab
      have : ∀ j : A, (C.Ψ (a, 0) = C.Ψ (a, j)) ↔ (0 = j) := by
        intro j
        constructor
        · intro h
          exact (Prod.mk.inj (C.inj h)).2
        · intro h
          rw [h]
      simp [this]
    · have : ∀ j : A, ¬ (C.Ψ (a, 0) = C.Ψ (b, j)) := by
        intro j h
        exact hab (Prod.mk.inj (C.inj h)).1
      simp [this, hab]
  rw [h3, h4, h5] at h2
  omega

theorem card_moved (c : A) :
    (movedToNeighborFinset (C.act c)).card =
      (C.rest.filter fun w => G.Adj w (C.act c w)).card +
        Fintype.card A * ∑ a : Fin n, (if c ∈ C.S a a then 1 else 0) := by
  unfold movedToNeighborFinset
  rw [Finset.card_filter, C.sum_eq, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  · rw [Finset.card_filter]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hterm : ∀ i : A,
        (if G.Adj (C.Ψ (a, i)) ((C.act c) (C.Ψ (a, i))) then 1 else 0) =
          if c ∈ C.S a a then 1 else 0 := by
      intro i
      rw [C.shift]
      have h := C.adj_iff_sub_mem a a i (i + c)
      rw [add_sub_cancel_left] at h
      by_cases hm : c ∈ C.S a a
      · simp [hm, h.mpr hm]
      · have hn : ¬ G.Adj (C.Ψ (a, i)) (C.Ψ (a, i + c)) := fun hadj => hm (h.mp hadj)
        simp [hm, hn]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]

omit [DecidableEq A] in
theorem restNb_eq_zero (hfull : C.rest = ∅) (a : Fin n) : C.restNb a = 0 := by
  unfold restNb
  rw [hfull, Finset.filter_empty, Finset.card_empty]

omit [DecidableEq A] in
theorem restCommon_eq_zero (hfull : C.rest = ∅) (a b : Fin n) (h : A) :
    C.restCommon a b h = 0 := by
  unfold restCommon
  rw [hfull, Finset.filter_empty, Finset.card_empty]

def σ (a b : Fin n) : A := ∑ t ∈ C.S a b, t

omit [Fintype V] [DecidableEq V] in
theorem moment_inner (a b c : Fin n) :
    ∑ h : A, (∑ t : A, (if t ∈ C.S a c then 1 else 0) * (if t - h ∈ C.S b c then 1 else 0)) • h =
      C.R b c • C.σ a c - C.R a c • C.σ b c := by
  have hin : ∀ t : A, ∑ h : A, (if t - h ∈ C.S b c then 1 else 0) • h =
      C.R b c • t - C.σ b c := by
    intro t
    have h1 : ∀ h : A, (if t - h ∈ C.S b c then 1 else 0) • h =
        if t - h ∈ C.S b c then t - (t - h) else 0 := by
      intro h
      split_ifs
      · rw [one_smul, sub_sub_cancel]
      · rw [zero_smul]
    rw [Finset.sum_congr rfl fun h _ => h1 h]
    have h2 := Equiv.sum_comp (Equiv.subLeft t) (fun u : A => if u ∈ C.S b c then t - u else 0)
    simp only [Equiv.subLeft_apply] at h2
    rw [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const]
    rfl
  calc ∑ h : A, (∑ t : A, (if t ∈ C.S a c then 1 else 0) *
        (if t - h ∈ C.S b c then 1 else 0)) • h
      = ∑ h : A, ∑ t : A, (if t ∈ C.S a c then 1 else 0) •
          ((if t - h ∈ C.S b c then 1 else 0) • h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun t _ => mul_smul _ _ _
    _ = ∑ t : A, (if t ∈ C.S a c then 1 else 0) •
          ∑ h : A, (if t - h ∈ C.S b c then 1 else 0) • h := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => (Finset.smul_sum).symm
    _ = ∑ t : A, (if t ∈ C.S a c then C.R b c • t - C.σ b c else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hin t]
        split_ifs
        · rw [one_smul]
        · rw [zero_smul]
    _ = C.R b c • C.σ a c - C.R a c • C.σ b c := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_const,
          ← Finset.smul_sum]
        rfl

theorem first_moment (hG : IsConway99 G) (hfull : C.rest = ∅) (a b : Fin n) (hab : a ≠ b) :
    (2 : ℕ) • ∑ h : A, h = C.σ a b + ∑ c, (C.R b c • C.σ a c - C.R a c • C.σ b c) := by
  have hrc : ∀ h : A, C.restCommon a b h = 0 := C.restCommon_eq_zero hfull a b
  have hcard : ∀ h : A, (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, h))).card +
      (if h ∈ C.S a b then 1 else 0) = 2 := by
    intro h
    have h1 := OrbitChart.card_common_add_adj hG (C.Ψ (a, 0)) (C.Ψ (b, h))
    have hne : C.Ψ (a, 0) ≠ C.Ψ (b, h) := fun e => hab (Prod.mk.inj (C.inj e)).1
    simp only [hne, ↓reduceIte, add_zero] at h1
    rw [← h1]
    congr 1
    by_cases hm : h ∈ C.S a b
    · simp [hm, (C.mem_S a b h).mp hm]
    · have : ¬ G.Adj (C.Ψ (a, 0)) (C.Ψ (b, h)) := fun e => hm ((C.mem_S a b h).mpr e)
      simp [hm, this]
  have h2 : ∑ h : A, ((G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, h))).card +
      (if h ∈ C.S a b then 1 else 0)) • h = ∑ h : A, (2 : ℕ) • h :=
    Finset.sum_congr rfl fun h _ => by rw [hcard h]
  simp only [add_smul, Finset.sum_add_distrib] at h2
  rw [← Finset.smul_sum] at h2
  rw [← h2]
  have h3 : ∑ h : A, (if h ∈ C.S a b then 1 else 0) • h = C.σ a b := by
    have : ∀ h : A, (if h ∈ C.S a b then 1 else 0) • h = if h ∈ C.S a b then h else 0 := by
      intro h
      split_ifs
      · rw [one_smul]
      · rw [zero_smul]
    rw [Finset.sum_congr rfl fun h _ => this h, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have h4 : ∑ h : A, (G.commonNeighborFinset (C.Ψ (a, 0)) (C.Ψ (b, h))).card • h =
      ∑ c, (C.R b c • C.σ a c - C.R a c • C.σ b c) := by
    simp_rw [C.card_common a b, hrc, zero_add, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← C.moment_inner a b c]
    exact Finset.sum_congr rfl fun h _ => (Finset.sum_smul).symm
  rw [h3, h4, add_comm]

end FreeChart

theorem exists_freeChart {G : SimpleGraph V} {A : Type} [AddCommGroup A] [Fintype A]
    (act : A → SimpleGraph.Aut G) (hadd : ∀ c d : A, act (c + d) = act c * act d) :
    ∃ (n : ℕ) (C : FreeChart G n A), C.act = act ∧
      ∀ v, v ∈ C.rest ↔ ∃ c : A, c ≠ 0 ∧ act c v = v := by
  classical
  have hzero : act 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one (act 0)).symm)
  have hcancel : ∀ (c : A) (v : V), act (-c) (act c v) = v := by
    intro c v
    rw [← SimpleGraph.Aut.mul_apply, ← hadd, neg_add_cancel, hzero]
    rfl
  have hinv : ∀ (c : A) (v : V),
      (∀ e : A, e ≠ 0 → act e v ≠ v) →
      ∀ e : A, e ≠ 0 →
        act e (act c v) ≠ act c v := by
    intro c v hv e he h
    apply hv e he
    have h2 : act c (act e v) = act c v := by
      rw [← SimpleGraph.Aut.mul_apply, ← hadd, add_comm, hadd, SimpleGraph.Aut.mul_apply]
      exact h
    have h3 := congrArg (fun w => act (-c) w) h2
    simp only [hcancel] at h3
    exact h3
  let s : Setoid {v : V // ∀ e : A, e ≠ 0 → act e v ≠ v} :=
    { r := fun v w => ∃ c, act c v.1 = w.1
      iseqv :=
        { refl := fun v => ⟨0, by rw [hzero]; rfl⟩
          symm := by
            rintro v w ⟨c, hc⟩
            exact ⟨-c, by rw [← hc, hcancel]⟩
          trans := by
            rintro u v w ⟨c, hc⟩ ⟨d, hd⟩
            exact ⟨d + c, by rw [hadd, SimpleGraph.Aut.mul_apply, hc, hd]⟩ } }
  let ψ : Quotient s × A → V := fun x =>
    act x.2 (Quotient.out x.1).1
  have hinj : Function.Injective ψ := by
    rintro ⟨ω, c⟩ ⟨ω', c'⟩ h
    change act c (Quotient.out ω).1 = act c' (Quotient.out ω').1 at h
    have hrel : s.r (Quotient.out ω) (Quotient.out ω') := by
      refine ⟨-c' + c, ?_⟩
      rw [hadd, SimpleGraph.Aut.mul_apply, h, hcancel]
    have hω : ω = ω' := by
      rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
      exact Quotient.sound hrel
    subst hω
    have hfix : act (-c' + c) (Quotient.out ω).1 = (Quotient.out ω).1 := by
      rw [hadd, SimpleGraph.Aut.mul_apply, h, hcancel]
    have hcc : -c' + c = 0 := by
      by_contra hne
      exact (Quotient.out ω).2 _ hne hfix
    have : c = c' := (neg_add_eq_zero.mp hcc).symm
    rw [this]
  have : Fintype (Quotient s) := Fintype.ofFinite _
  let e : Fin (Fintype.card (Quotient s)) × A ≃
      Quotient s × A :=
    Equiv.prodCongr (Fintype.equivFin (Quotient s)).symm (Equiv.refl _)
  refine ⟨Fintype.card (Quotient s),
    { act := act
      act_add := hadd
      Ψ := fun x => ψ (e x)
      inj := hinj.comp e.injective
      shift := fun a j c => ?_ }, rfl, fun v => ?_⟩
  · change act c (act j (Quotient.out (e (a, j)).1).1) =
      act (j + c) (Quotient.out (e (a, j + c)).1).1
    rw [← SimpleGraph.Aut.mul_apply, ← hadd, add_comm c j]
    rfl
  · rw [FreeChart.mem_rest]
    constructor
    · intro hv
      by_contra hcon
      push Not at hcon
      obtain ⟨c, hc⟩ : s.r (Quotient.out (Quotient.mk s ⟨v, hcon⟩)) ⟨v, hcon⟩ :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s ⟨v, hcon⟩))
      refine hv (e.symm (Quotient.mk s ⟨v, hcon⟩, c)) ?_
      change ψ (e (e.symm (Quotient.mk s ⟨v, hcon⟩, c))) = v
      rw [Equiv.apply_symm_apply]
      exact hc
    · rintro ⟨c, hc, hcv⟩ x hx
      have hfreeΨ : ∀ e' : A, e' ≠ 0 → act e' v ≠ v := by
        rw [← hx]
        exact hinv (e x).2 (Quotient.out (e x).1).1 (Quotient.out (e x).1).2
      exact hfreeΨ c hc hcv

end Conway99
