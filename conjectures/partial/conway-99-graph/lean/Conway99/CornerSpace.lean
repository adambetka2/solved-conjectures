module

public import Conway99.Diagonal
public import Conway99.ProjectionBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.CornerForms

open Finset Matrix Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v w a b c : V}

abbrev Site (V : Type*) := V × V × V

def Corner (G : _root_.SimpleGraph V) (x u v : V) : Prop :=
  G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ ¬ G.Adj u v

instance cornerDec (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u v : V) :
    Decidable (Corner G x u v) := by unfold Corner; infer_instance

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Corner.swap (p : Corner G x u v) : Corner G x v u :=
  ⟨p.2.1, p.1, p.2.2.1.symm, fun e => p.2.2.2 e.symm⟩

noncomputable def mate (h : G.IsSRGWith 99 14 1 2) (x v : V) : V :=
  if e : G.Adj x v then (Diagonal.triangle h e).choose else v

lemma mate_adj (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x v) :
    G.Adj x (mate h x v) ∧ G.Adj v (mate h x v) := by
  rw [mate,dite_eq_left e]
  exact (Diagonal.triangle h e).choose_spec

lemma mate_eq (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x v) (a : G.Adj x w) (b : G.Adj v w) :
    mate h x v = w :=
  Diagonal.unique h e (mate_adj h e).1 (mate_adj h e).2 a b

lemma mate_mate (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x v) :
    mate h x (mate h x v) = v :=
  mate_eq h (mate_adj h e).1 e (mate_adj h e).2.symm

lemma Corner.right (p : Corner G x u v) (h : G.IsSRGWith 99 14 1 2) :
    Corner G x u (mate h x v) := by
  obtain ⟨a,b⟩ := mate_adj h p.2.1
  refine ⟨p.1, a, fun t => p.2.2.2 (t.symm ▸ b.symm), fun c => ?_⟩
  exact p.2.2.1 (Diagonal.unique h a p.1 c.symm p.2.1 b.symm)

lemma Corner.left (p : Corner G x u v) (h : G.IsSRGWith 99 14 1 2) :
    Corner G x (mate h x u) v := (p.swap.right h).swap

def sites (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : Finset (Site V) :=
  univ.filter (fun t => Corner G t.1 t.2.1 t.2.2)

lemma sites_count (h : G.IsSRGWith 99 14 1 2) : (sites G).card = 16632 := by
  have e (u v : V) : ∑ x, (if Corner G x u v then 1 else 0 : ℕ) =
      if v ∈ across G u then 2 else 0 := by
    by_cases q : v ∈ across G u
    · obtain ⟨n,d⟩ := mem_across.mp q
      rw [ite_eq_left q, ← two h q, ← card_filter]
      congr 1
      ext w
      rw [mem_filter, mem_common, Corner]
      simp only [mem_univ, true_and]
      exact ⟨fun i => ⟨i.1.symm, i.2.1.symm⟩, fun i => ⟨i.1.symm,i.2.symm,n,d⟩⟩
    have d (x : V) : ¬ Corner G x u v := fun t => q (mem_across.mpr t.2.2)
    simp [q,d]
  unfold sites
  rw [card_filter, Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  simp only [e, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, count_across h, card_univ, h.card]
  norm_num

structure Signed (G : _root_.SimpleGraph V) (k : Site V → ℚ) : Prop where
  support : ∀ ⦃x u v⦄, ¬ Corner G x u v → k (x,u,v) = 0
  swap : ∀ x u v, k (x,u,v) = - k (x,v,u)
  turn : ∀ ⦃x u v w⦄, Corner G x u v → G.Adj x w → G.Adj v w → k (x,u,v) = - k (x,u,w)

def forms (G : _root_.SimpleGraph V) : Submodule ℚ (Site V → ℚ) where
  carrier := {k | Signed G k}
  zero_mem' := by constructor <;> intros <;> simp
  add_mem' := by
    intro k l (p : Signed G k) (q : Signed G l)
    constructor
    · intro x u v e
      simp [p.support e,q.support e]
    · intro x u v
      simp only [Pi.add_apply, p.swap x u v, q.swap x u v, neg_add]
    · intro x u v w c a b
      simp only [Pi.add_apply,p.turn c a b,q.turn c a b,neg_add]
  smul_mem' := by
    intro a k (p : Signed G k)
    constructor
    · intro x u v e
      simp [p.support e]
    · intro x u v
      simp only [Pi.smul_apply, smul_eq_mul, p.swap x u v, mul_neg]
    · intro x u v w c t b
      simp only [Pi.smul_apply, smul_eq_mul, p.turn c t b, mul_neg]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma signed (k : forms G) : Signed G k.val := k.property

end Conway99.CornerForms
