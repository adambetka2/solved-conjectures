module

public import Conway99.Statement
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def patAdj (L : List ℕ) (i j : ℕ) : Bool := (L.getD j 0).testBit i

def patNb (L : List ℕ) (i j : ℕ) : Bool :=
  if i < j then patAdj L i j else if j < i then patAdj L j i else false

theorem patNb_of_lt (L : List ℕ) {i j : ℕ} (h : i < j) : patNb L i j = patAdj L i j := by
  unfold patNb
  rw [ite_eq_left h]

theorem patNb_self (L : List ℕ) (i : ℕ) : patNb L i i = false := by
  unfold patNb
  rw [ite_eq_right (lt_irrefl i), ite_eq_right (lt_irrefl i)]

theorem patNb_comm (L : List ℕ) (i j : ℕ) : patNb L i j = patNb L j i := by
  rcases lt_trichotomy i j with h | h | h
  · unfold patNb
    rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
  · rw [h]
  · unfold patNb
    rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, ite_eq_left h]

def copies (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (L : List ℕ) : Finset (Fin n → V) :=
  Finset.univ.filter fun φ => Function.Injective φ ∧
    ∀ i j : Fin n, i < j → (G.Adj (φ i) (φ j) ↔ patAdj L i j = true)

def cnt (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (L : List ℕ) : ℤ :=
  ((copies G n L).card : ℤ)

section Basic

variable {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {L : List ℕ}

theorem mem_copies {φ : Fin n → V} :
    φ ∈ copies G n L ↔ Function.Injective φ ∧
      ∀ i j : Fin n, i < j → (G.Adj (φ i) (φ j) ↔ patAdj L i j = true) := by
  unfold copies
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ φ)

theorem cnt_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (L : List ℕ) :
    0 ≤ cnt G n L :=
  Int.natCast_nonneg _

theorem copies_adj_iff {φ : Fin n → V} (h : φ ∈ copies G n L) (i j : Fin n) :
    G.Adj (φ i) (φ j) ↔ patNb L i j = true := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [patNb_of_lt L (show (i : ℕ) < j from hij)]
    exact (mem_copies.mp h).2 i j hij
  · rw [hij, patNb_self]
    exact ⟨fun e => absurd e (G.not_adj_self (φ j)), fun e => absurd e (by decide)⟩
  · rw [G.adj_comm, patNb_comm, patNb_of_lt L (show (j : ℕ) < i from hij)]
    exact (mem_copies.mp h).2 j i hij

theorem cnt_zero (G : SimpleGraph V) [DecidableRel G.Adj] (L : List ℕ) : cnt G 0 L = 1 := by
  have h : copies G 0 L = Finset.univ := by
    unfold copies
    apply Finset.filter_true_of_mem
    intro φ _
    exact ⟨fun a => a.elim0, fun i => i.elim0⟩
  unfold cnt
  rw [h, Finset.card_univ, Fintype.card_unique]
  rfl

theorem comp_mem_copies {L' : List ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (h : ∀ i j : Fin n, i < j → patNb L (f i) (f j) = patAdj L' i j) {φ : Fin n → V}
    (hφ : φ ∈ copies G n L) : φ ∘ f ∈ copies G n L' := by
  refine mem_copies.mpr ⟨(mem_copies.mp hφ).1.comp hf, fun i j hij => ?_⟩
  rw [Function.comp_apply, Function.comp_apply, copies_adj_iff hφ, h i j hij]

end Basic

def relabelOK (n : ℕ) (p q L L' : List ℕ) : Bool :=
  (List.range n).all fun j =>
    decide (p.getD j 0 < n) && decide (q.getD j 0 < n) && (q.getD (p.getD j 0) 0 == j) &&
      (p.getD (q.getD j 0) 0 == j) &&
      (List.range j).all fun i => patNb L (p.getD i 0) (p.getD j 0) == patAdj L' i j

theorem cnt_relabel (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} {p q L L' : List ℕ}
    (h : relabelOK n p q L L' = true) : cnt G n L = cnt G n L' := by
  have h1 : ∀ j < n, p.getD j 0 < n ∧ q.getD j 0 < n ∧ q.getD (p.getD j 0) 0 = j ∧
      p.getD (q.getD j 0) 0 = j ∧
      ∀ i < j, patNb L (p.getD i 0) (p.getD j 0) = patAdj L' i j := by
    intro j hj
    have h2 := (List.all_eq_true.mp h) j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at h2
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h2
    exact ⟨a, b, c, d, e⟩
  let f : Fin n → Fin n := fun i => ⟨p.getD i 0, (h1 i i.2).1⟩
  let g : Fin n → Fin n := fun i => ⟨q.getD i 0, (h1 i i.2).2.1⟩
  have hgf : ∀ i, g (f i) = i := fun i => Fin.ext (h1 i i.2).2.2.1
  have hfg : ∀ i, f (g i) = i := fun i => Fin.ext (h1 i i.2).2.2.2.1
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  have hg : Function.Injective g := Function.LeftInverse.injective hfg
  have hF : ∀ i j : Fin n, i < j → patNb L (f i) (f j) = patAdj L' i j :=
    fun i j hij => (h1 j j.2).2.2.2.2 i hij
  have hF' : ∀ i j : Fin n, i ≠ j → patNb L (f i) (f j) = patNb L' i j := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hij
    · rw [patNb_of_lt L' (show (i : ℕ) < j from hij)]
      exact hF i j hij
    · rw [patNb_comm L, patNb_comm L', patNb_of_lt L' (show (j : ℕ) < i from hij)]
      exact hF j i hij
  have hG' : ∀ i j : Fin n, i < j → patNb L' (g i) (g j) = patAdj L i j := by
    intro i j hij
    have hne : g i ≠ g j := fun e => (ne_of_lt hij) (hg e)
    rw [← hF' (g i) (g j) hne, hfg, hfg, patNb_of_lt L (show (i : ℕ) < j from hij)]
  unfold cnt
  congr 1
  refine Finset.card_nbij' (fun φ => φ ∘ f) (fun φ => φ ∘ g)
    (fun φ hφ => comp_mem_copies f hf hF hφ) (fun φ hφ => comp_mem_copies g hg hG' hφ) ?_ ?_
  · intro φ _
    funext i
    show φ (f (g i)) = φ i
    rw [hfg]
  · intro φ _
    funext i
    show φ (g (f i)) = φ i
    rw [hgf]

theorem card_range_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = (Finset.univ.filter fun c : Fin n => p c).card := by
  have h : (Finset.range n).filter p =
      (Finset.univ.filter fun c : Fin n => p c).map Fin.valEmbedding := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨c, h1⟩, h2, rfl⟩
    · rintro ⟨d, h2, rfl⟩
      exact ⟨d.2, h2⟩
  rw [h, Finset.card_map]

def commonCount (n : ℕ) (L : List ℕ) (i j : ℕ) : ℕ :=
  ((Finset.range n).filter fun c => patNb L c i = true ∧ patNb L c j = true).card

def degCount (n : ℕ) (L : List ℕ) (a : ℕ) : ℕ :=
  ((Finset.range n).filter fun c => patNb L c a = true).card

def bad (n : ℕ) (L : List ℕ) : Bool :=
  (List.range n).any fun j => (List.range j).any fun i =>
    decide ((if patAdj L i j = true then 1 else 2) < commonCount n L i j)

theorem cnt_bad {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) {n : ℕ}
    {L : List ℕ} (h : bad n L = true) : cnt G n L = 0 := by
  obtain ⟨j, hj, i, hi, hlt⟩ : ∃ j < n, ∃ i < j,
      (if patAdj L i j = true then 1 else 2) < commonCount n L i j := by
    simp only [bad, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
    obtain ⟨j, hj, i, hi, h⟩ := h
    exact ⟨j, hj, i, hi, h⟩
  unfold cnt
  rw [Int.natCast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  have hin := (mem_copies.mp hφ).1
  let a : Fin n := ⟨i, hi.trans hj⟩
  let b : Fin n := ⟨j, hj⟩
  have hab : a < b := hi
  have hne : φ a ≠ φ b := fun e => (ne_of_lt hab) (hin e)
  have hsub : ((Finset.univ.filter fun c : Fin n =>
      patNb L c i = true ∧ patNb L c j = true).image φ) ⊆
      G.commonNeighborFinset (φ a) (φ b) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have hc' := (Finset.mem_filter.mp hc).2
    rw [SimpleGraph.mem_commonNeighborFinset]
    refine ⟨(copies_adj_iff hφ a c).mpr ?_, (copies_adj_iff hφ b c).mpr ?_⟩
    · rw [patNb_comm]
      exact hc'.1
    · rw [patNb_comm]
      exact hc'.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hin] at hcard
  have hcc : commonCount n L i j = (Finset.univ.filter fun c : Fin n =>
      patNb L c i = true ∧ patNb L c j = true).card := card_range_filter n _
  by_cases hadj : patAdj L i j = true
  · have h1 : G.Adj (φ a) (φ b) := ((mem_copies.mp hφ).2 a b hab).mpr hadj
    have h2 := hG.2.2.1 (φ a) (φ b) h1
    rw [ite_eq_left hadj] at hlt
    omega
  · have h1 : ¬ G.Adj (φ a) (φ b) := fun e => hadj (((mem_copies.mp hφ).2 a b hab).mp e)
    have h2 := hG.2.2.2 (φ a) (φ b) hne h1
    rw [ite_eq_right hadj] at hlt
    omega

end Conway99
