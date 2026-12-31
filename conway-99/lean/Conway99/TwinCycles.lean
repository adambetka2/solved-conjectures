module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Conway99.TwinTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ

lemma twin_match (d : ∀ i, #(G.neighborFinset i) = 2) :
    ∃ f : Equiv.Perm V, ∀ x, G.Adj x (f x) := by
  have b (s : Finset V) : #s ≤ #(s.biUnion (fun x => G.neighborFinset x)) := by
    have j (x : V) (m : x ∈ s) :
        (s.biUnion (fun x => G.neighborFinset x)).bipartiteAbove G.Adj x = G.neighborFinset x := by
      ext y
      simp only [bipartiteAbove, mem_filter, _root_.SimpleGraph.mem_neighborFinset]
      exact ⟨fun q => q.2, fun t => ⟨mem_biUnion.mpr ⟨x,m,
        (_root_.SimpleGraph.mem_neighborFinset G x y).mpr t⟩,t⟩⟩
    have l (y : V) : s.bipartiteBelow G.Adj y ⊆ G.neighborFinset y := by
      intro x p
      exact (_root_.SimpleGraph.mem_neighborFinset G y x).mpr (mem_filter.mp p).2.symm
    have w := card_mul_le_card_mul G.Adj (s := s) (t := s.biUnion (fun x => G.neighborFinset x))
      (m := 2) (n := 2) (fun x p => by rw [j x p,d])
      (fun y _ => (card_le_card (l y)).trans (d y).le)
    omega
  obtain ⟨f,i,m⟩ := (all_card_le_biUnion_card_iff_existsInjective' (fun x => G.neighborFinset x)).mp b
  exact ⟨Equiv.ofBijective f ⟨i,Finite.injective_iff_surjective.mp i⟩,
    fun x => (_root_.SimpleGraph.mem_neighborFinset G x _).mp (m x)⟩

lemma twin_perms (d : ∀ i, #(G.neighborFinset i) = 2) :
    ∃ f g : Equiv.Perm V, ∀ x y, G.Adj x y ↔ f x = y ∨ g x = y := by
  obtain ⟨f,p⟩ := twin_match d
  have a (x : V) : ∃ z, f x ≠ z ∧ ∀ y, G.Adj x y ↔ f x = y ∨ z = y := by
    obtain ⟨u,v,b,e⟩ := card_eq_two.mp (d x)
    have h (y : V) : G.Adj x y ↔ u = y ∨ v = y := by
      rw [← _root_.SimpleGraph.mem_neighborFinset, e]
      simp [eq_comm]
    rcases (h _).mp (p x) with l | l
    · exact ⟨v,l ▸ b,l ▸ h⟩
    · refine ⟨u,l ▸ b.symm, fun y => ?_⟩
      rw [h, l, or_comm]
  choose g n r using a
  have w (y : V) : ∃ x, g x = y := by
    have b : ∃ x ∈ G.neighborFinset y, x ≠ f.symm y := by
      by_contra! h
      have z := card_le_card (show G.neighborFinset y ⊆ {f.symm y} from
        fun x m => mem_singleton.mpr (h x m))
      rw [d,card_singleton] at z
      omega
    obtain ⟨x,m,k⟩ := b
    exact ⟨x,((r _ _).mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m).symm).resolve_left
      (fun t => k (f.eq_symm_apply.mpr t))⟩
  exact ⟨f,Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr w,w⟩,r⟩

lemma twin_neighbors (d : ∀ i, #(G.neighborFinset i) = 2)
    {f g : Equiv.Perm V} (r : ∀ x y, G.Adj x y ↔ f x = y ∨ g x = y) (x : V) :
    f x ≠ g x ∧ G.neighborFinset x = {f x, g x} := by
  have b : G.neighborFinset x = {f x, g x} := by
    ext y
    rw [_root_.SimpleGraph.mem_neighborFinset, r]
    simp [eq_comm]
  refine ⟨fun e => ?_,b⟩
  have k := d x
  rw [b,e] at k
  simp at k

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma twin_switch {f g : Equiv.Perm V} (r : ∀ x y, G.Adj x y ↔ f x = y ∨ g x = y)
    (x y : V) : G.Adj x y ↔ f.symm x = y ∨ g.symm x = y := by
  rw [G.adj_comm, r, f.symm_apply_eq, g.symm_apply_eq, eq_comm (a := x), eq_comm (a := x)]

lemma twin_sum (d : ∀ i, #(G.neighborFinset i) = 2)
    {f g : Equiv.Perm V} (r : ∀ x y, G.Adj x y ↔ f x = y ∨ g x = y) (v : V → ℚ) (x : V) :
    (A *ᵥ v) x = v (f x) + v (g x) := by
  obtain ⟨a,b⟩ := twin_neighbors d r x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, b, sum_pair a]

lemma twin_transport (d : ∀ i, #(G.neighborFinset i) = 2)
    {f g : Equiv.Perm V} (r : ∀ x y, G.Adj x y ↔ f x = y ∨ g x = y)
    {v : V → ℚ} (t : A *ᵥ v = 0) : A *ᵥ (v ∘ f) = 0 := by
  ext x
  rw [twin_sum d (twin_switch r), Function.comp_apply, Function.comp_apply,
    Equiv.apply_symm_apply, Pi.zero_apply]
  have z := congrFun t (g.symm x)
  rw [twin_sum d r,Equiv.apply_symm_apply,Pi.zero_apply] at z
  exact (add_comm _ _).trans z

def twinFree (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop :=
  ∀ v : V → ℚ, G.adjMatrix ℚ *ᵥ v = 0 → v x = 0

theorem twin_stable (d : ∀ i, #(G.neighborFinset i) = 2)
    {x y : V} (e : G.Adj x y) (a : twinFree G x) : twinFree G y := by
  obtain ⟨f,g,r⟩ := twin_perms d
  have rs (i j : V) : G.Adj i j ↔ g i = j ∨ f i = j := by rw [r,or_comm]
  intro v t
  rcases (r x y).mp e with rfl | rfl
  · exact a _ (twin_transport d r t)
  exact a _ (twin_transport d rs t)

end Conway99.Correspondence
