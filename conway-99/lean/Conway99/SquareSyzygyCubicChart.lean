module

public import Conway99.SquareSyzygyCubicSets

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

structure SquareSyzygyChart (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (c : W → V) (f : W → W → V) : Prop where
  degree (x : W) : (B.neighborFinset x).card = 3
  side {x a : W} : B.Adj x a → G.Adj (c x) (c a)
  corner {x a b : W} : B.Adj x a → B.Adj a b → x ≠ b → c b ∈ across G (c x)
  reflected {x a : W} : B.Adj x a → f x a = f a x
  linked {x a b : W} : B.Adj x a → B.Adj a b → x ≠ b → G.Adj (c x) (f a b)

structure SquareSyzygyClear (B : _root_.SimpleGraph W)
    (c : W → V) (f : W → W → V) (x : W) : Prop where
  outside {a b d : W} : B.Adj x a → B.Adj a b → x ≠ b → B.Adj x d → f a b ≠ c d
  separate {a b i j : W} : B.Adj x a → B.Adj a b → x ≠ b →
    B.Adj x i → B.Adj i j → x ≠ j → f a b = f i j → a = i ∧ b = j

variable (r : SquareSyzygyChart B G c f)

include r in
omit [DecidableEq W] in
lemma SquareSyzygyChart.no_triangle (m : B.Adj x a) (n : B.Adj a b) : ¬ B.Adj x b :=
  fun l => (mem_across.mp (r.corner m n l.ne)).2 (r.side l)

include r in
lemma SquareSyzygyChart.third (x a b : W) :
    ∃ d, B.Adj a d ∧ x ≠ d ∧ b ≠ d := by
  by_contra! h
  have t : (N₀) a ⊆ {x,b} := by
    intro d s
    by_cases q : x = d
    · simp [q]
    have w := h d ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp s) q
    simp [w]
  have z := card_le_card t
  rw [r.degree] at z
  exact (by have u := card_insert_le x ({b} : Finset W); rw [card_singleton] at u; omega)

include r in
lemma SquareSyzygyChart.angle (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (m : B.Adj x a) (n : B.Adj a b) (p : x ≠ b) :
    ∃ d, B.Adj a d ∧ x ≠ d ∧ b ≠ d ∧ common G (c x) (c b) = {c a, f a d} := by
  obtain ⟨d,l,q,w⟩ := r.third x a b
  refine ⟨d,l,q,w,eq_of_subset_of_card_le ?_ ?_ |>.symm⟩
  · intro j u
    simp only [mem_insert,mem_singleton] at u
    rcases u with rfl|rfl
    · exact mem_common.mpr ⟨r.side m,r.side n.symm⟩
    exact mem_common.mpr ⟨r.linked m l q,r.linked n.symm l w⟩
  · rw [two h (r.corner m n p),card_pair (s.outside m l q m).symm]

include r in
theorem SquareSyzygyChart.branch (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyClear B c f x) (m : B.Adj x a) (n : B.Adj a b) (p : x ≠ b)
    (l : B.Adj x i) (q : B.Adj i b) : a = i := by
  obtain ⟨d,w,z,_,e⟩ := r.angle h s m n p
  have v : c i ∈ common G (c x) (c b) := mem_common.mpr ⟨r.side l,r.side q.symm⟩
  rw [e,mem_insert,mem_singleton] at v
  have y := v.resolve_right (s.outside m w z l).symm
  by_contra k
  exact (mem_across.mp (r.corner m.symm l k)).1 y.symm

end Conway99.Correspondence
