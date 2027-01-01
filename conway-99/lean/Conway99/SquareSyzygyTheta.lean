module

public import Conway99.SquareSyzygyGirth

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

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}

structure SquareSyzygyTheta (B : _root_.SimpleGraph W) [DecidableRel B.Adj] (x z : W) : Prop where
  long : SquareSyzygyLong B
  ne : x ≠ z
  non : ¬ B.Adj x z
  left : B.neighborFinset z ⊆ squareSyzygyLayer B x
  right : B.neighborFinset x ⊆ squareSyzygyLayer B z

lemma SquareSyzygyTheta.flip (t : SquareSyzygyTheta B x z) : SquareSyzygyTheta B z x :=
  ⟨t.long,t.ne.symm,fun e => t.non e.symm,t.right,t.left⟩

include r in
theorem SquareSyzygyLong.theta (s : SquareSyzygyLong B) (u : (N₀) z ⊆ (L₀) x) :
    SquareSyzygyTheta B x z := by
  obtain ⟨y,m⟩ := card_pos.mp (show 0 < ((N₀) z).card by rw [r.degree]; decide)
  have f := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m
  have n : x ≠ z := fun e => (r.layer_clear (u m)).2 (e.symm ▸ f)
  have d : ¬ B.Adj x z := fun e => (r.layer_clear
    (u ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e.symm))).1 rfl
  refine ⟨s,n,d,u,?_⟩
  have k (b : W) (l : b ∈ (N₀) z) :
      ∃ a : W, B.Adj x a ∧ B.Adj a b ∧ z ≠ a := by
    obtain ⟨a,p,q,_⟩ := squareSyzygy_mem_layer.mp (u l)
    exact ⟨a,p,q,fun e => d (e.symm ▸ p)⟩
  have : Nonempty W := ⟨x⟩
  choose! g hg using k
  have w : Set.InjOn g ↑((N₀) z) := by
    intro b l i v e
    have a := hg b l
    have b₁ := hg i v
    exact s.branch ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp l) a.2.1.symm a.2.2
      ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v) (by rw [e]; exact b₁.2.1.symm)
  have p : ((N₀) z).image g = (N₀) x := by
    apply eq_of_subset_of_card_le
    · intro a l
      obtain ⟨b,v,rfl⟩ := mem_image.mp l
      exact (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr (hg b v).1
    rw [card_image_of_injOn w,r.degree,r.degree]
  intro a l
  obtain ⟨b,v,rfl⟩ := mem_image.mp (show a ∈ ((N₀) z).image g by rw [p]; exact l)
  exact squareSyzygy_mem_layer.mpr ⟨b,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp v,
    (hg b v).2.1.symm,(hg b v).2.2⟩

variable (t : SquareSyzygyTheta B x z)

include t in
lemma SquareSyzygyTheta.other {a : W} (m : B.Adj x a) : ∃ b, B.Adj z b ∧ B.Adj a b := by
  obtain ⟨b,p,q,_⟩ := squareSyzygy_mem_layer.mp
    (t.right ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr m))
  exact ⟨b,p,q.symm⟩

include t in
lemma SquareSyzygyTheta.partner (m : B.Adj x a) (n : B.Adj z b)
    (l : B.Adj a b) (p : B.Adj z d) (q : B.Adj a d) : b = d :=
  t.long.branch n l.symm (fun e => t.non (e.symm ▸ m)) p q.symm

include t r in
lemma SquareSyzygyTheta.separate (m : B.Adj x a) : ¬ B.Adj z a :=
  (r.layer_clear (t.right ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr m))).2

include t r in
lemma SquareSyzygyTheta.miss : z ∉ (L₀) x := by
  intro l
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < ((N₀) z).card by rw [r.degree]; decide)
  exact t.long.layer l (t.left m) ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)

end Conway99.Correspondence
