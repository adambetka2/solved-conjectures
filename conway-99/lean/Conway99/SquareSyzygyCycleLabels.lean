module

public import Conway99.SquareSyzygyCycleFibers

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable (r : SquareSyzygyChart B G c f)
local notation "L₀" => squareSyzygyLayer B
local notation "d₀" => squareSyzygyCountAt B
variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)
  (p₀ : ∀ ⦃i j⦄, B.Adj i j → c i ≠ f i j)
  (s : circuit B x a z b)

include r h p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_four :
    ({f x a,f a z,f z b,f b x} : Finset V).card = 4 :=
  card_eq_four.mpr ⟨_,_,_,_,r.tip_next h p₀ s,r.tip_opposite h p₀ s,
    (r.tip_next h p₀ s.rot.rot.rot).symm,r.tip_next h p₀ s.rot,r.tip_opposite h p₀ s.rot,
    r.tip_next h p₀ s.rot.rot,rfl⟩

include r p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.distinct :
    Disjoint ({c x,c a,c z,c b} : Finset V) {f x a,f a z,f z b,f b x} := by
  apply disjoint_right.mpr
  intro i l
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl|rfl|rfl
  · exact r.tip_out p₀ s
  · have m := r.tip_out p₀ s.rot
    simp only [mem_insert,mem_singleton] at m ⊢
    tauto
  · have m := r.tip_out p₀ s.rot.rot
    simp only [mem_insert,mem_singleton] at m ⊢
    tauto
  have m := r.tip_out p₀ s.rot.rot.rot
  simp only [mem_insert,mem_singleton] at m ⊢
  tauto

include r h p₀ s in
theorem SquareSyzygyChart.eight :
    ∀ y ∈ ({c x,c a,c z,c b} ∪ {f x a,f a z,f z b,f b x} : Finset V),
       2 ≤ (univ.filter fun i => c i = y).card := by
  intro y m
  simp only [mem_union,mem_insert,mem_singleton] at m
  rcases m with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · exact r.two_centers h p₀ s.rot.rot
  · exact r.two_centers h p₀ s.rot.rot.rot
  · exact r.two_centers h p₀ s
  · exact r.two_centers h p₀ s.rot
  · exact r.two_tips h p₀ s
  · exact r.two_tips h p₀ s.rot
  · exact r.two_tips h p₀ s.rot.rot
  exact r.two_tips h p₀ s.rot.rot.rot

include r s in
lemma SquareSyzygyChart.more :
    ∃ w, c w ∉ ({c x,c a,c z,c b} ∪ {f x a,f a z,f z b,f b x} : Finset V) := by
  obtain ⟨w,m,n,d⟩ := r.third a x b
  have q := r.side m
  have k₁ := r.independent s.2.2.1.symm m
  have k₂ := r.independent s.2.2.2.2.2 m
  refine ⟨w,?_⟩
  simp only [mem_union,mem_insert,mem_singleton]
  rintro ((e|e|e|e)|(e|e|e|e))
  · exact q.ne e.symm
  · exact (mem_across.mp (r.corner s.2.2.1.symm m n)).1 e.symm
  · exact r.independent s.2.2.1 s.2.2.2.1 (e ▸ q)
  · exact (mem_across.mp (r.corner s.2.2.2.2.2 m d)).1 e.symm
  · exact k₂ (e.symm ▸ (r.tip s).1)
  · exact k₂ (e.symm ▸ (r.tip s.rot).2)
  · exact k₁ (e.symm ▸ (r.tip s.rot.rot).1)
  exact k₁ (e.symm ▸ (r.tip s.rot.rot.rot).2)

end Conway99.Correspondence
