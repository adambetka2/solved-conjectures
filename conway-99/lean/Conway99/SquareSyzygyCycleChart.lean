module

public import Conway99.SquareSyzygyThetaOrder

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

include r h p₀ in
lemma SquareSyzygyChart.reach (e : B.Adj x a) (d : G.Adj (c x) y₀)
    (l : G.Adj (f x a) y₀) : ∃ i, B.Adj x i ∧ i ≠ a ∧ c i = y₀ := by
  obtain ⟨i,j,n,v⟩ := card_eq_two.mp (show (((N₀) x).erase a).card = 2 by
    rw [card_erase_of_mem ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr e),r.degree])
  have u : i ∈ ((N₀) x).erase a := by rw [v]; simp
  have w : j ∈ ((N₀) x).erase a := by rw [v]; simp
  obtain ⟨a₁,a₂⟩ := mem_erase.mp u
  obtain ⟨b₁,b₂⟩ := mem_erase.mp w
  have e₁ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp a₂
  have e₂ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp b₂
  have q : circuit G (c x) (c i) (f x a) (c j) :=
    ⟨p₀ e,(mem_across.mp (r.corner e₁.symm e₂ n)).1,r.side e₁,r.linked e₁.symm e a₁,
      (r.linked e₂.symm e b₁).symm,(r.side e₂).symm⟩
  have k : y₀ ∈ common G (c x) (f x a) := mem_common.mpr ⟨d,l⟩
  rw [q.parents h,mem_insert,mem_singleton] at k
  exact k.elim (fun p => ⟨i,e₁,a₁,p.symm⟩) (fun p => ⟨j,e₂,b₁,p.symm⟩)

include r s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.project : circuit G (c x) (c a) (c z) (c b) := by
  obtain ⟨u,v,p,q,l,m⟩ := s
  exact ⟨(mem_across.mp (r.corner p q u)).1,(mem_across.mp (r.corner q l v)).1,
    r.side p,r.side q,r.side l,r.side m⟩

include r s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip : G.Adj (c b) (f x a) ∧ G.Adj (c z) (f x a) := by
  obtain ⟨u,v,p,q,l,m⟩ := s
  refine ⟨r.linked m p v.symm,?_⟩
  rw [r.reflected p]
  exact r.linked q.symm p.symm u.symm

include r h p₀ s in
omit [DecidableEq W] in
lemma SquareSyzygyChart.tip_far : ¬ G.Adj (c x) (f x a) := by
  intro l
  have v := r.project s
  have d : f x a ∈ common G (c x) (c z) := mem_common.mpr ⟨l,(r.tip s).2⟩
  rw [v.parents h,mem_insert,mem_singleton] at d
  exact d.elim (fun m => p₀ s.2.2.1.symm (by rw [r.reflected s.2.2.1.symm]; exact m.symm))
    (r.tip s).1.ne.symm

include r h p₀ s in
lemma SquareSyzygyChart.outward (m : B.Adj x w) (n : a ≠ w) (d : b ≠ w) :
    f x w = c z := by
  obtain ⟨u,v,p,q,l,j⟩ := s
  apply r.transfer h p₀ m (r.project ⟨u,v,p,q,l,j⟩).1
  intro i e z₁
  rw [r.neighbors p j.symm m v n d,mem_insert,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact r.side q
  · exact r.side l.symm
  exact (z₁ rfl).elim

end Conway99.Correspondence
