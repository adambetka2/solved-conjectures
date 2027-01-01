module

public import Conway99.SquareSyzygyCycleLabels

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
theorem SquareSyzygyChart.square_order : 18 ≤ Fintype.card W := by
  let S := ({c x,c a,c z,c b} ∪ {f x a,f a z,f z b,f b x} : Finset V)
  have q := r.project s
  obtain ⟨d₁,d₂,g₁,g₂,g₃,g₄⟩ := q
  have n : S.card = 8 := by
    unfold S
    rw [card_union_of_disjoint (r.distinct p₀ s),r.tip_four h p₀ s,
      card_eq_four.mpr ⟨_,_,_,_,g₁.ne,d₁,g₄.ne.symm,g₂.ne,d₂,g₃.ne,rfl⟩]
  have k₁ := sum_le_sum (s:=S) fun y m => r.eight h p₀ s y m
  have k₂ := sum_fiberwise_eq_sum_filter univ S c (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,n] at k₁ k₂
  obtain ⟨w,m⟩ := r.more s
  have u : univ.filter (fun i => c i ∈ S) ⊂ (univ : Finset W) :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨w,mem_univ _,fun e => m (mem_filter.mp e).2⟩
  have l := card_lt_card u
  rw [card_univ] at l
  have v := B.sum_degrees_eq_twice_card_edges
  have d : ∀ i, B.degree i = 3 := fun i => by simpa using r.degree i
  simp only [d,sum_const,card_univ,smul_eq_mul] at v
  omega

def SquareSyzygyPentagon (B : _root_.SimpleGraph W) [DecidableRel B.Adj] :=
  ∃ x, ∃ a ∈ squareSyzygyLayer B x, ∃ b ∈ squareSyzygyLayer B x, B.Adj a b

include r h p₀ in
theorem SquareSyzygyChart.pentagon (n : Fintype.card W < 18) (x : W) :
    SquareSyzygyPentagon B := by
  by_contra v
  apply n.not_ge
  apply r.girth h p₀ _ x
  constructor
  · intro i j k l d e p q u
    by_contra a
    exact n.not_ge (r.square_order h p₀ (show circuit B i j k l from ⟨p,a,d,e,u.symm,q.symm⟩))
  intro i j k d e p
  exact v ⟨i,j,d,k,e,p⟩

end Conway99.Correspondence
