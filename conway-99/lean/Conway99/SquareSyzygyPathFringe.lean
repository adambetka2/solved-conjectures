module

public import Conway99.SquareSyzygySavingTarget

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
local notation "A" => G.adjMatrix ℚ
local notation "𝓛" => G.neighborFinset
local notation "Ω" => eigenspaceE G
local notation "Γ" => triangleFringe G
local notation "𝓒" => fringeGraph G
variable {f : V → ℚ} {w : circuit G x u y v}

local notation "Λ" => triangleFringe G (insert x (insert u (singleton y)))

lemma squareSyzygy_path_union (w : circuit G x u y v) :
    (𝓛) x ∪ (𝓛) y ∪ (𝓛) u = (Λ) ∪ {x,u,y} := by
  obtain ⟨_,_,a,b,_,_⟩ := w
  ext i
  simp only [mem_union,fringe_mem,mem_insert,mem_singleton,_root_.SimpleGraph.mem_neighborFinset]
  constructor
  · intro l
    by_cases q : i = x ∨ i = u ∨ i = y
    · exact .inr q
    refine .inl ⟨q,?_⟩
    rcases l with (l|l)|l
    · exact ⟨x,.inl rfl,l.symm⟩
    · exact ⟨y,.inr (.inr rfl),l.symm⟩
    exact ⟨u,.inr (.inl rfl),l.symm⟩
  rintro (⟨_,j,(rfl|rfl|rfl),m⟩ | (rfl|rfl|rfl))
  · exact .inl (.inl m.symm)
  · exact .inr m.symm
  · exact .inl (.inr m.symm)
  · exact .inr a.symm
  · exact .inl (.inl a)
  exact .inr b

lemma squareSyzygy_path_cross (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    (((𝓛) x ∪ (𝓛) y) ∩ (𝓛) u).card ≤ 2 := by
  have a : ((𝓛) x ∪ (𝓛) y) ∩ (𝓛) u = common G x u ∪ common G y u := by
    ext i
    simp only [common,mem_inter,mem_union]
    tauto
  rw [a]
  exact (card_union_le _ _).trans (by
    rw [Diagonal.one h w.2.2.1,Diagonal.one h w.2.2.2.1.symm])

theorem squareSyzygy_path_fringe (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    35 ≤ (Λ).card := by
  have a := card_union_add_card_inter ((𝓛) x) ((𝓛) y)
  rw [← common,w.parents h,card_pair w.2.1,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular,h.regular] at a
  have b := card_union_add_card_inter ((𝓛) x ∪ (𝓛) y) ((𝓛) u)
  rw [squareSyzygy_path_union w,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at b
  have c := squareSyzygy_path_cross h w
  have d := card_union_le (Λ) ({x,u,y} : Finset V)
  have e : ({x,u,y} : Finset V).card = 3 := by
    simp [w.1,w.2.2.1.ne,w.2.2.2.1.ne]
  omega

end Conway99.Correspondence
