module

public import Conway99.SquareSyzygyPositiveTarget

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

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_square_vertices (w : circuit G x u y v) :
    ({x,u,y,v} : Finset V).card = 4 := by
  obtain ⟨p,q,a,b,c,d⟩ := w
  simp [a.ne,p,d.ne.symm,q,b.ne,c.ne]

lemma squareSyzygy_square_outer (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    outerPoints G {x,u,y,v} = far G x y := by
  have a := w.2.2.1
  have b := w.2.2.2.2.2
  ext i
  rw [outer_mem,mem_far,mem_across,mem_across,w.parents h]
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨e,j,k,l,m⟩
    exact ⟨⟨fun q => e (.inl q.symm),fun t => j t.symm⟩,
      ⟨fun q => e (.inr (.inr (.inl q.symm))),fun t => l t.symm⟩,
      k,m⟩
  rintro ⟨⟨p,n⟩,⟨q,o⟩,j,k⟩
  exact ⟨by rintro (rfl|rfl|rfl|rfl); exact p rfl; exact n a; exact q rfl; exact n b.symm,
    fun t => n t.symm,j,fun t => o t.symm,k⟩

theorem squareSyzygy_square_fringe (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v) :
    ((Γ) {x,u,y,v}).card = 44 := by
  have a : outerPoints G {x,u,y,v} ∪ (Γ) {x,u,y,v} = univ \ {x,u,y,v} := by
    ext i
    simp only [mem_union,outer_mem,fringe_mem,mem_sdiff,mem_univ,true_and]
    grind
  have c := congrArg Finset.card a
  rw [card_union_of_disjoint outer_disjoint,squareSyzygy_square_outer h w,
    far_size h (mem_across.mpr ⟨w.1,w.missing h⟩),card_sdiff_of_subset (subset_univ _),
    card_univ,h.card,squareSyzygy_square_vertices w] at c
  omega

lemma squareSyzygy_square_value (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (b : f ∈ (Ω)) (e : ∀ i ∈ (Γ) {x,u,y,v}, f i = 0) :
    3 * f x = f u + f v := by
  have t := congrFun ((mem_eigenspaceE_iff f).mp b) x
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.smul_apply,smul_eq_mul] at t
  rw [← t,← sum_pair w.2.1]
  symm
  have a : ({u,v} : Finset V) ⊆ (𝓛) x := by
    exact insert_subset ((G.mem_neighborFinset _ _).mpr w.2.2.1)
      (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr w.2.2.2.2.2.symm))
  refine sum_subset a fun i m n => e i (fringe_mem.mpr ⟨?_,x,by simp,
    ((G.mem_neighborFinset _ _).mp m).symm⟩)
  have l := (G.mem_neighborFinset _ _).mp m
  simp only [mem_insert,mem_singleton] at n ⊢
  rintro (rfl|rfl|rfl|rfl)
  · exact l.ne rfl
  · exact n (.inl rfl)
  · exact w.missing h l
  exact n (.inr rfl)

theorem squareSyzygy_square_zero (h : G.IsSRGWith 99 14 1 2) (w : circuit G x u y v)
    (b : f ∈ (Ω)) (e : ∀ i ∈ (Γ) {x,u,y,v}, f i = 0) :
    ∀ i ∈ ({x,u,y,v} : Finset V), f i = 0 := by
  have a := squareSyzygy_square_value h w b e
  have c := squareSyzygy_square_value h w.rot b (by
    rw [show ({u,y,v,x} : Finset V) = {x,u,y,v} by ext; simp; tauto]
    exact e)
  have d := squareSyzygy_square_value h w.rot.rot b (by
    rw [show ({y,v,x,u} : Finset V) = {x,u,y,v} by ext; simp; tauto]
    exact e)
  have l := squareSyzygy_square_value h w.rot.rot.rot b (by
    rw [show ({v,x,u,y} : Finset V) = {x,u,y,v} by ext; simp; tauto]
    exact e)
  intro i m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl <;> linarith

end Conway99.Correspondence
