module

public import Conway99.SquareSyzygySupport

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

def SquareSyzygyLocal (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (X : Matrix V V ℚ) : Prop :=
  ∀ ⦃u v⦄, u ∈ across G x → v ∈ across G x → X u v = 0

lemma squareSyzygy_site (h : G.IsSRGWith 99 14 1 2) (p : Corner G x a b) :
    ∃ t, circuit G x a t b := by
  obtain ⟨i,j,n,e,f,g,l,z⟩ := two_parents h p.2.2.1 p.2.2.2
  have t := z x p.1.symm p.2.1.symm
  simp only [mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact ⟨_,n,p.2.2.1,e.symm,g,l.symm,f⟩
  exact ⟨_,n.symm,p.2.2.1,g.symm,e,f.symm,l⟩

lemma squareSyzygy_site_corner (h : G.IsSRGWith 99 14 1 2) (q : circuit G x a y b) :
    Corner G x a b :=
  ⟨q.2.2.1,q.2.2.2.2.2.symm,q.2.1,q.rot.missing h⟩

lemma squareSyzygy_local_zero (h : G.IsSRGWith 99 14 1 2)
    (p : Opposed G X) (s : SquareSyzygyLocal G x X)
    (a : G.Adj x i) (b : j ∈ across G x) (n : ¬ G.Adj j (mate h x i)) : X i j = 0 := by
  by_cases t : i = j
  · rw [t,p.diag]
  by_cases e : G.Adj i j
  · exact p.edge e
  have d (k : V) (r : G.Adj i k) (v : G.Adj j k) : k ∈ across G x := by
    refine mem_across.mpr ⟨fun l => (mem_across.mp b).2 (l.symm ▸ v.symm),fun z => n ?_⟩
    rwa [mate_eq h a z r]
  obtain ⟨u,v,ne,l,m,r,q,_⟩ := two_parents h t e
  have f : circuit G i u j v := ⟨t,ne,l,m.symm,q,r.symm⟩
  rw [p.square f,s (d u l m) (d v r q),neg_zero]

lemma squareSyzygy_local_sum (h : G.IsSRGWith 99 14 1 2)
    (s : SquareSyzygyLocal G x X) (q : circuit G x a y b)
    (t : z ∈ across G x) : ((A) * X) y z = X a z + X b z := by
  rw [_root_.SimpleGraph.adjMatrix_mul_apply,← sum_pair (f := fun j => X j z) q.2.1,← q.parents h]
  symm
  refine sum_subset (fun j e => (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr
    (mem_common.mp e).2) ?_
  intro j hj nj
  have l := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hj
  refine s (mem_across.mpr ⟨?_,fun a => nj (mem_common.mpr ⟨a,l⟩)⟩) t
  rintro rfl
  exact q.missing h l.symm

lemma squareSyzygy_local_skew (h : G.IsSRGWith 99 14 1 2)
    (p : X ∈ M) (s : SquareSyzygyLocal G x X)
    (q : circuit G x a y b) (r : circuit G x c z d) :
    X a z + X b z + (X c y + X d y) = 0 := by
  have t : Opposed G X := p.1
  have l : y ∈ across G x := mem_across.mpr ⟨q.1,q.missing h⟩
  have m : z ∈ across G x := mem_across.mpr ⟨r.1,r.missing h⟩
  have o : X * (A) = ((A) * X)ᵀ := by
    rw [transpose_mul,t.symm.eq,TriangleForest.adjMatrix_transpose]
  have e := congrArg (fun W : Matrix V V ℚ => W y z) (LinearMap.mem_ker.mp p.2.2 :
    shift G X = 0)
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,o,transpose_apply,
    squareSyzygy_local_sum h s q m,squareSyzygy_local_sum h s r l,
    s l m,add_zero,Matrix.zero_apply] at e
  exact e

end Conway99.Correspondence
