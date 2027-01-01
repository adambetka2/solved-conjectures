module

public import Conway99.SquareSyzygyRawBasis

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

local notation "R" => Cells.Root G x false
variable {W : Matrix V V ℚ}

local notation "K" => squareSyzygyStar G x

local notation "Q₀" => signs G ⊓ LinearMap.ker (squareSyzygyBlock G x)

lemma squareSyzygy_raw_matched (r : R) (p : Opposed G X)
    (k : squareSyzygyRead r X = 0) (i : Fin 7) (t : Bool)
    (m : y ∈ exterior G (r.pt i (!t)) x (r.pt i t)) : X (r.pt i t) y = 0 := by
  cases t
  · exact congrFun k (.inr ⟨i,⟨y,m⟩⟩)
  have f : y ∈ exterior G (r.pt i false) (r.pt i true) x := by
    rwa [exterior,erase_right_comm]
  obtain ⟨j,⟨l,d⟩,_⟩ := other_corner r.h (r.flip i false) (r.touch i false).symm
    (r.touch i true).symm f
  have t : j ∈ exterior G (r.pt i true) x (r.pt i false) := by
    rwa [exterior,erase_right_comm]
  have z : X (r.pt i false) j = 0 := congrFun k (.inr ⟨i,⟨j,t⟩⟩)
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset,Bool.not_true] at m t
  have q : circuit G (r.pt i true) (r.pt i false) y j :=
    ⟨m.1.symm,t.1.symm,r.flip i true,m.2.2,d,t.2.2.symm⟩
  rw [p.square q,z,neg_zero]

lemma squareSyzygy_raw_near (r : R) (p : Opposed G X)
    (s : SquareSyzygyLocal G x X) (k : squareSyzygyRead r X = 0)
    (e : G.Adj x a) (m : y ∈ across G x) : X a y = 0 := by
  obtain ⟨i,t,rfl⟩ := r.onto _ e
  by_cases z : G.Adj y (mate r.h x (r.pt i t))
  · rw [mate_eq r.h e (r.touch i (!t)) (r.flip i t)] at z
    have d := mem_across.mp m
    apply squareSyzygy_raw_matched r p k i t
    exact mem_erase.mpr ⟨fun f => d.2 (f.symm ▸ e),
      mem_erase.mpr ⟨d.1.symm,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr z.symm⟩⟩
  exact squareSyzygy_local_zero r.h p s e m z

lemma squareSyzygy_raw_column (r : R) (p : Opposed G X)
    (s : SquareSyzygyLocal G x X) (k : squareSyzygyRead r X = 0)
    (m : y ∈ across G x) (a : V) : X a y = 0 := by
  by_cases u : a = x
  · rw [u]
    exact congrFun k (.inl ⟨y,m⟩)
  by_cases e : G.Adj x a
  · exact squareSyzygy_raw_near r p s k e m
  exact s (mem_across.mpr ⟨Ne.symm u,e⟩) m

theorem squareSyzygy_raw_kernel (r : R) :
    (Q₀) ⊓ LinearMap.ker (squareSyzygyRead r) = ⊥ := by
  apply bot_unique
  intro X p
  have d : Opposed G X := p.1.1
  have s : SquareSyzygyLocal G x X := by
    intro i j m n
    exact congrArg (fun W => W ⟨i,m⟩ ⟨j,n⟩) (LinearMap.mem_ker.mp p.1.2)
  have k := LinearMap.mem_ker.mp p.2
  have z {u : V} (m : u ∈ across G x) := squareSyzygy_raw_column r d s k m
  apply (Submodule.mem_bot ℚ).mpr
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : j ∈ across G x
  · exact z a i
  by_cases b : i ∈ across G x
  · rw [d.symm.apply j i]
    exact z b j
  by_cases l : i = j
  · rw [l,d.diag]
  by_cases u : G.Adj i j
  · exact d.edge u
  have g : G.Adj x i := by
    by_contra v
    have t : x = i := by_contra fun t => b (mem_across.mpr ⟨t,v⟩)
    exact a (t.symm ▸ mem_across.mpr ⟨l,u⟩)
  have f : G.Adj x j := by
    by_contra v
    have t : x = j := by_contra fun t => a (mem_across.mpr ⟨t,v⟩)
    exact b (t.symm ▸ mem_across.mpr ⟨Ne.symm l,fun e => u e.symm⟩)
  obtain ⟨w,q⟩ := squareSyzygy_site r.h (show Corner G x i j from ⟨g,f,l,u⟩)
  have v := z (mem_across.mpr ⟨q.1,q.missing r.h⟩) x
  rw [d.square q] at v
  exact neg_eq_zero.mp v

end Conway99.Correspondence
