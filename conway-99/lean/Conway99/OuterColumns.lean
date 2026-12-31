module

public import Conway99.OuterTrace
public import Conway99.ObservationBudget
public import Conway99.EdgeNine

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {T : Finset V} {x y : V} {X : Matrix V V ℚ}

noncomputable def fringeRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :=
  finrank ℚ ((squareSpace G).map (readColumns (triangleFringe G T)))

def FringeRankBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ T : Finset V, G.IsNClique 3 T →
      192 ≤ fringeRank G T ∧
      2 * finrank ℚ (squareSpace G) ≤
        2 * fringeRank G T + 15 * (8 + finrank ℚ (fringeConstants G T))

theorem fringe_kernel (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    squareSpace G ⊓ LinearMap.ker (readColumns (triangleFringe G T)) =
      siteSquares G (outerPoints G T) := by
  ext X
  constructor
  · intro p
    have q : Opposed G X := p.1.1
    have z (x) (hx : x ∈ triangleFringe G T) (y) : X y x = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.mp p.2) y) ⟨x,hx⟩
    refine ⟨p.1,fun i hi j => ?_⟩
    by_cases im : i ∈ triangleFringe G T
    · rw [q.symm.apply j i,z i im]
    have it : i ∈ T := by
      by_contra n
      exact hi (outer_mem.mpr ⟨n,fun a ma ia => im (fringe_mem.mpr ⟨n,a,ma,ia⟩)⟩)
    by_cases jm : j ∈ triangleFringe G T
    · exact z j jm i
    by_cases e : i = j
    · rw [e,q.diag]
    by_cases a : G.Adj i j
    · exact q.edge a
    have oj : j ∈ outerPoints G T := by
      have n : j ∉ T := fun m => a (t.1 it m e)
      exact outer_mem.mpr ⟨n,fun b mb jb => jm (fringe_mem.mpr ⟨n,b,mb,jb⟩)⟩
    obtain ⟨u,v,c⟩ := circuit_of_across h (mem_across.mpr ⟨e,a⟩)
    have uv : v ∈ triangleFringe G T :=
      fringe_mem.mpr ⟨fun m => (outer_mem.mp oj).2 v m c.2.2.2.2.1,i,it,c.2.2.2.2.2⟩
    rw [q.square c,z v uv,neg_zero]
  · intro p
    refine ⟨p.1, LinearMap.mem_ker.mpr ?_⟩
    funext j i
    change X j i.val = 0
    rw [p.1.1.symm.apply i.val j]
    exact p.2 i.val (fun a => disjoint_left.mp outer_disjoint a i.property) j

theorem fringe_rank_exact (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T) :
    fringeRank G T + finrank ℚ (siteSquares G (outerPoints G T)) = finrank ℚ (squareSpace G) := by
  rw [← fringe_kernel h t]
  exact restrict_rank _ _

theorem fringe_rank_bound : FringeRankBound := by
  intro V _ _ G _ h T t
  have a := fringe_rank_exact h t
  have b := outer_trace_bound h T t
  have c := outer_square_ninety_seven h t
  have d := square_lower_nine h
  omega

theorem fringe_square_targets (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (lo : 301 ≤ fringeRank G T)
    (hi : 2 * fringeRank G T + 15 * finrank ℚ (fringeConstants G T) ≤ 680) :
    301 ≤ finrank ℚ (squareSpace G) ∧ finrank ℚ (squareSpace G) ≤ 400 := by
  have a := fringe_rank_exact h t
  have b := (fringe_rank_bound h T t).2
  omega

end Conway99.Correspondence
