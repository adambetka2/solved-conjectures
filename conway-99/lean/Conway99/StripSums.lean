module

public import Conway99.CommutingTests

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y p q u v a b : V}

local notation "𝔽" => ZMod 2


theorem commuting_strip_sums (h : G.IsSRGWith 99 14 1 2) {Z : Matrix V V 𝔽}
    (m : Z ∈ rootExterior G x) (t : rootTests G x Z = 0) (e : G.Adj x a) :
    (∑ p ∈ (across G x).filter (G.Adj a), bracket G Z a p) = 0 ∧
    (∑ p ∈ (across G x).filter (fun p => ¬G.Adj a p ∧ a ∉ tips G x p), bracket G Z a p) = 0 := by
  have b := commuting_binary (n := 1) (G := G) (x := x) (Z := Z)
    (by rw [commuting_initial h]; exact ⟨m,LinearMap.mem_ker.mpr t⟩)
  have f (p : V) : bracket G Z a p = ∑ i ∈ G.neighborFinset a, Z i p := by
    have r (i : V) : Z a i = 0 := (m.1.1 _ _).trans (m.2 a (fun k => (mem_across.mp k).2 e) i)
    simp only [bracket_value,r,sum_const_zero,add_zero]
  have z : ∑ p, bracket G Z a p = 0 := by
    simp only [f]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    exact (sum_congr rfl fun p _ => m.1.1 i p).trans ((commuting_tests.mp t).2.1 i)
  refine ⟨sum_eq_zero fun p k => b.2.signed.edge (mem_filter.mp k).2,?_⟩
  rw [← z]
  apply sum_subset (subset_univ _)
  intro p _ k
  by_cases n : p ∈ across G x
  · by_cases w : G.Adj a p
    · exact b.2.signed.edge w
    exact b.2.opposite p n a (by_contra fun l => k (mem_filter.mpr ⟨n,w,l⟩))
  simp only [f,fun i => m.2 p n i,sum_const_zero]

end Conway99.Correspondence
