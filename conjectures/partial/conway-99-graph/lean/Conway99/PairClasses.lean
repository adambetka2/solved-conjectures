module

public import Conway99.PairMoves

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Module

theorem pair_class_identity (x y : V) :
    finrank ℚ (pairClasses G x y) + finrank ℚ ((zeroColumn G x).map (secondColumn G x y)) =
    finrank ℚ (columnClasses G x) + finrank ℚ (pairMoves G x y) := by
  have a := restrict_rank (zeroColumn G x) (secondColumn G x y)
  have b := restrict_rank (zeroColumn G x ⊓ rotations G) (secondColumn G x y)
  have c := restrict_rank (zeroColumn G x) (rotations G).mkQ
  have d := restrict_rank (zeroPair G x y) (rotations G).mkQ
  rw [Submodule.ker_mkQ] at c d
  rw [show zeroPair G x y ⊓ rotations G =
      zeroColumn G x ⊓ rotations G ⊓ LinearMap.ker (secondColumn G x y) from by
    rw [zeroPair,inf_right_comm]] at d
  unfold columnClasses pairClasses pairMoves
  unfold zeroPair at d ⊢
  omega

theorem pair_class_bounds (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    11 ≤ finrank ℚ (pairClasses G x y) ∧
    finrank ℚ (squareSpace G) ≤ finrank ℚ (pairClasses G x y) + 277 := by
  have t := pair_class_identity (G := G) x y
  have a := second_column_rank h e
  have b := pair_move_rank h e
  have d := column_class_bounds h x
  omega

theorem pair_witness (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    ∃ Y ∈ squareSpace G, Y ∉ rotations G ∧ (∀ i, Y i x = 0 ∧ Y i y = 0) ∧
      ∀ i j, (G.Adj x i ∧ G.Adj x j) ∨ (G.Adj y i ∧ G.Adj y j) → Y i j = 0 := by
  have w : pairClasses G x y ≠ ⊥ := by
    intro t
    have a := (pair_class_bounds h e).1
    rw [t,finrank_bot] at a
    omega
  obtain ⟨_,⟨Y,p,rfl⟩,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w
  rw [SetLike.mem_coe,zero_pair_iff h e] at p
  refine ⟨Y,p.1.1,fun t => n ((Submodule.Quotient.mk_eq_zero _).mpr t),
    fun i => ⟨column_vanish p.1 i,column_vanish p.2 i⟩,?_⟩
  rintro i j (⟨a,b⟩|⟨a,b⟩)
  · exact column_block h p.1 a b
  exact column_block h p.2 a b

theorem pair_generation_test (u : PairGeneration) : Transport.nonexistence := by
  intro g
  obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
  obtain ⟨x,y,e,w⟩ := u H h
  obtain ⟨Y,p,n,z,_⟩ := pair_witness h e
  rw [zero_pair_iff h e] at w
  exact n (w ⟨⟨p,LinearMap.mem_ker.mpr (funext fun i => (z i).1)⟩,
    ⟨p,LinearMap.mem_ker.mpr (funext fun i => (z i).2)⟩⟩)

end Conway99.Correspondence
