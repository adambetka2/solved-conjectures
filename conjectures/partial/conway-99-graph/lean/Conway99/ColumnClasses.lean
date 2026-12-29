module

public import Conway99.ColumnCycles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal Module

lemma rotations_le (h : G.IsSRGWith 99 14 1 2) : rotations G ≤ squareSpace G := by
  rintro _ ⟨W,t,rfl⟩
  exact (turns_signs h t).2

lemma column_total (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G) (x : V) :
    ∑ i, readColumn G x Y i = 0 := by
  have t := congrArg (fun M => M x x) (left_zero h p.2)
  change ∑ i : ↥(across G x), Y i x = 0
  rw [sum_coe_sort (across G x) (fun i => Y i x)]
  simp only [Matrix.mul_apply,onesMatrix,Matrix.of_apply,one_mul,Matrix.zero_apply] at t
  rw [← t]
  apply sum_subset (subset_univ _)
  intro i _ n
  have s : Opposed G Y := p.1
  by_cases e : x = i
  · rw [e,s.diag]
  exact s.edge (show G.Adj x i from by_contra fun a => n (mem_across.mpr ⟨e,a⟩)).symm

lemma full_column_rank (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ ((squareSpace G).map (readColumn G x)) ≤ 83 := by
  have w : (squareSpace G).map (readColumn G x) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun k => ?_
    have a : (fun _ => (1 : ℚ)) ∈ (squareSpace G).map (readColumn G x) := by
      rw [k]
      trivial
    obtain ⟨Y,p,t⟩ := a
    have d := column_total h p x
    rw [t,sum_const,card_univ,Fintype.card_coe,count_across h] at d
    norm_num at d
  have t := Submodule.finrank_lt_finrank_of_lt w
  rw [finrank_top,finrank_pi,Fintype.card_coe,count_across h] at t
  omega

lemma class_identity (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (columnClasses G x) + 231 + finrank ℚ ((squareSpace G).map (readColumn G x)) =
    finrank ℚ (squareSpace G) + finrank ℚ (columnMoves G x) := by
  have a := restrict_rank (squareSpace G) (readColumn G x)
  have b := restrict_rank (rotations G) (readColumn G x)
  have d := restrict_rank (zeroColumn G x) (rotations G).mkQ
  rw [Submodule.ker_mkQ,show zeroColumn G x ⊓ rotations G =
      rotations G ⊓ LinearMap.ker (readColumn G x) from by
    rw [zeroColumn,inf_comm (squareSpace G),inf_assoc,inf_eq_right.mpr (rotations_le h),inf_comm]] at d
  have l : finrank ℚ (rotations G) = 231 := turns_boundary h
  unfold columnClasses columnMoves
  unfold zeroColumn at d ⊢
  omega

theorem column_class_bounds (h : G.IsSRGWith 99 14 1 2) (x : V) :
    37 ≤ finrank ℚ (columnClasses G x) ∧
    finrank ℚ (squareSpace G) ≤ finrank ℚ (columnClasses G x) + 251 := by
  have a := column_dimension h x
  have b := full_column_rank h x
  have d := class_identity h x
  have t := (edge_gap_bounds h).2.2.2
  omega

lemma column_vanish (p : Y ∈ zeroColumn G x) (i : V) : Y i x = 0 := by
  have s : Opposed G Y := p.1.1
  by_cases m : i ∈ across G x
  · have t : readColumn G x Y = 0 := p.2
    exact congrFun t ⟨i,m⟩
  by_cases e : x = i
  · rw [e,s.diag]
  exact s.edge (show G.Adj x i from by_contra fun a => m (mem_across.mpr ⟨e,a⟩)).symm

lemma column_block (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ zeroColumn G x)
    (a : G.Adj x i) (b : G.Adj x j) : Y i j = 0 := by
  have s : Opposed G Y := p.1.1
  by_cases n : i = j
  · rw [n,s.diag]
  by_cases e : G.Adj i j
  · exact s.edge e
  obtain ⟨u,v,r,iu,ju,iv,jv,k⟩ := two_parents h n e
  have t : circuit G i u j v := ⟨n,r,iu,ju.symm,jv,iv.symm⟩
  have l := k x a.symm b.symm
  rw [s.square t]
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl|rfl
  · rw [s.symm.apply,column_vanish p,neg_zero]
  rw [column_vanish p,neg_zero]

theorem column_witness (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∃ Y ∈ squareSpace G, Y ∉ rotations G ∧ (∀ i, Y i x = 0) ∧
      ∀ i j, G.Adj x i → G.Adj x j → Y i j = 0 := by
  have w : columnClasses G x ≠ ⊥ := by
    intro t
    have a := (column_class_bounds h x).1
    rw [t,finrank_bot] at a
    omega
  obtain ⟨_,⟨Y,p,rfl⟩,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w
  exact ⟨Y,p.1,fun t => n ((Submodule.Quotient.mk_eq_zero _).mpr t),
    column_vanish p,fun i j a b => column_block h p a b⟩

theorem column_generation_test (u : ColumnGeneration) : Transport.nonexistence := by
  intro g
  obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
  obtain ⟨x,w⟩ := u H h
  obtain ⟨Y,p,n,z,_⟩ := column_witness h x
  exact n (w ⟨p,LinearMap.mem_ker.mpr (funext fun i => z i)⟩)

end Conway99.Correspondence
