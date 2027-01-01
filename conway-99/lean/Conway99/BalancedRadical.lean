module

public import Conway99.BalancedMargins

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def dualRadical (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  squareDual G ⊓ LinearMap.ker ((pairing (squareDual G)).comp (shift G))

lemma dual_complete (h : G.IsSRGWith 99 14 1 2) :
    (extendedSquares G ⊔ mixed G) ⊔ squareDual G = symSpace V := by
  let S := extendedSquares G ⊔ mixed G
  have s : S ≤ symSpace V := sup_le extended_symm inf_le_left
  have i : S ⊓ squareDual G = ⊥ := by
    refine bot_unique (fun X p => (Submodule.mem_bot ℚ).mpr ?_)
    apply eq_zero_of_trace_squares
    rw [(show X.IsSymm from s p.1).eq]
    exact dual_orthogonal p.2 p.1
  have a := Submodule.finrank_sup_add_finrank_inf_eq S (squareDual G)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (extendedSquares G) (mixed G)
  rw [i,finrank_bot] at a
  rw [extended_dimension h,mixed_dimension h,dual_dimension h] at b
  refine Submodule.eq_of_le_of_finrank_le (sup_le s inf_le_left) ?_
  rw [sym_dimension h]
  unfold S at *
  omega

lemma radical_iff (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) :
    X ∈ dualRadical G ↔ shift G X ∈ extendedSquares G ⊔ mixed G := by
  constructor
  · intro q
    have r : shift G X ∈ symSpace V := shift_symm (G := G) p.1
    rw [← dual_complete h] at r
    obtain ⟨S,u,Y,v,e⟩ := Submodule.mem_sup.mp r
    have a : (shift G X * Y).trace = 0 :=
      LinearMap.congr_fun (show pairing (squareDual G) (shift G X) = 0 from q.2) ⟨Y,v⟩
    rw [← e,Matrix.add_mul,trace_add,trace_mul_comm S,dual_orthogonal v u,zero_add] at a
    have b : Y = 0 := by
      apply eq_zero_of_trace_squares
      rw [(show Y.IsSymm from v.1).eq]
      exact a
    rwa [← e,b,add_zero]
  intro q
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨Y,t⟩
  change (shift G X * Y).trace = 0
  rw [trace_mul_comm]
  exact dual_orthogonal t q

def nonedgeUnit (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  onesMatrix V - 1 - G.adjMatrix ℚ

lemma nonedge_dual (h : G.IsSRGWith 99 14 1 2) : nonedgeUnit G ∈ squareDual G := by
  have a := congrArg transpose (adjMatrix_mul_ones h)
  rw [transpose_mul,onesMatrix_transpose,TriangleForest.adjMatrix_transpose,transpose_smul,
    onesMatrix_transpose] at a
  rw [dual_iff h]
  unfold nonedgeUnit
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Matrix.IsSymm,transpose_sub,transpose_sub,transpose_one,onesMatrix_transpose,
      TriangleForest.adjMatrix_transpose]
  · intro i
    simp [onesMatrix]
  · intro i j e
    simp [onesMatrix,e.ne,e]
  · intro i u j v q
    simp [onesMatrix,q.1,q.2.1,q.missing h,q.rot.missing h]
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_one,
    Matrix.one_mul,a,adjMatrix_mul_ones h]

lemma radical_center (h : G.IsSRGWith 99 14 1 2) (p : X ∈ dualRadical G) :
    X * onesMatrix V = 0 := by
  have t := dual_commutes h p.1
  have s := commutator_difference h X
  rw [t,map_zero,eq_comm,smul_eq_zero] at s
  apply constant_total h (sub_eq_zero.mp (s.resolve_left (by norm_num)))
  have a : (shift G X * nonedgeUnit G).trace = 0 :=
    LinearMap.congr_fun (show pairing (squareDual G) (shift G X) = 0 from p.2) ⟨_,nonedge_dual h⟩
  obtain ⟨_,d,e,_⟩ := (dual_iff h).mp p.1
  rw [nonedgeUnit,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,trace_sub,trace_sub,
    shift_total h,shift_trace,shift_adj_trace h,vanishing_adj e,show X.trace = 0 by
      simp [Matrix.trace,d]] at a
  linarith

lemma shift_square_center (h : G.IsSRGWith 99 14 1 2) (p : X.IsSymm)
    (t : X * onesMatrix V = 0) :
    shift G (shift G X) = (49 : ℚ) • X - commutator G (commutator G X) := by
  have u := congrArg transpose t
  rw [transpose_mul,onesMatrix_transpose,p.eq,transpose_zero] at u
  let A := G.adjMatrix ℚ
  have a : A * (A * X) = (12 : ℚ) • X - A * X := by
    rw [← Matrix.mul_assoc,show A * A = _ from adjMatrix_sq_rat h, Matrix.add_mul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, u, smul_zero, add_zero]
  have b : X * (A * A) = (12 : ℚ) • X - X * A := by
    rw [show A * A = _ from adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.mul_one,Matrix.mul_smul,t,smul_zero,add_zero]
  simp only [shift_apply,commutator_apply,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_assoc,← show A = G.adjMatrix ℚ from rfl,a,b]
  module

lemma contact_to_radical (h : G.IsSRGWith 99 14 1 2) (p : X ∈ contactKernel G) :
    shift G X ∈ dualRadical G := by
  have a := (contact_dual h p.1).mp p
  have s : Opposed G X := p.1
  have t := dual_center h a (s.total h)
  have d : commutator G (commutator G X) ∈ mixed G := by
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · change (commutator G (commutator G X)).IsSymm
      rw [← sub_sub_cancel ((49 : ℚ) • X) (commutator G (commutator G X)),
        ← shift_square_center h s.symm t]
      exact (s.symm.smul _).sub (shift_symm (shift_symm s.symm))
    rw [← shift_commutator,← shift_commutator,dual_commutes h a,map_zero]
  rw [radical_iff h a,shift_square_center h s.symm t]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
    ((signs G).smul_mem _ p.1))) (Submodule.mem_sup_right d)

theorem radical_image (h : G.IsSRGWith 99 14 1 2) :
    (contactKernel G).map (shift G) = dualRadical G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,p,rfl⟩
    exact contact_to_radical h p
  intro X p
  obtain ⟨S,u,M,m,e⟩ := Submodule.mem_sup.mp ((radical_iff h p.1).mp p)
  obtain ⟨D,s,Z,z,rfl⟩ := Submodule.mem_sup.mp u
  have v := congrArg (shift G) e
  rw [map_add,map_add,show shift G M = 0 from m.2,add_zero,
    shift_square_center h p.1.1 (radical_center h p),dual_commutes h p.1,map_zero,sub_zero] at v
  have y : shift G D + shift G Z ∈ squareDual G := by
    rw [v]
    exact (squareDual G).smul_mem _ p.1
  have d : Opposed G D := s
  have w : Z ∈ thinEdges G := by
    rw [thinEdges,Submodule.mem_inf,Submodule.mem_comap,shift_dual h z.1]
    rw [← map_add] at y
    obtain ⟨a,b,_⟩ := (shift_dual h (d.symm.add z.1)).mp y
    refine ⟨z,?_,?_,closed_shift h z⟩
    · intro i
      have g := a i
      rwa [map_add,Matrix.add_apply,d.shift_diag,zero_add] at g
    intro i j k
    have g := b k
    rwa [map_add,Matrix.add_apply,d.shift_edge h k,zero_add] at g
  have n := thin_characterization h w
  have q := congrArg (shift G) (section_right h n)
  rw [margin_apply,map_sub,commutator_shift h (section_mem _) (section_rows h n),zero_sub] at q
  let F := (1/49 : ℚ) • (D - boundary G (edgeSection G Z))
  have g : F ∈ signs G := (signs G).smul_mem _ ((signs G).sub_mem s (boundary_signs h _))
  have j : shift G F = X := by
    unfold F
    rw [map_smul,map_sub,sub_eq_add_neg,q,v,smul_smul]
    norm_num
  refine ⟨F,(contact_dual h g).mpr ?_,j⟩
  rw [j]
  exact p.1

theorem radical_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (contactKernel G) =
      Module.finrank ℚ (dualRadical G) + Module.finrank ℚ (squareSpace G) := by
  have d : contactKernel G ⊓ LinearMap.ker (shift G) = squareSpace G := by
    refine le_antisymm ?_ ?_
    · rintro X ⟨p,q⟩
      exact ⟨p.1,(show Opposed G X from p.1).symm,q⟩
    intro X p
    refine ⟨(contact_dual h p.1).mpr ?_,p.2.2⟩
    rw [show shift G X = 0 from p.2.2]
    exact Submodule.zero_mem _
  have s := restrict_rank (contactKernel G) (shift G)
  rwa [d,radical_image h,eq_comm] at s

theorem balanced_radical_identity (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + 662 =
      Module.finrank ℚ (squareDual G) + Module.finrank ℚ (dualRadical G) +
        Module.finrank ℚ (silent G) := by
  have a := balanced_contact_identity h
  have b := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at b
  rw [radical_rank h] at a
  have t := dual_square_identity h
  unfold outputs at a
  unfold silent
  omega

theorem balanced_radical_threshold (h : G.IsSRGWith 99 14 1 2) :
    100 ≤ Module.finrank ℚ (balancedSpace G) ↔
      762 ≤ Module.finrank ℚ (squareDual G) + Module.finrank ℚ (dualRadical G) +
        Module.finrank ℚ (silent G) := by
  rw [← balanced_radical_identity h]
  omega

end Conway99.Correspondence
