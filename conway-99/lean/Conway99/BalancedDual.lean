module

public import Conway99.BalancedContact

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def extendedSquares (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊔ closeSpace G

def squareDual (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (pairing (extendedSquares G ⊔ mixed G))

lemma extended_symm : extendedSquares G ≤ symSpace V :=
  sup_le (fun _ (p : Opposed G _) => p.symm) fun _ p => p.1

lemma extended_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (extendedSquares G) = 2871 := by
  have n : signs G ⊓ closeSpace G = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨(p : Opposed G X),q⟩
    apply (Submodule.mem_bot ℚ).mpr
    apply eq_zero_of_trace_squares
    rw [p.symm.eq]
    exact vanishing_pair p.diag p.edge q
  have t := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (closeSpace G)
  rw [n,finrank_bot,signs_dimension h,close_dimension h] at t
  unfold extendedSquares
  omega

lemma dual_orthogonal (p : X ∈ squareDual G) (q : Y ∈ extendedSquares G ⊔ mixed G) :
    (X * Y).trace = 0 :=
  LinearMap.congr_fun (show pairing (extendedSquares G ⊔ mixed G) X = 0 from p.2) ⟨Y,q⟩

lemma dual_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ ↥(extendedSquares G ⊓ mixed G) = 297 + Module.finrank ℚ (squareDual G) := by
  let S := extendedSquares G ⊔ mixed G
  have s : S ≤ symSpace V := sup_le extended_symm inf_le_left
  have i : S ⊓ squareDual G = ⊥ := by
    refine bot_unique (fun X p => (Submodule.mem_bot ℚ).mpr ?_)
    apply eq_zero_of_trace_squares
    rw [(show X.IsSymm from s p.1).eq]
    exact dual_orthogonal p.2 p.1
  have t : S ⊔ squareDual G ≤ symSpace V := sup_le s inf_le_left
  have a := Submodule.finrank_mono t
  have b := Submodule.finrank_sup_add_finrank_inf_eq S (squareDual G)
  have c := restrict_rank (symSpace V) (pairing S)
  have d := ((symSpace V).map (pairing S)).finrank_le
  have e := Submodule.finrank_sup_add_finrank_inf_eq (extendedSquares G) (mixed G)
  rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at d
  rw [sym_dimension h] at a c
  rw [i,finrank_bot] at b
  rw [extended_dimension h,mixed_dimension h] at e
  change _ + Module.finrank ℚ (squareDual G) = 4950 at c
  unfold S at *
  omega

lemma extended_restriction (h : G.IsSRGWith 99 14 1 2) (p : X ∈ extendedSquares G) :
    X - signProjection G X ∈ closeSpace G := by
  obtain ⟨D,s,Z,z,rfl⟩ := Submodule.mem_sup.mp p
  have u : Opposed G (signProjection G Z) := (sign_proj h).map_mem Z
  have f : signProjection G Z = 0 := by
    apply eq_zero_of_trace_squares
    rw [u.symm.eq,sign_test h u,trace_mul_comm]
    exact vanishing_pair u.diag u.edge z
  rw [map_add,f,(sign_proj h).map_id D s,add_zero,add_sub_cancel_left]
  exact z

lemma restricted_contact (h : G.IsSRGWith 99 14 1 2) :
    ((extendedSquares G ⊓ mixed G).map (signProjection G)) ≤ contactKernel G := by
  rintro _ ⟨X,p,rfl⟩
  have t := closed_shift h (extended_restriction h p.1)
  have a : shift G X = 0 := p.2.2
  rw [map_sub,a,zero_sub,map_neg,neg_eq_zero] at t
  refine ⟨(sign_proj h).map_mem X,LinearMap.mem_ker.mpr ?_⟩
  rwa [contact_apply,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]

theorem balanced_dual_bound (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (squareDual G) + 395 ≤
      Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (outputs G) +
      Module.finrank ℚ (edgeKernel G) := by
  have i : extendedSquares G ⊓ mixed G ⊓ LinearMap.ker (signProjection G) ≤ edgeKernel G := by
    rintro X ⟨p,q⟩
    have e := extended_restriction h p.1
    rw [show signProjection G X = 0 from q,sub_zero] at e
    exact ⟨e,p.2.2⟩
  have a := restrict_rank (extendedSquares G ⊓ mixed G) (signProjection G)
  rw [dual_dimension h] at a
  have b := Submodule.finrank_mono i
  have d := Submodule.finrank_mono (restricted_contact h)
  rw [balanced_contact_identity h]
  omega

theorem balanced_dual_threshold (h : G.IsSRGWith 99 14 1 2)
    (t : 398 + Module.finrank ℚ (edgeKernel G) ≤ Module.finrank ℚ (squareDual G) +
      Module.finrank ℚ ↥(skewEdges G ⊓ LinearMap.ker (boundary G))) :
    100 ≤ Module.finrank ℚ (balancedSpace G) := by
  have a := balanced_dual_bound h
  have b := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at b
  unfold outputs at a
  omega

omit [DecidableEq V] in
lemma bracket_pair (X W : Matrix V V ℚ) :
    (X * commutator G W).trace = -(commutator G X * W).trace := by
  rw [commutator_apply,commutator_apply,Matrix.mul_sub,Matrix.sub_mul,trace_sub,trace_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle X W]
  ring

lemma mixed_double (h : G.IsSRGWith 99 14 1 2) (p : X ∈ mixed G) :
    commutator G (commutator G X) = (49 : ℚ) • X := by
  let A := G.adjMatrix ℚ
  have t : A * X + X * A + X = 0 := p.2
  have a : X * A = -(A * X) - X := by
    calc
      _ = A * X + X * A + X - A * X - X := by abel
      _ = _ := by rw [t,zero_sub]
  have g : A * (A * X) = (12 : ℚ) • X - A * X := by
    rw [← Matrix.mul_assoc, show A * A = _ from adjMatrix_sq_rat h,
      Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
      left_zero h p,smul_zero,add_zero]
  have u : commutator G X = (2 : ℚ) • (A * X) + X := by
    change A * X - X * A = _
    rw [a]
    module
  rw [u,commutator_apply]
  change A * _ - _ * A = _
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc A X A,a,Matrix.mul_sub,Matrix.mul_neg,g]
  module

lemma dual_bracket (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G)
    (w : W ∈ skewEdges G) : (commutator G X * W).trace = 0 := by
  have s : commutator G W ∈ extendedSquares G := by
    have a : boundary G W ∈ signs G := boundary_signs h W
    exact Submodule.mem_sup.mpr ⟨_,a,_,boundary_close h w,add_sub_cancel _ _⟩
  have e := dual_orthogonal p (Submodule.mem_sup_left s)
  rwa [bracket_pair,neg_eq_zero] at e

lemma dual_commutes (h : G.IsSRGWith 99 14 1 2) (p : X ∈ squareDual G) :
    commutator G X = 0 := by
  let C := commutator G X
  let W := (2 : ℚ) • slope G (loads V X)
  let Y := C + W
  have s : X.IsSymm := p.1
  have w : W ∈ skewEdges G := (skewEdges G).smul_mem _ (slope_mem _ _)
  have c : Cᵀ = -C := by
    unfold C
    rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,s.eq,
      TriangleForest.adjMatrix_transpose,neg_sub]
  have y : Yᵀ = -Y := by
    unfold Y
    rw [transpose_add,c,w.1,neg_add]
  have d : Y * onesMatrix V = 0 := by
    unfold Y C W
    ext i j
    rw [commutator_apply,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      ← Matrix.mul_assoc,loads_ones,loads_mul,loads_ones,loads_ones,map_smul,slope_load h,
      halfLaplacian,mulVecLin_apply,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
      Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Matrix.zero_apply]
    simp only [smul_eq_mul]
    ring
  have z := congrArg transpose d
  rw [transpose_mul,onesMatrix_transpose,y,Matrix.mul_neg,transpose_zero,neg_eq_zero] at z
  have m : commutator G Y ∈ mixed G := by
    refine ⟨?_,LinearMap.mem_ker.mpr ?_⟩
    · change (commutator G Y)ᵀ = commutator G Y
      rw [commutator_apply,transpose_sub,transpose_mul,transpose_mul,y,
        TriangleForest.adjMatrix_transpose,Matrix.neg_mul,Matrix.mul_neg]
      abel
    rw [commutator_difference h,z,d,sub_zero,smul_zero]
  have u := dual_orthogonal p (Submodule.mem_sup_right m)
  rw [bracket_pair,neg_eq_zero] at u
  change (C * Y).trace = 0 at u
  unfold Y at u
  rw [Matrix.mul_add,trace_add,show (C * W).trace = 0 from dual_bracket h p w,add_zero] at u
  change C = 0
  apply eq_zero_of_trace_squares
  rw [c,Matrix.mul_neg,trace_neg,u,neg_zero]

theorem dual_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ squareDual G ↔ X.IsSymm ∧ (∀ i, X i i = 0) ∧
      (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
      (∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b) ∧
      G.adjMatrix ℚ * X = X * G.adjMatrix ℚ := by
  constructor
  · intro p
    have s : X.IsSymm := p.1
    have t : signProjection G X = 0 := by
      have u : Opposed G (signProjection G X) := (sign_proj h).map_mem X
      apply eq_zero_of_trace_squares
      rw [u.symm.eq,sign_test h u]
      exact dual_orthogonal p (Submodule.mem_sup_left (Submodule.mem_sup_left
        (show signProjection G X ∈ signs G from u)))
    have f (i j : V) (a : i = j ∨ G.Adj i j) : X i j = 0 := by
      let S : Matrix V V ℚ := Matrix.single i j 1 + Matrix.single j i 1
      have b : S ∈ closeSpace G := by
        refine ⟨?_,?_⟩
        · unfold S
          rw [Matrix.IsSymm,transpose_add,transpose_single,transpose_single,add_comm]
        intro x y n e
        have k : ¬(i = x ∧ j = y) := by
          rintro ⟨rfl,rfl⟩
          exact a.elim n e
        have l : ¬(j = x ∧ i = y) := by
          rintro ⟨rfl,rfl⟩
          exact a.elim n.symm (fun E => e E.symm)
        unfold S
        rw [Matrix.add_apply,Matrix.single_apply,Matrix.single_apply,
          ite_eq_right k,ite_eq_right l,add_zero]
      have r := dual_orthogonal p (Submodule.mem_sup_left (Submodule.mem_sup_right b))
      unfold S at r
      rw [trace_mul_comm,Matrix.add_mul,trace_add,trace_single_mul,trace_single_mul,
        one_smul,one_smul,s.apply i j] at r
      linarith
    exact ⟨s,fun i => f i i (.inl rfl),fun i j e => f i j (.inr e),
      fun _ _ _ _ => zero_projection_equal h s t,sub_eq_zero.mp (dual_commutes h p)⟩
  rintro ⟨s,d,e,q,r⟩
  have t : signProjection G X = 0 := by
    ext i j
    by_cases m : j ∈ Diagonal.across G i
    · obtain ⟨a,b,c⟩ := circuit_of_across h m
      rw [sign_circuit h _ c,s.apply i j,s.apply a b,q c,Matrix.zero_apply]
      ring
    rw [sign_apply,ite_eq_right m,Matrix.zero_apply]
  refine ⟨s,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨M,p⟩
  change (X * M).trace = 0
  obtain ⟨N,l,Y,v,rfl⟩ := Submodule.mem_sup.mp p
  obtain ⟨D,k,Z,z,rfl⟩ := Submodule.mem_sup.mp l
  have a : (X * D).trace = 0 := by
    rw [← sign_test h (show Opposed G D from k),t,Matrix.zero_mul,trace_zero]
  have b : (X * commutator G (commutator G Y)).trace = 0 := by
    rw [bracket_pair,commutator_apply,r,sub_self,Matrix.zero_mul,trace_zero,neg_zero]
  rw [mixed_double h v,Matrix.mul_smul,trace_smul,smul_eq_mul] at b
  rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,a,vanishing_pair d e z]
  linarith

end Conway99.Correspondence
