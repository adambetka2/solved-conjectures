module

public import Conway99.BalancedRestriction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

def faceWeights (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (closeProjection G) ⊓ LinearMap.ker (signProjection G) ⊓
    LinearMap.ker ((closeProjection G).comp (shift G))

def faceRelations (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  faceWeights G ⊓ LinearMap.ker (pairing (farMixed G))

lemma face_equations (h : G.IsSRGWith 99 14 1 2) :
    faceImage G ≤ faceWeights G := by
  rintro _ ⟨Y,⟨m,z⟩,rfl⟩
  have t : Opposed G (signProjection G Y) := (sign_proj h).map_mem Y
  change Y - signProjection G Y ∈ faceWeights G
  refine ⟨⟨⟨(show Y.IsSymm from m.1).sub t.symm,LinearMap.mem_ker.mpr ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
  · rw [map_sub,show closeProjection G Y = 0 from z,
      (close_zero_iff t.symm).mpr ⟨t.diag,t.edge⟩,sub_zero]
  · rw [map_sub,(sign_proj h).map_id _ t,sub_self]
  rw [LinearMap.comp_apply,map_sub,show shift G Y = 0 from m.2,map_sub,map_zero,
    (close_zero_iff (shift_symm t.symm)).mpr ⟨t.shift_diag,fun _ _ => t.shift_edge h⟩,sub_zero]

lemma face_opposed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ faceWeights G) (s : Y ∈ signs G) :
    (X * Y).trace = 0 := by
  rw [← sign_test h (show Opposed G Y from s),show signProjection G X = 0 from p.1.2,
    Matrix.zero_mul,trace_zero]

lemma face_edges (h : G.IsSRGWith 99 14 1 2) (p : X ∈ faceWeights G) (e : G.Adj x y) :
    (X * G.adjMatrix ℚ) x y = 0 := by
  have s : X.IsSymm := p.1.1.1
  obtain ⟨d,a⟩ := (close_zero_iff s).mp p.1.1.2
  have t := ((close_zero_iff (shift_symm s)).mp
    (show closeProjection G (shift G X) = 0 from p.2)).2 e
  have v := vanishing_pair d a (boundary_close h (dart_mem e))
  rw [Matrix.mul_sub,trace_sub,face_opposed h p (boundary_signs h _),sub_zero,
    bracket_pair,neg_eq_zero,dartSkew,Matrix.mul_sub,trace_sub,
    trace_mul_comm _ (Matrix.single x y _),trace_mul_comm _ (Matrix.single y x _),
    trace_single_mul,trace_single_mul,one_smul,one_smul,commutator_apply,Matrix.sub_apply,
    Matrix.sub_apply,symm_adj s,symm_adj s] at v
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,a e,symm_adj s] at t
  linarith

theorem face_data (h : G.IsSRGWith 99 14 1 2) (p : X ∈ faceImage G) :
    X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ ⦃i j⦄, G.Adj i j → X i j = 0) ∧
      (∀ ⦃i a j b⦄, circuit G i a j b → X i j = X a b) ∧
      (∀ ⦃i j⦄, G.Adj i j → (X * G.adjMatrix ℚ) i j = 0) := by
  have t := face_equations h p
  have s : X.IsSymm := t.1.1.1
  obtain ⟨d,a⟩ := (close_zero_iff s).mp t.1.1.2
  exact ⟨s,d,a,fun _ _ _ _ => zero_projection_equal h s t.1.2,fun _ _ => face_edges h t⟩

lemma face_tests (h : G.IsSRGWith 99 14 1 2) (p : X ∈ faceWeights G) (q : Y ∈ tests G) :
    (X * Y).trace = 0 := by
  have s : X.IsSymm := p.1.1.1
  obtain ⟨d,a⟩ := (close_zero_iff s).mp p.1.1.2
  obtain ⟨f,b⟩ := (close_zero_iff (shift_symm s)).mp
    (show closeProjection G (shift G X) = 0 from p.2)
  have m := shift_adj_trace h X
  rw [vanishing_adj b,vanishing_adj a,show X.trace = 0 by simp [Matrix.trace,d]] at m
  have r : (X * onesMatrix V).trace = 0 := by linarith
  obtain ⟨_,⟨Z,t,rfl⟩,_,w,rfl⟩ := Submodule.mem_sup.mp q
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  rw [Matrix.mul_add,trace_add,← shift_pairing,vanishing_pair f b t,Matrix.mul_smul,trace_smul,
    r,smul_zero,add_zero]

lemma face_relations_inf (h : G.IsSRGWith 99 14 1 2) :
    (signs G ⊔ mixed G) ⊓ faceRelations G = ⊥ := by
  refine bot_unique ?_
  rintro X ⟨p,q⟩
  have t : X.IsSymm := q.1.1.1.1
  apply (Submodule.mem_bot ℚ).mpr
  apply eq_zero_of_trace_squares
  rw [t.eq]
  obtain ⟨D,s,R,m,u⟩ := Submodule.mem_sup.mp p
  have k : Opposed G D := s
  have v : R ∈ farMixed G := by
    refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
    have d : closeProjection G X = 0 := q.1.1.1.2
    rwa [← u,map_add,(close_zero_iff k.symm).mpr ⟨k.diag,k.edge⟩,zero_add] at d
  have g : (X * R).trace = 0 :=
    LinearMap.congr_fun (show pairing (farMixed G) X = 0 from q.2) ⟨R,v⟩
  calc
    _ = (X * (D + R)).trace := by rw [u]
    _ = 0 := by rw [Matrix.mul_add,trace_add,face_opposed h q.1 s,g,add_zero]

theorem face_relation_bound (h : G.IsSRGWith 99 14 1 2) :
    298 + Module.finrank ℚ (faceRelations G) ≤
      Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) := by
  let S := (signs G ⊔ mixed G) ⊔ faceRelations G
  have t : S ≤ symSpace V := sup_le square_symm (fun _ q => q.1.1.1.1)
  have i : S ⊓ tests G = ⊥ := by
    refine bot_unique ?_
    rintro X ⟨p,q⟩
    apply (Submodule.mem_bot ℚ).mpr
    apply eq_zero_of_trace_squares
    rw [(show X.IsSymm from t p).eq]
    obtain ⟨Y,m,Z,n,u⟩ := Submodule.mem_sup.mp p
    have d := perpendicular h m q
    have a := face_tests h n.1 q
    calc
      _ = ((Y + Z) * X).trace := by rw [u]
      _ = 0 := by rw [Matrix.add_mul,trace_add,d,a,add_zero]
  have v := Submodule.finrank_mono
    (show S ⊔ tests G ≤ symSpace V from sup_le t tests_symm)
  have a := Submodule.finrank_sup_add_finrank_inf_eq S (tests G)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) (faceRelations G)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  have d := tests_dimension h
  rw [sym_dimension h] at v
  rw [i,finrank_bot] at a
  rw [face_relations_inf h,finrank_bot] at b
  rw [signs_dimension h,mixed_dimension h] at c
  unfold S at *
  unfold squareSpace
  omega

theorem balanced_face_bound (h : G.IsSRGWith 99 14 1 2) :
    67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (faceRelations G) ≤
      Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) := by
  have t := face_relation_bound h
  have a := square_lower h
  omega

theorem balanced_face_threshold (h : G.IsSRGWith 99 14 1 2)
    (p : 57 ≤ Module.finrank ℚ (faceRelations G) + Module.finrank ℚ (silent G)) :
    100 ≤ Module.finrank ℚ (balancedSpace G) := by
  have t := balanced_face_bound h
  have a := surplus_kernel h
  omega

end Conway99.Correspondence
