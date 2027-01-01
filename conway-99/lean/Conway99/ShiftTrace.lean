module

public import Conway99.DiagonalSigns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

omit [DecidableEq V] in
lemma shift_pairing (X Y : Matrix V V ℚ) :
    (shift G X * Y).trace = (X * shift G Y).trace := by
  rw [shift_apply, shift_apply, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    trace_add, trace_add, trace_add, trace_add, Matrix.mul_assoc,
    trace_mul_comm (G.adjMatrix ℚ) (X * Y), Matrix.mul_assoc, Matrix.mul_assoc,
    add_comm ((X * (Y * G.adjMatrix ℚ)).trace)]

omit [DecidableEq V] in
lemma shift_trace (X : Matrix V V ℚ) :
    (shift G X).trace = 2 * (X * G.adjMatrix ℚ).trace + X.trace := by
  rw [shift_apply, trace_add, trace_add, trace_mul_comm, two_mul]

lemma shift_adj_trace (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    (shift G X * G.adjMatrix ℚ).trace =
      24 * X.trace - (X * G.adjMatrix ℚ).trace + 4 * (X * onesMatrix V).trace := by
  rw [shift_pairing, shift_apply, adjMatrix_sq_rat h]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    trace_add, trace_sub, trace_smul, smul_eq_mul]
  ring

omit [DecidableEq V] in
lemma shift_total (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    (shift G X * onesMatrix V).trace = 29 * (X * onesMatrix V).trace := by
  have t := congrArg transpose (adjMatrix_mul_ones h)
  rw [transpose_mul, transpose_smul, onesMatrix_transpose, TriangleForest.adjMatrix_transpose] at t
  rw [shift_pairing, shift_apply, t, adjMatrix_mul_ones h]
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
  ring

lemma close_total (p : X ∈ closeSpace G) :
    (X * onesMatrix V).trace = (X * G.adjMatrix ℚ).trace + X.trace := by
  simp only [Matrix.trace, diag_apply, close_row p, sum_add_distrib]

lemma ones_outside (h : G.IsSRGWith 99 14 1 2) :
    onesMatrix V ∉ (closeSpace G).map (shift G) := by
  rintro ⟨X,p,e⟩
  have a := shift_trace (G := G) X
  have b := shift_adj_trace h X
  have d := shift_total h X
  rw [e, onesMatrix_trace h] at a
  rw [e, trace_mul_comm (onesMatrix V), adjMatrix_mul_ones h, trace_smul,
    smul_eq_mul, onesMatrix_trace h] at b
  rw [e, ones_mul_ones h, trace_smul, smul_eq_mul, onesMatrix_trace h] at d
  linarith [close_total p]

omit [DecidableEq V] in
lemma vanishing_pair (z : ∀ i, Y i i = 0) (e : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0)
    (p : X ∈ closeSpace G) : (Y * X).trace = 0 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases n : j = i
  · subst j; rw [z, zero_mul]
  by_cases a : G.Adj j i
  · rw [e a.symm, zero_mul]
  rw [p.2 n a, mul_zero]

omit [DecidableEq V] in
lemma vanishing_adj (e : ∀ ⦃i j⦄, G.Adj i j → Y i j = 0) :
    (Y * G.adjMatrix ℚ).trace = 0 := by
  simp only [Matrix.trace, diag_apply, _root_.SimpleGraph.mul_adjMatrix_apply]
  exact sum_eq_zero fun i _ => sum_eq_zero fun j m => e (by simpa using m)

lemma Opposed.total (p : Opposed G Y) (h : G.IsSRGWith 99 14 1 2) :
    (Y * onesMatrix V).trace = 0 := by
  have e := shift_adj_trace h Y
  have r : Y.trace = 0 := by simp [Matrix.trace, p.diag]
  rw [vanishing_adj (Y := shift G Y) (fun _ _ => p.shift_edge h), r, vanishing_adj p.edge] at e
  linarith

def tests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (closeSpace G).map (shift G) ⊔ Submodule.span ℚ {onesMatrix V}

lemma tests_symm : tests G ≤ symSpace V := by
  refine sup_le ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨X,p,rfl⟩
    exact shift_symm (G := G) p.1
  intro X e
  obtain rfl : X = onesMatrix V := e
  exact onesMatrix_transpose

lemma square_symm : signs G ⊔ mixed G ≤ symSpace V :=
  sup_le (fun _ (p : Opposed G _) => p.symm) inf_le_left

lemma perpendicular (h : G.IsSRGWith 99 14 1 2) (p : X ∈ signs G ⊔ mixed G)
    (q : Y ∈ tests G) : (X * Y).trace = 0 := by
  obtain ⟨D,s,R,r,rfl⟩ := Submodule.mem_sup.mp p
  obtain ⟨_,⟨Z,k,rfl⟩,_,w,rfl⟩ := Submodule.mem_sup.mp q
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  have u : Opposed G D := s
  have v : shift G R = 0 := r.2
  have d := vanishing_pair u.shift_diag (fun _ _ => u.shift_edge h) k
  rw [Matrix.mul_add, trace_add, ← shift_pairing, map_add, v, add_zero, d,
    Matrix.mul_smul, Matrix.add_mul, trace_smul, trace_add, u.total h, shift_centered h v,
    trace_zero, add_zero, smul_zero, add_zero]

lemma perpendicular_inf (h : G.IsSRGWith 99 14 1 2) :
    (signs G ⊔ mixed G) ⊓ tests G = ⊥ := by
  apply eq_bot_iff.mpr
  intro X p
  have s : X.IsSymm := tests_symm p.2
  exact eq_zero_of_trace_squares (by rw [s.eq]; exact perpendicular h p.1 p.2)

lemma restrict_rank {U W : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    [AddCommGroup W] [Module ℚ W] (S : Submodule ℚ U) (T : U →ₗ[ℚ] W) :
    Module.finrank ℚ (S.map T) + Module.finrank ℚ ↥(S ⊓ LinearMap.ker T) =
      Module.finrank ℚ S := by
  have t := (T.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at t
  exact t

lemma tests_dimension (h : G.IsSRGWith 99 14 1 2) :
    793 ≤ Module.finrank ℚ (tests G) + Module.finrank ℚ (edgeKernel G) := by
  have s : (closeSpace G).map (shift G) < tests G := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro e
    apply ones_outside h
    rw [e]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have p := Submodule.finrank_lt_finrank_of_lt s
  have t := restrict_rank (closeSpace G) (shift G)
  rw [close_dimension h] at t
  unfold edgeKernel
  omega

def squareSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] := signs G ⊓ mixed G

theorem dimension_sum (h : G.IsSRGWith 99 14 1 2) :
    298 ≤ Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) := by
  have s : (signs G ⊔ mixed G) ⊔ tests G ≤ symSpace V :=
    sup_le square_symm tests_symm
  have a := Submodule.finrank_mono s
  have b := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) (tests G)
  have c := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [sym_dimension h] at a
  rw [perpendicular_inf h, finrank_bot] at b
  rw [signs_dimension h, mixed_dimension h] at c
  have d := tests_dimension h
  unfold squareSpace
  omega

theorem square_dimension (h : G.IsSRGWith 99 14 1 2) :
    285 ≤ Module.finrank ℚ (squareSpace G) := by
  have a := dimension_sum h
  have b := edge_kernel_bound h
  omega

end Conway99.Correspondence
