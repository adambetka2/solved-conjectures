module

public import Conway99.SquareSplit

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

lemma balanced_test (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X)
    (q : Y ∈ signs G ⊔ mixed G) : (Y * shift G X).trace = 0 := by
  have t : signProjection G (shift G X) = 0 := by
    have d : loads V X = 0 := by
      funext i
      rw [← loads_ones X i i, p.toOpposed.balanced h p.edge_sum, Matrix.zero_apply, Pi.zero_apply]
    rw [← reduced_centered h p.toOpposed d, balanced_reduced h p]
  obtain ⟨D,s,R,r,rfl⟩ := Submodule.mem_sup.mp q
  rw [Matrix.add_mul,trace_add,← shift_pairing R,show shift G R = 0 from r.2,
    Matrix.zero_mul,trace_zero,add_zero,trace_mul_comm,← sign_test h (show Opposed G D from s),
    t,Matrix.zero_mul,trace_zero]

lemma shift_tests (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (q : shift G X ∈ tests G) : ∃ Y ∈ closeSpace G, shift G X = shift G Y := by
  obtain ⟨_,⟨Y,m,rfl⟩,_,t,e⟩ := Submodule.mem_sup.mp q
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp t
  have f : shift G (X - Y) = a • onesMatrix V := by rw [map_sub,← e]; abel
  have d : ((X - Y) * onesMatrix V).trace =
      ((X - Y) * G.adjMatrix ℚ).trace + (X - Y).trace := by
    rw [Matrix.sub_mul,Matrix.sub_mul,trace_sub,trace_sub,trace_sub,p.total h,vanishing_adj p.edge,
      show X.trace = 0 by simp [Matrix.trace,p.diag],close_total m]
    ring
  have r := shift_trace (G := G) (X - Y)
  have s := shift_adj_trace h (X - Y)
  have u := shift_total h (X - Y)
  rw [f,trace_smul,smul_eq_mul,onesMatrix_trace h] at r
  rw [f,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm (onesMatrix V),adjMatrix_mul_ones h,
    trace_smul,smul_eq_mul,onesMatrix_trace h] at s
  rw [f,Matrix.smul_mul,trace_smul,smul_eq_mul,ones_mul_ones h,trace_smul,smul_eq_mul,
    onesMatrix_trace h] at u
  have z : a = 0 := by linarith
  rw [z,zero_smul,add_zero] at e
  exact ⟨Y,m,e.symm⟩

lemma residual_preimage (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    balancedSpace G ⊓ (tests G).comap (shift G) = residual c := by
  apply le_antisymm
  · intro X p
    have t : Balanced G X := p.1
    exact (residual_condition h c).mpr ⟨t,shift_tests h t.toOpposed p.2⟩
  intro X p
  obtain ⟨Y,m,e⟩ := residual_shift h p
  exact ⟨residual_le_balanced h c p, Submodule.mem_sup_left ⟨_,m,e.symm⟩⟩

def extendedTests (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  tests G ⊔ (balancedSpace G).map (shift G)

lemma extended_tests_symm : extendedTests G ≤ symSpace V := by
  refine sup_le tests_symm ?_
  rintro _ ⟨X,p,rfl⟩
  exact shift_symm (G := G) (show Balanced G X from p).symm

lemma extended_inf (h : G.IsSRGWith 99 14 1 2) :
    (signs G ⊔ mixed G) ⊓ extendedTests G = ⊥ := by
  apply bot_unique
  intro X p
  have s : X.IsSymm := extended_tests_symm p.2
  obtain ⟨Y,t,_,⟨Z,m,rfl⟩,e⟩ := Submodule.mem_sup.mp p.2
  apply (Submodule.mem_bot ℚ).mpr
  apply eq_zero_of_trace_squares
  rw [s.eq,← e,Matrix.mul_add,trace_add,e,perpendicular h p.1 t,balanced_test h m p.1,add_zero]

theorem square_excess (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    Module.finrank ℚ (balancedSpace G) + 298 ≤
      Module.finrank ℚ (residual c) + Module.finrank ℚ (squareSpace G) +
        Module.finrank ℚ (edgeKernel G) := by
  have t := Submodule.finrank_mono
    (show (signs G ⊔ mixed G) ⊔ extendedTests G ≤ symSpace V from sup_le square_symm extended_tests_symm)
  have a := Submodule.finrank_sup_add_finrank_inf_eq (signs G ⊔ mixed G) (extendedTests G)
  have b := Submodule.finrank_sup_add_finrank_inf_eq (signs G) (mixed G)
  rw [sym_dimension h] at t
  rw [extended_inf h,finrank_bot] at a
  rw [signs_dimension h,mixed_dimension h] at b
  let f := (tests G).mkQ.comp (shift G)
  have z : LinearMap.ker f = (tests G).comap (shift G) := by
    unfold f
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  have r := restrict_rank (balancedSpace G) f
  rw [z,residual_preimage h c] at r
  have v := restrict_rank (extendedTests G) (tests G).mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr (show tests G ≤ extendedTests G from le_sup_left)] at v
  have d : (balancedSpace G).map f ≤ (extendedTests G).map (tests G).mkQ := by
    rintro _ ⟨X,m,rfl⟩
    exact ⟨_,Submodule.mem_sup_right ⟨_,m,rfl⟩,rfl⟩
  have u := Submodule.finrank_mono d
  have q := tests_dimension h
  unfold squareSpace
  omega

theorem square_upper (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) + 529 ≤
      2 * Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (silent G) := by
  obtain ⟨c⟩ := corners_exist G
  have t := square_excess h c
  have a := residual_exact h c
  omega

theorem square_threshold (h : G.IsSRGWith 99 14 1 2)
    (s : Module.finrank ℚ (squareSpace G) ≤ 307) :
    Module.finrank ℚ (balancedSpace G) ≤ 98 := by
  have t := square_upper h
  have k := edge_kernel_bound h
  have q := boundary_kernel h
  unfold silent at t
  omega
theorem excess_threshold (h : G.IsSRGWith 99 14 1 2)
    (s : Module.finrank ℚ (squareSpace G) + Module.finrank ℚ (edgeKernel G) ≤ 314) :
    Module.finrank ℚ (balancedSpace G) + Module.finrank ℚ (edgeKernel G) ≤ 99 := by
  have t := square_upper h
  have q := boundary_kernel h
  unfold silent at t
  omega

end Conway99.Correspondence
