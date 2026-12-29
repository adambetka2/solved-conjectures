module

public import Conway99.VertexAction

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

lemma reduced_signs (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    Opposed G (reduced G X) :=
  (signs G).sub_mem (contact_signs h X) (potential_signs h (liftLoad G X))

omit [DecidableEq V] in
lemma endpoint_pair (p : X.IsSymm) (f : V → ℚ) :
    (endpoints V f * X).trace = 2 * (f ⬝ᵥ loads V X) := by
  change (∑ i, ∑ j, (f i + f j) * X j i) = _
  have s (i : V) : ∑ j, X j i = loads V X i := by
    rw [loads_apply]
    exact sum_congr rfl fun j _ => p.apply i j
  simp only [add_mul,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j * X j i)]
  simp only [← mul_sum, s, dotProduct, ← loads_apply, two_mul]

lemma potential_pair (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (f : V → ℚ) :
    (potential G f * X).trace = -4 * (f ⬝ᵥ loads V X) := by
  rw [potential_apply, Matrix.smul_mul, trace_smul, smul_eq_mul, sign_test h p,
    endpoint_pair p.symm]
  ring

lemma reduced_adjoint (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (q : Opposed G Y) :
    (reduced G X * Y).trace = (X * reduced G Y).trace := by
  have t : (rowInverse G)ᵀ = rowInverse G := by
    simp only [rowInverse, transpose_sub, transpose_smul, projOne_transpose,
      projE_transpose, projF_transpose]
  rw [reduced, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, contact_adjoint h, potential_pair h q,
    trace_mul_comm X (potential G _), potential_pair h p, liftLoad_apply h p, liftLoad_apply h q,
    dotProduct_comm (rowInverse G *ᵥ loads V X), dotProduct_mulVec, ← mulVec_transpose,t]

lemma reduced_center (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) :
    loads V (reduced G X) = 0 := by
  funext i
  have t := reduced_adjoint h (potential_signs h (Pi.single i 1)) p
  rw [potential_pair h (reduced_signs h X), ← slope_boundary h, reduced_boundary h (slope_mem _ _),
    Matrix.zero_mul, trace_zero, single_dotProduct, one_mul] at t
  change loads V _ i = 0
  linarith

lemma reduced_factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    reduced G (signProjection G X) = reduced G X := by
  have f := (sign_proj h).map_id _ ((sign_proj h).map_mem X)
  simp only [reduced, LinearMap.sub_apply, LinearMap.comp_apply, contact_apply, liftLoad, f]

lemma reduced_centered (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X) (e : loads V X = 0) :
    reduced G X = signProjection G (shift G X) := by
  rw [reduced, LinearMap.sub_apply, LinearMap.comp_apply, liftLoad_apply h p,e, mulVec_zero,
    map_zero, sub_zero, contact_apply, (sign_proj h).map_id _ p]

lemma balanced_reduced (h : G.IsSRGWith 99 14 1 2) (p : Balanced G X) : reduced G X = 0 := by
  have s : loads V X = 0 := by
    funext i
    rw [← loads_ones X i i, p.toOpposed.balanced h p.edge_sum, Matrix.zero_apply, Pi.zero_apply]
  rw [reduced_centered h p.toOpposed s]
  ext i j
  by_cases m : j ∈ Diagonal.across G i
  · obtain ⟨a,b,q⟩ := circuit_of_across h m
    have r := shift_symm (G := G) p.symm
    rw [sign_circuit h _ q,r.apply i j,r.apply a b,p.equal q, Matrix.zero_apply]
    ring
  rw [sign_apply, ite_eq_right m, Matrix.zero_apply]

theorem reduced_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (LinearMap.range (reduced G)) + Module.finrank ℚ (balancedSpace G) ≤ 1399 := by
  have a : balancedSpace G ⊔ outputs G ≤ signs G ⊓ LinearMap.ker (reduced G) := by
    apply sup_le
    · exact fun _ (m : Balanced G _) => ⟨m.toOpposed, balanced_reduced h m⟩
    rintro _ ⟨W,q,rfl⟩
    exact ⟨boundary_signs h W,reduced_boundary h q⟩
  have v : LinearMap.range (reduced G) ≤ (signs G).map (reduced G) := by
    rintro _ ⟨X,rfl⟩
    exact ⟨_,(sign_proj h).map_mem X,reduced_factor h X⟩
  have r := restrict_rank (signs G) (reduced G)
  rw [signs_dimension h] at r
  have d := Submodule.finrank_sup_add_finrank_inf_eq (balancedSpace G) (outputs G)
  rw [balanced_outputs h,finrank_bot,add_zero] at d
  have k := Submodule.finrank_mono a
  have l := Submodule.finrank_mono v
  have n := boundary_rank h
  omega

end Conway99.Correspondence
