module

public import Conway99.ReducedMoments
public import Conway99.BalancedSurplus

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)
local notation "U" => reduced G

lemma range_opposed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range U) :
    Opposed G X := by
  obtain ⟨Y,rfl⟩ := p
  exact reduced_signs h Y

lemma reduced_floor (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range U) :
    0 ≤ 7 * (X * X).trace + (X * U X).trace := by
  have t := range_opposed h p
  have s := reduced_signs h X
  have n := symmetric_trace (s.symm.add (t.symm.smul (7 : ℚ)))
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul] at n
  rw [trace_mul_comm (U X) X, reduced_adjoint h t s] at n
  linarith only [n,reduced_energy h p]

lemma reduced_cubic_energy (h : G.IsSRGWith 99 14 1 2) (p : X ∈ LinearMap.range U) :
    390 * (X * U X).trace + 48 * (X * U (U X)).trace - 8 * (X * U (U (U X))).trace ≤
      2366 * (X * X).trace := by
  have q : U X ∈ LinearMap.range U := ⟨_,rfl⟩
  have t := range_opposed h p
  have s := reduced_floor h ((LinearMap.range U).sub_mem
    ((LinearMap.range U).smul_mem (2 : ℚ) q) ((LinearMap.range U).smul_mem (13 : ℚ) p))
  simp only [map_sub,map_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul] at s
  rw [trace_mul_comm (U X) X, reduced_adjoint h t (reduced_signs h X),
    reduced_adjoint h t (reduced_signs h (U X))] at s
  linarith only [s]

lemma reduced_range_trace (h : G.IsSRGWith 99 14 1 2) (L : Module.End ℚ (Matrix V V ℚ))
    (c : ℚ) (t : ∀ X ∈ LinearMap.range U, (X * U (L X)).trace ≤ c * (X * X).trace) :
    tr (U ∘ₗ L) ≤ c * Module.finrank ℚ (LinearMap.range U) := by
  let R := LinearMap.range U
  let B : LinearMap.BilinForm ℚ R := (pairing R).comp R.subtype
  have s : LinearMap.IsSymm B := ⟨fun X Y => trace_mul_comm X.val Y.val⟩
  have p (v : R) (n : v ≠ 0) : 0 < B v v := by
    have q := range_opposed h v.property
    change 0 < (v.val * v.val).trace
    refine lt_of_le_of_ne (symmetric_trace q.symm) fun g => n ?_
    apply Subtype.ext
    apply eq_zero_of_trace_squares
    rw [q.symm.eq]
    exact g.symm
  have d : U ∘ₗ L = R.subtype ∘ₗ (reduced G).rangeRestrict ∘ₗ L := rfl
  rw [d,LinearMap.trace_comp_comm']
  exact trace_bound B s p _ c fun v => t v.val v.property

lemma cubic_trace_bound (h : G.IsSRGWith 99 14 1 2) :
    390 * tr U + 48 * tr (U ∘ₗ U) - 8 * tr (U ∘ₗ U ∘ₗ U) ≤
      2366 * Module.finrank ℚ (LinearMap.range U) := by
  let L : Module.End ℚ (Matrix V V ℚ) :=
    (390 : ℚ) • LinearMap.id + (48 : ℚ) • U - (8 : ℚ) • (U ∘ₗ U)
  have f (X : Matrix V V ℚ) (p : X ∈ LinearMap.range U) :
      (X * U (L X)).trace ≤ 2366 * (X * X).trace := by
    simp only [L,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_sub,map_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      trace_sub,trace_add,trace_smul,smul_eq_mul]
    exact reduced_cubic_energy h p
  have d := reduced_range_trace h L 2366 f
  simpa only [L,LinearMap.comp_sub,LinearMap.comp_add,LinearMap.comp_smul,LinearMap.comp_id,
    map_sub,map_add,map_smul,smul_eq_mul] using d

theorem cubic_rank (h : G.IsSRGWith 99 14 1 2) :
    505 ≤ Module.finrank ℚ (LinearMap.range U) := by
  have t := cubic_trace_bound h
  rw [reduced_first h] at t
  by_contra! e
  have v : (Module.finrank ℚ (LinearMap.range U) : ℚ) ≤ 504 := by
    exact_mod_cast Nat.le_of_lt_succ e
  linarith only [reduced_trace h,reduced_cube h,t,v]

theorem cubic_silent (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (balancedSpace G) ≤ 881 + Module.finrank ℚ (silent G) := by
  have p := balanced_partition h
  have t := cubic_rank h
  have b := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at b
  unfold silent
  unfold outputs at p
  omega

theorem balanced_cubic_bound (h : G.IsSRGWith 99 14 1 2) :
    43 ≤ Module.finrank ℚ (balancedSpace G) ∧ Module.finrank ℚ (balancedSpace G) ≤ 893 := by
  have t := cubic_silent h
  have p := surplus_lower h
  have k := surplus_kernel h
  have q := boundary_kernel h
  unfold silent at p t
  omega

theorem square_cubic_bound (h : G.IsSRGWith 99 14 1 2) :
    286 ≤ Module.finrank ℚ (squareSpace G) ∧ Module.finrank ℚ (squareSpace G) ≤ 1124 := by
  have t := cubic_silent h
  have p := square_lower h
  have k := surplus_kernel h
  have m := dimension_sum h
  omega

end Conway99.Correspondence
