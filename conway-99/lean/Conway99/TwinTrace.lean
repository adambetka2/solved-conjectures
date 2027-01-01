module

public import Conway99.EdgeProducts
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {P X Y A : Matrix V V ℚ}

lemma twin_factor (P : Matrix V V ℚ) :
    ∃ B, P * B * P = P := by
  let f := P.mulVecLin
  obtain ⟨g,a⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict f)
  obtain ⟨b,t⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' b,Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro v
  change f (b (f v)) = f v
  have x : b (f v) = g (f.rangeRestrict v) := LinearMap.congr_fun t (f.rangeRestrict v)
  rw [x]
  exact congrArg Subtype.val (LinearMap.congr_fun a (f.rangeRestrict v))

theorem twin_inverse (s : P.IsSymm) (y : Y.IsSymm) (c : Y * P = P * Y) (i : Y * Y = Y)
    (k : ∀ v, P *ᵥ v = 0 → Y *ᵥ v = 0) : ∃ T : Matrix V V ℚ, T.IsSymm ∧ P * T = Y := by
  obtain ⟨B,e⟩ := twin_factor P
  let C := Y * B
  have f : C * P = Y := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    have a : P *ᵥ (B *ᵥ (P *ᵥ v) - v) = 0 := by
      rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec,e,sub_self]
    have b := k _ a
    rw [mulVec_sub,sub_eq_zero] at b
    simpa only [C, mulVecLin_apply, ← mulVec_mulVec] using b
  have t := congrArg transpose f
  rw [transpose_mul,s.eq,y.eq] at t
  have h : (C * Y).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,y.eq,← f,Matrix.mul_assoc,t,f]
  refine ⟨_,h,?_⟩
  have r : C * Y * P = Y := by rw [Matrix.mul_assoc,c,← Matrix.mul_assoc,f,i]
  have z := congrArg transpose r
  rwa [transpose_mul,s.eq,h.eq,y.eq] at z

omit [DecidableEq V] in
lemma twin_trace (a : A.IsSymm) (s : X.IsSymm) (y : Y.IsSymm)
    (e : A * X + X * A + X = 0) :
    2 * (X * Y * A).trace + (X * Y).trace = 0 := by
  have b : (X * A * Y).trace = (X * Y * A).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, y.eq, a.eq, s.eq, ← Matrix.mul_assoc,
      trace_mul_cycle]
  have t := congrArg (fun M => (M * Y).trace) e
  rw [Matrix.add_mul,Matrix.add_mul,trace_add,trace_add,Matrix.zero_mul,trace_zero,b,
    Matrix.mul_assoc,trace_mul_comm A] at t
  linarith

omit [DecidableEq V] in
theorem twin_obstruction (a : A.IsSymm) (s : X.IsSymm) (y : Y.IsSymm)
    (e : A * X + X * A + X = 0)
    (z : ∀ i j, (X * Y) i j * A j i = 0) : (X * Y).trace = 0 := by
  have w : (X * Y * A).trace = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => z i j
  simpa only [w,mul_zero,zero_add] using twin_trace a s y e

end Conway99.Correspondence
