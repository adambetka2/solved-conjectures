module

public import FiniteGLR.KernelStatement

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Physics Gromov.Targets CliffordAlgebra Module

namespace FiniteGLR

variable {n : ℕ}

def leftModule (n : ℕ) : SpinModule Unit n (Cl n) where
  act := Representation.trivial ℝ Unit (Cl n)
  grading := involute.toLinearMap
  c := fun a => LinearMap.mulLeft ℝ (generator a)
  grade_sq := fun x => involute_involute x
  neg_sq := fun i x => by
    change generator i * (generator i * x) = -x
    rw [← mul_assoc, generator_square, neg_one_mul]
  skew := fun i j hij x => by
    change generator i * (generator j * x) = -(generator j * (generator i * x))
    rw [← mul_assoc, generator_skew hij, neg_mul, mul_assoc]
  odd := fun i x => by
    change involute (generator i * x) = -(generator i * involute x)
    rw [map_mul, involute_generator, neg_mul]
  act_grade := fun _ _ => rfl
  act_cliff := fun _ _ _ => rfl

theorem vector_expand (x : R n) : x = ∑ i, x i • eVec i := by
  funext j
  simp [Finset.sum_apply, eVec, Pi.single_apply]

theorem cliff_expand (x : R n) : cliff x = ∑ i, x i • generator i := by
  exact (congrArg cliff (vector_expand x)).trans (by simp [generator])

theorem left_span :
    Submodule.span ℝ ((fun T : End ℝ (Cl n) => T 1) '' {t | t ∈ (leftModule n).orbit}) = ⊤ := by
  let A := leftModule n
  let s := (fun T : End ℝ (Cl n) => T 1) '' {t | t ∈ A.orbit}
  let U := Submodule.span ℝ s
  have one : (1 : Cl n) ∈ U := Submodule.subset_span ⟨1,A.orbit_one,rfl⟩
  have mul (i : Fin n) (x : Cl n) (hx : x ∈ U) : generator i * x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,ht,rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨A.c i * t, ?_, rfl⟩
      change A.c i * t ∈ A.orbit
      rw [← (A.orbit_cliff i).1]
      exact Multiset.mem_map.mpr ⟨t,ht,rfl⟩
    | zero => rw [mul_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact U.add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact U.smul_mem a hx
  apply eq_top_iff.mpr
  intro x htop
  clear htop
  change x ∈ U
  induction x using CliffordAlgebra.left_induction (negativeSquares n) with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact U.smul_mem _ one
  | add x y hx hy => exact U.add_mem hx hy
  | ι_mul x v hx =>
    change cliff v * x ∈ U
    rw [cliff_expand, Finset.sum_mul]
    exact U.sum_mem fun i _ => by rw [smul_mul_assoc]; exact U.smul_mem _ (mul i _ hx)

scoped instance finiteCl : FiniteDimensional ℝ (Cl n) where
  fg_top := by
    rw [← left_span]
    exact Submodule.fg_span (((leftModule n).orbit.finite_toSet).image _)

@[instance_reducible] def spinInner (n : ℕ) : InnerProductSpace.Core ℝ (Cl n) :=
  orbitMetric (leftModule n).orbit_one

scoped instance normCl : NormedAddCommGroup (Cl n) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Cl n) _ _ _ (spinInner n)

scoped instance innerCl : InnerProductSpace ℝ (Cl n) :=
  InnerProductSpace.ofCore (spinInner n).toCore

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem generator_isometry (i : Fin n) (x y : Cl n) :
    ⟪generator i * x, generator i * y⟫ = ⟪x, y⟫ :=
  orbitForm_invariant ((leftModule n).orbit_cliff i) x y

theorem generator_adj (i : Fin n) (x y : Cl n) :
    ⟪generator i * x, y⟫ = -⟪x, generator i * y⟫ := by
  have h := generator_isometry i x (generator i * y)
  rw [← mul_assoc, generator_square, neg_one_mul, inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

theorem cliff_adj (v : R n) (x y : Cl n) : ⟪cliff v * x, y⟫ = -⟪x, cliff v * y⟫ := by
  simp only [cliff_expand, Finset.sum_mul, smul_mul_assoc, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, generator_adj, mul_neg, Finset.sum_neg_distrib]

theorem spin_adj (a x y : Cl n) : ⟪a * x, y⟫ = ⟪x, star a * y⟫ := by
  induction a using CliffordAlgebra.induction generalizing x y with
  | algebraMap r =>
    rw [CliffordAlgebra.star_algebraMap, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, real_inner_smul_left, real_inner_smul_right]
  | ι v =>
    rw [CliffordAlgebra.star_ι, neg_mul, inner_neg_right]
    exact cliff_adj _ _ _
  | mul a b ha hb => rw [star_mul, mul_assoc, ha, hb, mul_assoc]
  | add a b ha hb => rw [star_add, add_mul, add_mul, inner_add_left, inner_add_right, ha, hb]

theorem spin_isometry (s : spinGroup (negativeSquares n)) (x : Cl n) :
    ‖(s : Cl n) * x‖ = ‖x‖ := by
  have h := spin_adj (s : Cl n) x ((s : Cl n) * x)
  rw [← mul_assoc, spinGroup.star_mul_self_of_mem s.property, one_mul, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end FiniteGLR
end
