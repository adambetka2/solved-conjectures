module

public import Conway99.JaegerAlgebra

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "F" => (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ)

def orderedCoefficients (B : Module.End ℚ (Matrix V V ℚ)) : Matrix (V × V) (V × V) ℚ :=
  Matrix.of fun p q => B (Matrix.single q.1 q.2 1) p.1 p.2

def squareWord (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  let L := LinearMap.mulLeft ℚ (G.adjMatrix ℚ)
  let R := LinearMap.mulRight ℚ (G.adjMatrix ℚ)
  let E := jaegerSchur (G.adjMatrix ℚ)
  let P := jaegerSchur (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ)
  P * (L * (E * (R * P)))

def squareReverse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  let L := LinearMap.mulLeft ℚ (G.adjMatrix ℚ)
  let R := LinearMap.mulRight ℚ (G.adjMatrix ℚ)
  let E := jaegerSchur (G.adjMatrix ℚ)
  let P := jaegerSchur (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ)
  P * (R * (E * (L * P)))

def squareOpposite (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun X := Matrix.of fun i j => if j ∈ across G i then
    ∑ u ∈ common G i j, ∑ v ∈ common G i j, if u = v then 0 else X u v
    else 0
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, ite_zero_add, sum_add_distrib]
    split <;> simp
  map_smul' c X := by
    ext i j
    have t (u v : V) : (if u = v then 0 else c * X u v) =
        c * (if u = v then 0 else X u v) := by split <;> simp
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, t, ← mul_sum]
    split <;> simp

local notation "C" => squareOpposite G

private lemma word_entry (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j u v : V) :
    orderedCoefficients (squareWord G) (i,j) (u,v) =
      (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) i j * G.adjMatrix ℚ i u * G.adjMatrix ℚ u j *
      G.adjMatrix ℚ v j * (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) u v := by
  change (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) i j *
    (G.adjMatrix ℚ * Matrix.hadamard (G.adjMatrix ℚ)
      (Matrix.hadamard (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) (Matrix.single u v 1) * G.adjMatrix ℚ)) i j = _
  simp only [Matrix.mul_apply, Matrix.hadamard_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul,
    zero_mul, mul_zero, mul_one, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

private lemma reverse_entry (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j u v : V) :
    orderedCoefficients (squareReverse G) (i,j) (u,v) =
      (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) i j * G.adjMatrix ℚ i u *
      G.adjMatrix ℚ i v * G.adjMatrix ℚ v j * (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) u v := by
  change (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) i j *
    (Matrix.hadamard (G.adjMatrix ℚ)
      (G.adjMatrix ℚ * Matrix.hadamard (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ)
        (Matrix.single u v 1)) * G.adjMatrix ℚ) i j = _
  simp only [Matrix.mul_apply, Matrix.hadamard_apply, Matrix.single_apply, ite_and, mul_ite, ite_mul,
    zero_mul, mul_zero, mul_one, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

theorem square_words (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    squareWord G ∈ jaegerAlgebra G ∧ squareReverse G ∈ jaegerAlgebra G ∧
    orderedCoefficients (squareReverse G) = (orderedCoefficients (squareWord G))ᵀ := by
  have l : LinearMap.mulLeft ℚ (G.adjMatrix ℚ) ∈ jaegerAlgebra G := by
    unfold jaegerAlgebra jaegerOver
    exact Algebra.subset_adjoin (by simp)
  have r : LinearMap.mulRight ℚ (G.adjMatrix ℚ) ∈ jaegerAlgebra G := by
    unfold jaegerAlgebra jaegerOver
    exact Algebra.subset_adjoin (by simp)
  have e : jaegerSchur (G.adjMatrix ℚ) ∈ jaegerAlgebra G := by
    unfold jaegerAlgebra jaegerOver
    exact Algebra.subset_adjoin (by simp)
  have p : jaegerSchur (TriangleForest.onesMatrix V - 1 - G.adjMatrix ℚ) ∈ jaegerAlgebra G := by
    unfold jaegerAlgebra jaegerOver
    exact Algebra.subset_adjoin (by simp [TriangleForest.onesMatrix])
  refine ⟨mul_mem p (mul_mem l (mul_mem e (mul_mem r p))),
    mul_mem p (mul_mem r (mul_mem e (mul_mem l p))),?_⟩
  ext ⟨i,j⟩ ⟨u,v⟩
  rw [Matrix.transpose_apply, reverse_entry, word_entry]
  simp only [_root_.SimpleGraph.adjMatrix_apply, G.adj_comm u i, G.adj_comm j v]
  ring

theorem square_opposite_value (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ)
    (q : circuit G i u j v) : C X i j = X u v + X v u := by
  change (if j ∈ across G i then
    ∑ a ∈ common G i j, ∑ b ∈ common G i j, if a = b then 0 else X a b else 0) = _
  rw [ite_eq_left (mem_across.mpr ⟨q.1,q.missing h⟩),q.parents h]
  simp only [sum_pair q.2.1, q.2.1, q.2.1.symm, ↓reduceIte, zero_add, add_zero]

private lemma square_opposite_off (X : Matrix V V ℚ) (m : j ∉ across G i) : C X i j = 0 := by
  change (if j ∈ across G i then
    ∑ a ∈ common G i j, ∑ b ∈ common G i j, if a = b then 0 else X a b else 0) = _
  rw [ite_eq_right m]

theorem square_opposite_entry (h : G.IsSRGWith 99 14 1 2) (i j u v : V) :
    orderedCoefficients C (i,j) (u,v) = if circuit G i u j v then 1 else 0 := by
  rw [orderedCoefficients, Matrix.of_apply]
  by_cases q : circuit G i u j v
  · rw [ite_eq_left q, square_opposite_value h _ q]
    simp [q.2.1]
  rw [ite_eq_right q]
  by_cases m : j ∈ across G i
  · obtain ⟨a,b,t⟩ := circuit_of_across h m
    have e : ¬ (u = a ∧ v = b) := by rintro ⟨rfl,rfl⟩; exact q t
    have r : ¬ (u = b ∧ v = a) := by rintro ⟨rfl,rfl⟩; exact q t.rev
    rw [square_opposite_value h _ t, Matrix.single_apply_of_ne _ _ _ _ _ e,
      Matrix.single_apply_of_ne _ _ _ _ _ r, zero_add]
  exact square_opposite_off _ m

theorem square_schur_product (h : G.IsSRGWith 99 14 1 2) :
    orderedCoefficients C = Matrix.hadamard (orderedCoefficients (squareWord G))
      (orderedCoefficients (squareReverse G)) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  rw [square_opposite_entry h,Matrix.hadamard_apply, word_entry, reverse_entry]
  by_cases q : circuit G i u j v
  · have a : F i j = 1 := by simp [TriangleForest.onesMatrix,q.1,q.missing h]
    have b : F u v = 1 := by simp [TriangleForest.onesMatrix,q.2.1,q.rot.missing h]
    simp [q,a,b,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1.symm,q.2.2.2.2.2.symm]
  rw [ite_eq_right q]
  symm
  by_contra n
  simp only [mul_eq_zero,not_or] at n
  have far {x y : V} (t : F x y ≠ 0) : x ≠ y := by
    rintro rfl
    simp [TriangleForest.onesMatrix] at t
  have near {x y : V} (t : A x y ≠ 0) : G.Adj x y := by
    by_contra r
    simp [r] at t
  obtain ⟨⟨⟨⟨⟨f,a⟩,b⟩,c⟩,g⟩,⟨⟨⟨-,d⟩,-⟩,-⟩⟩ := n
  exact q ⟨far f,far g,near a,near b,(near c).symm,(near d).symm⟩

theorem square_schur_projection (h : G.IsSRGWith 99 14 1 2) :
    (8 : ℚ) • signProjection G = (C ∘ₗ C) - (2 : ℚ) • C := by
  ext X i j
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases m : j ∈ across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h m
    rw [sign_circuit h _ q, square_opposite_value h _ q, square_opposite_value h _ q.rot,
      square_opposite_value h _ q.rev.rot, square_opposite_value h _ q]
    ring
  rw [sign_apply, ite_eq_right m, square_opposite_off _ m, square_opposite_off _ m]
  ring

theorem square_schur_transpose (h : G.IsSRGWith 99 14 1 2) :
    orderedCoefficients C = Matrix.hadamard (orderedCoefficients (squareWord G))
      (orderedCoefficients (squareWord G))ᵀ := by
  rw [square_schur_product h,(square_words G).2.2]

theorem square_schur_closure (h : G.IsSRGWith 99 14 1 2) :
    C ∉ jaegerAlgebra G ∧ signProjection G ∈ Algebra.adjoin ℚ {C} ∧
      exchangeDiagonals G ∈ Algebra.adjoin ℚ {C} := by
  have t (S : Subalgebra ℚ (Module.End ℚ (Matrix V V ℚ))) (m : C ∈ S) :
      signProjection G ∈ S := by
    have a : (8 : ℚ) • signProjection G ∈ S := by
      rw [square_schur_projection h]
      exact S.sub_mem (S.mul_mem m m) (S.toSubmodule.smul_mem _ m)
    have b := S.toSubmodule.smul_mem (8 : ℚ)⁻¹ a
    rwa [inv_smul_smul₀ (by norm_num : (8 : ℚ) ≠ 0)] at b
  have p := t (Algebra.adjoin ℚ {C}) (Algebra.subset_adjoin (Set.mem_singleton C))
  refine ⟨fun m => sign_not_jaeger h (t _ m),p,?_⟩
  exact (Algebra.adjoin ℚ {C}).sub_mem (Algebra.adjoin ℚ {C}).one_mem
    ((Algebra.adjoin ℚ {C}).toSubmodule.smul_mem _ p)

end Conway99.Correspondence
