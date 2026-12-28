module

public import Conway99.TransferRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

lemma Corners.crossing_eigen (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) (L : Face G) :
    Matrix.of (edge G) * (c.crossing s L * c.response s L) =
      (-4 : ℤ) • (c.crossing s L * c.response s L) := by
  apply smul_right_injective (Matrix V (Fin 2) ℤ) (by decide : (77 : ℤ) ≠ 0)
  dsimp only
  rw [← Matrix.mul_smul,smul_comm (77:ℤ) (-4:ℤ),c.hinge_action h,Matrix.mul_smul,
    c.transfer_eigen h,smul_comm]

lemma Corners.whole_injective (c : Corners G) (h : G.IsSRGWith 99 14 1 2)
    (s : Finset (Face G)) {Z : Matrix V (Fin 2) ℤ}
    (e : Matrix.of (edge G) * Z = (3 : ℤ) • Z) (w : liftThree G * c.spin s * Z = 0) : Z = 0 := by
  have z : center G * Z = 0 := by
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,e,sub_self]
  apply invert_action (odd_nonzero (c.odd_det h s))
  rw [compress,Matrix.add_mul,z,zero_add,Matrix.mul_assoc,on_three h z,Matrix.mul_smul,w,smul_zero]

theorem plane_transfer (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    ∃ (s : Finset (Face G)) (L : Face G) (a b : ℤ) (X : Matrix V (Fin 2) ℤ),
      L ∉ s ∧ Odd a ∧ Even b ∧ |b| < |a| ∧
      Matrix.of (edge G) * X = (3 : ℤ) • X ∧
      Matrix.of (edge G) * (c.hinge s L a b * X) = (-4 : ℤ) • (c.hinge s L a b * X) ∧
      (77 : ℤ) • ((c.directions L)ᵀ * X) = (-a) • quarter ∧
      (∀ R : Matrix (Fin 2) Unit ℤ, X * R = 0 → R = 0) ∧
      (∀ R : Matrix (Fin 2) Unit ℤ, c.hinge s L a b * X * R = 0 → R = 0) ∧
      (∀ Z : Matrix V Unit ℤ, Matrix.of (edge G) * Z = (3 : ℤ) • Z →
        liftThree G * c.hinge s L a b * Z = 0 →
          a • Z = X * quarter * ((c.axis L)ᵀ * Z)) ∧
      (∀ (m n : ℤ) (Z : Matrix V Unit ℤ), m ≠ 0 → Z ≠ 0 →
        Matrix.of (edge G) * Z = (3 : ℤ) • Z →
        liftThree G * c.hinge s L m n * Z = 0 → m*b = n*a) := by
  obtain ⟨s,L,u,k⟩ := c.reversal h
  have a : Odd (c.turn s L) := c.odd_pivot h s L
  have d : Odd (c.volume s) := c.odd_det h s
  have z := c.response_center h s L
  rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero] at z
  refine ⟨s,L,c.turn s L,c.turn s L - c.volume s,c.response s L,u,a,?_,k,z.symm,
    c.crossing_eigen h s L,c.source_pair h s L,fun R => c.source_nonzero h s L,
    fun R => c.crossing_independent h s L,?_,?_⟩
  · rw [Int.odd_iff] at a d
    rw [Int.even_iff]
    omega
  · intro Z e f
    apply c.kernel_plane h _ f
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,e,sub_self]
  intro m n Z hm ne e f
  have v := c.kernel_condition h hm ne (by
    rw [center,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,e,sub_self]) f
  linarith

end Conway99.Transport
