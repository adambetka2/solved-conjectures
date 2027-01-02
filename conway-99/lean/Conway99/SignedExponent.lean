module

public import Conway99.SignedGradient

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {n d : ℕ} {R : Type*} [CommRing R] {X : Matrix V V R} {z : V → R} {c b : R} {i j : V}

local notation "A" => G.adjMatrix R
local notation "J" => Matrix.of (fun _ _ : V => (1 : R))

lemma signed_lift_commute (h : G.IsSRGWith n d 1 2)
    (u : ∀ i, ((d : R) - 1) * z i + (A *ᵥ z) i = c)
    (t : (6 : R) • faceLift G z = (6 * b) • A + (8 * b) • (J - 1 - A)) :
    (6 : R) • faceFar G z = 0 := by
  have v : faceFar G (faceOperator G d z) = faceFar G z := by
    apply face_far_congr
    ext x y
    simp only [faceOperator,faceDiff,of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination u y - u x
  have w : A * J = J * A := by
    ext x y
    simp [_root_.SimpleGraph.adjMatrix_mul_apply,_root_.SimpleGraph.mul_adjMatrix_apply,
      h.regular x,h.regular y]
  rw [← v,← face_lift_commute h,smul_sub,← Matrix.mul_smul,← Matrix.smul_mul,t]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,w,sub_self]

lemma signed_lift_entry (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0)
    (u : ∀ i, ((d : R) - 1) * z i + (A *ᵥ z) i = c) (r : i ≠ j) :
    2 * faceLift G z i j + (2 * ((d : R) - 2) + A i j - 1) * (z i + z j) - 2 * c =
      (4 * (d : R) - 7) * X i j := by
  have t := signed_gradient_square h k e a
  rw [signed_gradient_difference h] at t
  have v := congrArg (fun M : Matrix V V R => M i j) t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    Matrix.diagonal_apply_ne _ r, faceShift, Matrix.mul_diagonal, Matrix.diagonal_mul,
    face_lift_value] at v
  rw [face_lift_off G z r]
  linear_combination v + u i + u j

lemma signed_lift_scaled (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) (q : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    (s : ∀ ⦃i u j v⦄, circuit G i u j v → X i j = -X u v)
    (u : ∀ i, ((d : R) - 1) * z i + (A *ᵥ z) i = c)
    (w : ∀ i, 2 * ((d : R) - 2) * z i = b) :
    (6 : R) • faceLift G z = (6 * (c - b)) • A + (8 * (c - b)) • (J - 1 - A) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, of_apply]
  by_cases r : i = j
  · subst j
    simp [(face_lift_entries h z).diag]
  have t := signed_lift_entry h k e a u r
  rw [Matrix.one_apply_ne r]
  by_cases p : G.Adj i j
  · have ac : A i j = 1 := by simp [p]
    rw [ac, q p] at t
    rw [ac]
    linear_combination 3 * t - 3 * w i - 3 * w j
  have ac : A i j = 0 := by simp [p]
  have size : (common G i j).card = 2 := (card_common _ _).trans (h.of_not_adj r p)
  obtain ⟨y, v, nv, m⟩ := card_eq_two.mp size
  have xy : y ∈ common G i j := by rw [m]; simp
  have xv : v ∈ common G i j := by rw [m]; simp
  obtain ⟨iy, jy⟩ := mem_common.mp xy
  obtain ⟨iv, jv⟩ := mem_common.mp xv
  have g : circuit G i y j v := ⟨r, nv, iy, jy.symm, jv, iv.symm⟩
  have ag : A y v = 0 := by simp [(face_square_set h g.rot).1]
  have l := signed_lift_entry h k e a u nv
  rw [ag, ← (face_lift_entries h z).paired g] at l
  rw [ac, s g] at t
  rw [ac]
  have f : faceLift G z i j = z i + z j + (z y + z v) := by
    rw [face_lift_off G z r, m, sum_pair nv]
  rw [f] at t l ⊢
  linear_combination 2 * t + 2 * l - 2 * w i - 2 * w j - 2 * w y - 2 * w v

theorem signed_exponent (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    (s : ∀ ⦃i u j v⦄, circuit G i u j v → X i j = -X u v) :
    (6 * (4 * (d : R) - 7)) • X = 0 := by
  have g : (6 : R) • faceFar G z = 0 := by
    ext x y
    have u := fun i => signed_gradient_constant h k e i x
    have w := fun i => signed_gradient_potential h k e a b i x
    have t := signed_lift_commute h u (signed_lift_scaled h k e a b s u w)
    exact congrArg (fun M : Matrix V V R => M x y) t
  rw [← smul_smul, ← signed_gradient_square h k e a, smul_sub,
    ← Matrix.mul_smul, ← Matrix.smul_mul, g, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end Conway99.Correspondence
