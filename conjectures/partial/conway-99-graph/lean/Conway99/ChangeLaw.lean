module

public import Conway99.SquareEnergy
public import Conway99.ParallelSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ}

def constantMatrix (V : Type*) : Matrix V V ℤ := Matrix.of fun _ _ => 1

def loadAt (P : V → V → ℤ) (x : V) := ∑ y, P x y

lemma adj_square (h : G.IsSRGWith 99 14 1 2) :
    Matrix.of (edge G) * Matrix.of (edge G) =
      (12 : ℕ) • (1 : Matrix V V ℤ) + (2 : ℕ) • constantMatrix V - Matrix.of (edge G) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.one_apply,constantMatrix]
  rw [sum_congr rfl fun k _ => by rw [Rigidity.symm (G := G) i k],pair h]
  split <;> norm_num

omit [DecidableEq V] in
lemma change_matrix (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (P : V → V → ℤ) :
    Matrix.of (change G P) = Matrix.of (edge G) * Matrix.of P -
      Matrix.of P * Matrix.of (edge G) := by
  ext i j
  simp [change,Matrix.mul_apply,sum_sub_distrib]

lemma TriangleWeights.column (t : TriangleWeights G P) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ y, P y x = loadAt P x := by
  have a := t.balanced h x
  simp only [signedPart,sum_sub_distrib] at a
  exact (sub_eq_zero.mp a).symm

lemma TriangleWeights.uniform (t : TriangleWeights G P) (h : G.IsSRGWith 99 14 1 2)
    {d : ℤ} (p : ∀ i, loadAt P i = d) :
    constantMatrix V * Matrix.of P = Matrix.of P * constantMatrix V := by
  ext i j
  simp only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,one_mul,mul_one,t.column h]
  exact (p j).trans (p i).symm

lemma TriangleWeights.exchange (t : TriangleWeights G P) (h : G.IsSRGWith 99 14 1 2)
    {d : ℤ} (p : ∀ i, loadAt P i = d) : ExchangeLaw G (change G P) := by
  let A := Matrix.of (edge G)
  let B := Matrix.of P
  have e : A * Matrix.of (change G P) + Matrix.of (change G P) * A =
      -Matrix.of (change G P) := by
    rw [change_matrix]
    change A * (A * B - B * A) + (A * B - B * A) * A = -(A * B - B * A)
    rw [mul_sub,sub_mul,← mul_assoc,← mul_assoc A B, mul_assoc B A,
      show A * A = _ from adj_square h]
    simp only [sub_mul,add_mul,mul_sub,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
      B,A,t.uniform h p]
    abel
  intro i j
  simpa only [A,Matrix.add_apply,Matrix.neg_apply,Matrix.mul_apply,Matrix.of_apply]
    using congrArg (fun M => M i j) e

omit [Fintype V] [DecidableEq V] in
lemma CycleOrientation.cyclic (t : CycleOrientation G P) : cyclicEdges G (Matrix.of P) :=
  ⟨t.binary,t.orientation,fun _ _ _ a b c => t.cycle a b c⟩

omit [Fintype V] [DecidableEq V] in
lemma CycleOrientation.weights (t : CycleOrientation G P) : TriangleWeights G P :=
  ⟨fun {_ _} e => by by_contra q; exact e (edge_arc t.cyclic q),t.cycle⟩

omit [DecidableEq V] in
lemma CycleOrientation.sym (t : CycleOrientation G P) (x y : V) :
    change G P x y = 1 * change G P y x := by
  rw [one_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Rigidity.symm (G := G) y z, Rigidity.symm (G := G) z x,
    ← t.orientation x z,← t.orientation z y]
  ring

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Selection.weights (t : Selection G P) : TriangleWeights G P := ⟨t.support,t.triangle⟩

omit [DecidableEq V] in
lemma Selection.skew (t : Selection G P) (x y : V) :
    change G P x y = (-1) * change G P y x := by
  rw [change,change,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Rigidity.symm (G := G) y z, Rigidity.symm (G := G) z x,t.symmetric y z,t.symmetric z x]
  ring

theorem signed_bound (h : G.IsSRGWith 99 14 1 2) : SignedBound G := by
  intro P t
  refine exchange_energy h (t.weights.exchange h (directed h t.cyclic).out) t.sym
    (by norm_num) (t.weights.diagonal h) (fun _ _ e => t.weights.edge_zero e) ?_
  intro n
  have a := square_defects h t.cyclic ∅ fun x _ u y v p q r s k l =>
    parallel_of_zero h t.weights n ⟨p,q,r,s,k,l⟩
  simp at a

end Conway99.Transport
