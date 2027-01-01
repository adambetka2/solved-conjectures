module

public import Conway99.PairField

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

structure LocalExchange (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Z : Matrix V V ℤ) : Prop where
  field : EdgeField G Z
  symmetric : (sphere G Z)ᵀ = sphere G Z
  law : Matrix.of (edge G) * sphere G Z + sphere G Z * Matrix.of (edge G) = -sphere G Z

lemma centered_product (h : G.IsSRGWith 99 14 1 2) (z : X * constantMatrix V = 0) :
    (X * Matrix.of (edge G) + X) * Matrix.of (edge G) = (12 : ℤ) • X := by
  rw [Matrix.add_mul,Matrix.mul_assoc,adj_square h,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,z,smul_zero,Matrix.mul_one,add_zero,sub_add_cancel]
  rfl

lemma EdgeField.error_action (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) :
    sphere G Z * Matrix.of (edge G) =
      (12 : ℤ) • Z - pairError G Z * Matrix.of (edge G) := by
  apply eq_sub_iff_add_eq.mpr
  rw [← Matrix.add_mul,pairError,inward,← add_assoc,add_sub_cancel,centered_product h p.2]

lemma EdgeField.error_same (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u) :
    pairError G Z x y = pairError G Z x u := by
  rw [p.error_side h e a b,p.error_side h a e b.symm,add_comm]

lemma EdgeField.error_product (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) : (pairError G Z * Matrix.of (edge G)) x y = pairError G Z x y := by
  obtain ⟨u,a,b⟩ := Diagonal.triangle h e
  rw [edge_side (fun _ _ t => p.error_out t) h e a b,p.error_same h e a b]

lemma LocalExchange.recovery (p : LocalExchange G Z) (h : G.IsSRGWith 99 14 1 2) :
    sphere G Z =
      pairError G Z * Matrix.of (edge G) + (pairError G Z * Matrix.of (edge G))ᵀ -
        (12 : ℤ) • (Z + Zᵀ) := by
  have t := congrArg Matrix.transpose (p.field.error_action h)
  rw [transpose_mul,edge_transpose,p.symmetric,transpose_sub,transpose_smul] at t
  have z := p.law
  rw [t,p.field.error_action h] at z
  rw [← neg_neg (sphere G Z),← z]
  module

lemma LocalExchange.error_sum (p : LocalExchange G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) :
    pairError G Z x y + pairError G Z y x = 12 * (Z x y + Z y x) := by
  have t := congrArg (fun M => M x y) (p.recovery h)
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.smul_apply,
    smul_eq_mul,p.field.error_product h e,p.field.error_product h e.symm] at t
  rw [sphere,remote_edge _ e] at t
  exact sub_eq_zero.mp t.symm

lemma LocalExchange.error_formula (p : LocalExchange G Z) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (a : G.Adj x u) (b : G.Adj y u) :
    pairError G Z x y = 6 * (Z x y + Z y x + Z x u + Z u x - Z y u - Z u y) := by
  have i := p.error_sum h e
  have j := p.error_sum h a
  have k := p.error_sum h b
  rw [← p.field.error_same h e a b] at j
  rw [← p.field.error_same h e.symm b a,← p.field.error_same h a.symm b.symm e] at k
  linarith

end Conway99.Transport

