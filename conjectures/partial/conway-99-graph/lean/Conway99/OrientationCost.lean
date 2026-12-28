module

public import Conway99.ExtensionEnergy

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

variable {P : V → V → ℤ}

lemma CycleOrientation.field (p : CycleOrientation G P) (h : G.IsSRGWith 99 14 1 2) :
    CyclicField G (Matrix.of (signedPart P)) := by
  have t := p.weights
  have e : EdgeField G (Matrix.of (signedPart P)) :=
    ⟨fun _ _ n => t.off n,by
      ext i j
      simp only [Matrix.mul_apply,constantMatrix,Matrix.of_apply,mul_one,t.balanced h,
        Matrix.zero_apply]⟩
  refine ⟨e,?_,?_⟩
  · ext i j
    simp [signedPart]
  ext i j
  by_cases a : G.Adj i j
  · obtain ⟨u,b,d⟩ := Diagonal.triangle h a
    rw [e.error_side h a b d,Matrix.of_apply,Matrix.of_apply,add_comm]
    exact t.turn_sign a b d
  exact e.error_out a

omit [Fintype V] [DecidableEq V] in
lemma CycleOrientation.sign_square (p : CycleOrientation G P) (i j : V) :
    signedPart P i j ^ 2 = edge G i j := by
  have a := p.orientation i j
  by_cases q : G.Adj i j
  · rw [edge,ite_eq_left q] at a ⊢
    unfold signedPart
    have e := p.binary i j
    have t : P i j - P j i = -1 ∨ P i j - P j i = 1 := by omega
    exact (sq_eq_one_iff).mpr t.symm
  rw [p.weights.off q,edge,ite_eq_right q]
  norm_num

omit [DecidableEq V] in
lemma CycleOrientation.size (p : CycleOrientation G P) (h : G.IsSRGWith 99 14 1 2) :
    totalEnergy (signedPart P) = 1386 := by
  simp only [totalEnergy,energy,p.sign_square,degree h,sum_const,card_univ,h.card]
  norm_num

theorem orientation_cost (h : G.IsSRGWith 99 14 1 2) (p : CycleOrientation G P) :
    let W := Matrix.of (signedPart P)
    Matrix.of (edge G) * completion G W = completion G W * Matrix.of (edge G) ∧
    16632 < totalEnergy (remote G (completion G W)) := by
  have z : Matrix.of (signedPart P) ≠ 0 := by
    intro e
    have d : totalEnergy (Matrix.of (signedPart P)) = 1386 := p.size h
    rw [e] at d
    simp [totalEnergy,energy] at d
  have d := extension_energy h (p.field h) z
  exact ⟨d.1,by
    have e := d.2
    rw [show totalEnergy (Matrix.of (signedPart P)) = 1386 from p.size h] at e
    exact e⟩

end Conway99.Transport

