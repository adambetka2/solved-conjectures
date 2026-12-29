module

public import CliffordTorus.MovingDirection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov Gromov.Curved Gromov.Curved.Conormal Matrix MvPolynomial Finset

abbrev Slot := Sym2 Axis
abbrev Normal := Option Axis

variable {R K κ : Type} [CommRing R] [Field K] [Fintype κ]

private def pair (p : R →+* K) (b : Slot → K) (v : Slot → R) : K :=
  ∑ r, p (v r) * b r

private theorem pair_sum {α : Type} [Fintype α] (p : R →+* K) (b : Slot → K)
    (v : α → Slot → R) :
    pair p b (∑ i, v i) = ∑ i, pair p b (v i) := by
  simp only [pair, Finset.sum_apply, map_sum, sum_mul]
  rw [sum_comm]

private theorem pair_smul (p : R →+* K) (b : Slot → K) (a : R) (v : Slot → R) :
    pair p b (a • v) = p a * pair p b v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, mul_sum]

private theorem pair_unit (p : R →+* K) (b : Slot → K) (r : Slot) :
    pair p b (unitRows R r) = b r := by
  simp [pair,unitRows,Pi.single_apply,ite_mul]

variable {ν : Type} [Fintype ν]

private def rows (U : κ → Axis → R) (H : κ → Axis → Axis → R)
    (c : ν → κ → R) (d : Axis → κ → R) :
    Matrix (Axis ⊕ ν) Slot (MvPolynomial Axis R) :=
  Matrix.of fun r s =>
    C ((∑ k, Sum.elim (fun _ => 0) c r k • Stack.zeroth H Sym2.mk (unitRows R) k) s) +
    ∑ i, X i * C ((∑ k, Sum.elim d (fun _ => 0) r k • flux U Sym2.mk (unitRows R) k i) s)

theorem kernel_rows (U : κ → Axis → R) (H : κ → Axis → Axis → R)
    (c : ν → κ → R) (d : Axis → κ → R)
    (hc : ∀ l j, ∑ k, c l k * U k j = 0)
    (q : MvPolynomial Axis R →+* K)
    (hm : ∀ a b : Slot → κ → R, (∀ l j, ∑ k, a l k * U k j = 0) →
      q (minor U H Sym2.mk a b) = 0) :
    ∃ b : Slot → K, b ≠ 0 ∧
      (∀ j, ∑ i, q (X i) * (∑ l, q (C (∑ k, d j k * U k l)) * b s(i,l)) = 0) ∧
      (∀ r, ∑ i, ∑ j, q (C (∑ k, c r k * H k i j)) * b s(i,j) = 0) := by
  have ht : SingularTests (rows U H c d) q := by
    intro f
    apply hm (fun l => Sum.elim (fun _ => 0) c (f l)) (fun l => Sum.elim d (fun _ => 0) (f l))
    intro l j
    cases f l <;> simp [hc]
  obtain ⟨b,hb,hne⟩ := ht.kernel
  let p := q.comp (C : R →+* MvPolynomial Axis R)
  refine ⟨b,hne,?_,?_⟩
  · intro j
    have hh := congrFun hb (.inl j)
    simp only [mulVec, dotProduct, Matrix.map_apply, rows, Matrix.of_apply, Sum.elim_inl,
      zero_smul, sum_const_zero, Pi.zero_apply, map_zero, zero_add, map_sum, map_mul, sum_mul] at hh
    rw [sum_comm] at hh
    simp only [mul_assoc, ← mul_sum] at hh
    change ∑ i, q (X i) * pair p b (∑ k, d j k • flux U Sym2.mk (unitRows R) k i) = 0 at hh
    conv_lhs at hh =>
      arg 2
      ext i
      rhs
      simp only [pair_sum, pair_smul, flux, pair_unit, mul_sum, ← mul_assoc]
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun i _ => congrArg (q (X i) * ·) ?_
    rw [sum_comm (f := fun k l => p (d j k) * p (U k l) * b s(i,l))]
    simp only [p, RingHom.comp_apply, map_sum, map_mul, sum_mul]
  · intro r
    have hh := congrFun hb (.inr r)
    simp only [mulVec, dotProduct, Matrix.map_apply, rows, Matrix.of_apply, Sum.elim_inr,
      zero_smul, sum_const_zero, Pi.zero_apply, map_zero, mul_zero, add_zero] at hh
    change pair p b (∑ k, c r k • Stack.zeroth H Sym2.mk (unitRows R) k) = 0 at hh
    simp only [pair_sum, pair_smul, Stack.zeroth, pair_unit, mul_sum, ← mul_assoc] at hh
    rw [sum_comm] at hh
    refine Eq.trans ?_ hh
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (f := fun k j => p (c r k) * p (H k i j) * b s(i,j))]
    simp only [p, RingHom.comp_apply, map_sum, map_mul, sum_mul]

theorem Separated.no_matrix [CharZero K] {v ξ : Axis → K}
    (h : Separated v ξ) (hξ : ξ ≠ 0)
    (b : Slot → K) (hd : ∀ i, b (Sym2.mk i i) = 0)
    (hg : ∀ j, ∑ i, ξ i * b (Sym2.mk i j) = 0)
    (hn : ∑ i, ∑ j, v i * v j * b (Sym2.mk i j) = 0) :
    b = 0 := by
  let e : Axis → K := ![b (Sym2.mk 1 2),b (Sym2.mk 0 2),b (Sym2.mk 0 1)]
  have e10 : b (Sym2.mk 1 0) = b (Sym2.mk 0 1) := congrArg b Sym2.eq_swap
  have e20 : b (Sym2.mk 2 0) = b (Sym2.mk 0 2) := congrArg b Sym2.eq_swap
  have e21 : b (Sym2.mk 2 1) = b (Sym2.mk 1 2) := congrArg b Sym2.eq_swap
  have g0 := hg 0
  have g1 := hg 1
  have g2 := hg 2
  simp only [Fin.sum_univ_three, hd, e10, e20, e21, mul_zero, add_zero, zero_add] at g0 g1 g2 hn
  have he : e = 0 := by
    apply h.no_symbol hξ
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [e] at hij ⊢ <;>
        first | assumption | rwa [add_comm]
    · intro i j k hij hjk hik
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [e] at hij hjk hik ⊢ <;>
        linear_combination (norm := ring) hn / 2
  have b12 : b (Sym2.mk 1 2) = 0 := congrFun he 0
  have b02 : b (Sym2.mk 0 2) = 0 := congrFun he 1
  have b01 : b (Sym2.mk 0 1) = 0 := congrFun he 2
  funext r
  refine Sym2.inductionOn r fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [hd, e10, e20, e21, b12, b02, b01]

end CliffordTorus
end
