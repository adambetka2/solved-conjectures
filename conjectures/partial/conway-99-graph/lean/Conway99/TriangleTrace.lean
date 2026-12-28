module

public import Conway99.ChangeLaw
public import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Selection.loop (t : Selection G P) (i : V) : P i i = 0 :=
  t.support (by simp)

lemma Selection.closed (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) (i j : V) :
    ∑ k, P i k * P k j * P j i = P i j := by
  by_cases a : G.Adj i j
  · obtain ⟨k,ik,jk⟩ := Diagonal.triangle h a
    rw [sum_eq_single_of_mem k (mem_univ _) ?_]
    · rw [t.triangle ik jk.symm a.symm,t.triangle jk.symm a.symm ik,t.symmetric j i]
      rcases t.binary i j with q|q <;> simp [q]
    intro l _ ne
    by_cases b : G.Adj i l
    · have c : ¬ G.Adj l j := fun e => ne (Diagonal.unique h a b e.symm ik jk)
      simp [t.support c]
    simp [t.support b]
  simp [t.symmetric j i,t.support a]

lemma Selection.load_even (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    2 ∣ loadAt P i := by
  have b (j k : V) : P i k * P k j * P j i = P i j * P j k * P k i := by
    rw [t.symmetric j i,t.symmetric k i,t.symmetric k j]
    ring
  obtain ⟨a,p⟩ := pairing_even (fun j k => P i k * P k j * P j i) b
    (fun j => by simp [t.loop]) univ
  simp only [t.closed h] at p
  exact ⟨a,p⟩

lemma Selection.trace_cube (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) :
    (Matrix.of P ^ 3).trace = ∑ i, loadAt P i := by
  simp only [pow_succ,pow_zero,one_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.of_apply,sum_mul,t.closed h,loadAt]

lemma reduced_trace (p : ℕ) (M : Matrix V V ℤ) :
    ((Int.castRingHom (ZMod p)).mapMatrix M).trace = (M.trace : ZMod p) := by
  simp [Matrix.trace,RingHom.mapMatrix_apply]

lemma Selection.load_three (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) :
    3 ∣ ∑ i, loadAt P i := by
  have a : (Matrix.of P).trace = 0 := by simp [Matrix.trace,t.loop]
  rw [← t.trace_cube h]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  rw [← reduced_trace,map_pow,ZMod.trace_pow_card,reduced_trace,a]
  norm_num

omit [Fintype V] [DecidableEq V] in
lemma Selection.bounds (t : Selection G P) (i j : V) : 0 ≤ P i j ∧ P i j ≤ edge G i j := by
  by_cases a : G.Adj i j
  · rcases t.binary i j with q|q <;> simp [q,edge,a]
  simp [t.support a,edge,a]

omit [DecidableEq V] in
lemma Selection.nontrivial (t : Selection G P) (h : G.IsSRGWith 99 14 1 2)
    (n : P ≠ 0) (f : P ≠ edge G) {d : ℤ} (p : ∀ i, loadAt P i = d) : 0 < d ∧ d < 14 := by
  constructor
  · by_contra! a
    apply n
    funext i j
    have q : P i j ≤ loadAt P i := single_le_sum (f := P i)
      (fun k _ => (t.bounds i k).1) (mem_univ j)
    rw [p] at q
    exact le_antisymm (q.trans a) (t.bounds i j).1
  by_contra! a
  apply f
  funext i j
  have q := single_le_sum (s := univ) (f := fun k => edge G i k - P i k)
    (fun k _ => sub_nonneg.mpr (t.bounds i k).2) (mem_univ j)
  rw [sum_sub_distrib,degree h,show ∑ k, P i k = d from p i] at q
  exact le_antisymm (t.bounds i j).2 (by omega)

end Conway99.Transport
