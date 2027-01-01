module

public import CliffordTorus.FlatMultiplier
public import Gromov.UniversalSeed

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus.Ordered

open Gromov Gromov.Jets Gromov.Curved Gromov.Universal Finset MvPolynomial
open scoped Classical

abbrev Base := RingX 3 7

def first (k : Fin 7) (j : Axis) : Base := X (k,unitMI j)

def second (k : Fin 7) (i j : Axis) : Base := X (k,unitMI j + unitMI i)

def value (p : CliffordTorus.Slot) : Row 3 7 :=
  if p.IsDiag then valueRow 7 p + valueRow 7 p else valueRow 7 p

private theorem ordered_sum {M : Type} [AddCommMonoid M] (f : Axis → Axis → M) :
    (∑ p : CliffordTorus.Slot, (f p.out.1 p.out.2 + f p.out.2 p.out.1)) =
      ∑ i, ∑ j, if i = j then f i j + f i j else f i j := by
  let g (v : Axis × Axis) := Sym2.mk v.1 v.2
  let z (v : Axis × Axis) := if v.1 = v.2 then f v.1 v.2 + f v.1 v.2 else f v.1 v.2
  change _ = ∑ i, ∑ j, z (i,j)
  rw [← Fintype.sum_prod_type z, ← sum_fiberwise univ g z]
  refine sum_congr rfl fun p _ => ?_
  have h : g p.out = p := Quot.out_eq p
  let a := p.out.1
  let b := p.out.2
  have he : univ.filter (fun v => g v = p) = {(a,b),(b,a)} := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    rw [← h]
    exact Sym2.eq_iff
  rw [he]
  change f a b + f b a = _
  by_cases hab : a = b
  · simp [hab,z]
  rw [sum_insert (by simp [hab]),sum_singleton]
  simp [z,hab,Ne.symm hab]

private theorem expanded (k : Fin 7) (i j : Axis) :
    summand k (Sym2.mk i j) i j =
      second k i j • valueRow 7 (Sym2.mk i j) +
      first k j • next 7 i (valueRow 7 (Sym2.mk i j)) := by
  have he (p : CliffordTorus.Slot) :
      Finsupp.single (p,0) (X (k,unitMI j) : Base) = first k j • valueRow 7 p := by
    simp [valueRow,first,Finsupp.smul_single]
  rw [summand,he,next_product]
  simp only [first,second,rationalTotal,Derivation.restrictScalars_apply,total_X]

theorem row_identity (k : Fin 7) :
    F 3 7 k = Stack.zeroth second Sym2.mk value k +
      ∑ i, ∑ j, first k j • next 7 i (value (Sym2.mk i j)) := by
  let f (i j : Axis) := summand k (Sym2.mk i j) i j
  have he : F 3 7 k = ∑ p : CliffordTorus.Slot,
      (f p.out.1 p.out.2 + f p.out.2 p.out.1) := by
    refine sum_congr rfl fun p _ => ?_
    have hp : Sym2.mk p.out.1 p.out.2 = p := Quot.out_eq p
    have hp' : Sym2.mk p.out.2 p.out.1 = p := Sym2.eq_swap.trans hp
    simp only [f,hp,hp']
  rw [he, ordered_sum, Stack.zeroth, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp only [f, expanded, value, Sym2.mk_isDiag_iff, ite_eq_left hij, smul_add, map_add]
    exact add_add_add_comm _ _ _ _
  · simp only [f, expanded, value, Sym2.mk_isDiag_iff, ite_eq_right hij]

theorem system : Stack.Equations (rationalTotal 7) (next 7) (equations (F 3 7))
    first second Sym2.mk value := by
  refine ⟨⟨next_product _, equations_closed _⟩,fun k => ?_⟩
  rw [← row_identity]
  exact word_mem (F 3 7) k []

theorem normalized : Gromov.multipliers (equations (F 3 7)) value = ideal 3 7 := by
  apply le_antisymm
  · intro b hb p
    have hh := hb p
    unfold value at hh
    split at hh
    · have h2 := (equations (F 3 7)).smul_mem (C (1/2 : ℝ)) hh
      have hinv : (C (1/2 : ℝ) : Base) * 2 = 1 := by
        rw [← map_ofNat C 2, ← map_mul]
        norm_num
      rw [smul_add, ← two_smul Base, ← mul_smul, hinv, one_smul] at h2
      exact h2
    exact hh
  · intro b hb p
    unfold value
    split
    · rw [smul_add]
      exact (equations (F 3 7)).add_mem (hb p) (hb p)
    exact hb p

end CliffordTorus.Ordered
end
