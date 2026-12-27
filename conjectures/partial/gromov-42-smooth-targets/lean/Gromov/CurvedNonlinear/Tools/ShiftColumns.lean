module

public import Gromov.CurvedNonlinear.Tools.AxisDegree
public import Gromov.CurvedNonlinear.Tools.AxisDefect

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

variable {n q : ℕ} {K : Type} [Field K] [CharZero K] {p : Pol n q →+* K}
    {ξ : Fin n → K} {F : Symb n q}

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {ι : Type} [Fintype ι] (p : Pol n q →+* K) (E : ι → equation n q)
    (T : Finset (Pow n))

abbrev Output (n : ℕ) (K : Type) := SymSlot n × Pow n → K

def columns : Submodule K (Output n K) :=
  Submodule.span K (Set.range (Matrix.of (change p (shifts (principal E) T))).col)

omit [CharZero K] in
lemma finite_columns : Module.Finite K (columns p E T) :=
  Module.Finite.span_of_finite K (Set.finite_range _)

omit [CharZero K] in
lemma column_rank : finrank K (columns p E T) = rowRank p (shifts (principal E) T) := by
  let A := Matrix.of (change p (shifts (principal E) T))
  have hs := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin,Module.finrank_pi] at hs
  exact Nat.add_right_cancel (hs.trans (rank_nullity p (shifts (principal E) T)).symm)

def box (n : ℕ) (D : ℕ) (T : Finset (Pow n)) : Set (SymSlot n × Pow n) :=
  {j | ∃ t ∈ T, ∃ m : Pow n, m.degree = D ∧ j.2 = t + m}

lemma finite_box (n D : ℕ) (T : Finset (Pow n)) : (box n D T).Finite := by
  let S := (Set.univ : Set (SymSlot n)) ×ˢ ((T : Set (Pow n)) ×ˢ {m : Pow n | m.degree ≤ D})
  have hs : S.Finite :=
    Set.finite_univ.prod (T.finite_toSet.prod (Finsupp.finite_of_degree_le D))
  apply (hs.image (fun z => (z.1,z.2.1 + z.2.2))).subset
  rintro j ⟨t,ht,m,hm,he⟩
  exact ⟨(j.1,t,m),⟨Set.mem_univ _,ht,hm.le⟩,Prod.ext rfl he.symm⟩

omit [CharZero K] [Fintype ι] in
lemma supported {D : ℕ} (hw : gradedRows (fun _ => D) (principal E))
    {j : SymSlot n × Pow n} (hj : change p (shifts (principal E) T) j ≠ 0) : j ∈ box n D T := by
  obtain ⟨⟨a,t⟩,hh⟩ := Function.ne_iff.mp hj
  change p ((monomial t.val 1 * principal E a j.1).coeff j.2) ≠ 0 at hh
  rw [coeff_monomial_mul'] at hh
  split at hh
  next h =>
    refine ⟨t.val,t.property,j.2 - t.val,?_,(add_tsub_cancel_of_le h).symm⟩
    by_contra he
    exact hh (by rw [(hw a j.1).coeff_eq_zero he,mul_zero,map_zero])
  next => exact (hh (map_zero p)).elim

omit [CharZero K] in
theorem capacity_bound {D : ℕ} (hw : gradedRows (fun _ => D) (principal E)) :
    rowRank p (shifts (principal E) T) ≤ (box n D T).ncard := by
  classical
  obtain ⟨α,u,hu,he,hi⟩ := exists_linearIndependent' K (change p (shifts (principal E) T))
  have := hi.finite
  let _ := Fintype.ofFinite α
  unfold rowRank
  rw [← he,finrank_span_eq_card hi]
  have hl : Set.range u ⊆ box n D T := by
    rintro _ ⟨a,rfl⟩
    exact supported p E T hw (hi.ne_zero a)
  simpa [Set.ncard_range_of_injective hu] using Set.ncard_le_ncard hl (finite_box n D T)

end Gromov.CurvedNonlinear.Characteristic.Flow
end
