module

public import Gromov.CurvedNonlinear.Tools.WeightedBasis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Matrix
open scoped Classical

variable {n q d : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {E : Fin n → Derivation ℚ K K} {V : ValuationSubring K}

def height (u : Term n) := u.2.length

lemma height_step (i : Fin n) (u : Term n) :
    height (advance i u) = height u + 1 := rfl

lemma finite_terms (k : ℕ) : {u : Term n | height u ≤ k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_range (fun s : SymSlot n => (s,([] : List (Fin n))))).subset ?_
    rintro ⟨s,l⟩ h
    change l.length ≤ 0 at h
    exact ⟨s,by simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]⟩
  | succ k ih =>
    let S := (Set.univ : Set (Fin n)) ×ˢ {u : Term n | height u ≤ k}
    have hs : S.Finite := Set.finite_univ.prod ih
    refine (ih.union (hs.image fun w => advance w.1 w.2)).subset ?_
    rintro ⟨s,(_|⟨i,l⟩)⟩ h
    · exact Or.inl (Nat.zero_le k)
    exact Or.inr ⟨(i,s,l),⟨Set.mem_univ _,Nat.le_of_succ_le_succ h⟩,rfl⟩

def scaledWord (R : RowFrame p E W d) (t : K) := weightedColumn R.term height t

structure WordBasis (R : RowFrame p E W d) (V : ValuationSubring K) where
  t : K
  S : Fin d → Term n
  N : ℕ
  order : d ≤ N
  low : ∀ i, height (S i) < N
  nonzero : t ≠ 0
  bounded : V.valuation t ≤ 1
  unit : IsUnit (columns (scaledWord R t) S).det
  integral : ∀ u, height u ≤ N → ∀ j,
    coords (scaledWord R t) S (scaledWord R t u) j ∈ V
  active : V.valuation t < 1 → ∃ u j, height u = N ∧
    V.valuation (coords (scaledWord R t) S (scaledWord R t u) j) = 1

theorem word_basis [IsAlgClosed K] (R : RowFrame p E W d) (V : ValuationSubring K) :
    Nonempty (WordBasis R V) := by
  obtain ⟨A,hA⟩ := exists_columns (v := R.term) R.full
  let N := Finset.univ.sup (fun i => height (A i)) + 1 + d
  let I := {u : Term n | height u < N}
  let J := {u : Term n | height u = N}
  have hi : I.Finite := (finite_terms N).subset (fun u h => (show height u < N from h).le)
  have hj : J.Finite := (finite_terms N).subset (fun u h => (show height u = N from h).le)
  let _ := hi.fintype
  let _ := hj.fintype
  let v (a : I) := R.term a.val
  let e (a : I) := height a.val
  have ha (i : Fin d) : A i ∈ I := by
    have hh := Finset.le_sup (f := fun i => height (A i)) (Finset.mem_univ i)
    change height (A i) < N
    unfold N
    omega
  have hv : ∃ B, IsUnit (columns v B).det := ⟨fun i => ⟨A i,ha i⟩,hA⟩
  obtain ⟨t,B,ht,hb,hu,hv,hh,hh'⟩ := weighted_basis V hv
    (N := N) (e := e) (fun a => a.property) (fun a : J => R.term a.val)
  refine ⟨⟨t,fun j => (B j).val,N,Nat.le_add_left _ _,fun i => (B i).property,ht,hb,hu,
    fun u h j => ?_,fun h => ?_⟩⟩
  · rcases h.eq_or_lt with he|hl
    · unfold scaledWord weightedColumn
      rw [he]
      exact hh ⟨u,he⟩ j
    exact hv ⟨u,hl⟩ j
  obtain ⟨a,j,ha'⟩ := hh' h
  refine ⟨a.val,j,a.property,?_⟩
  unfold scaledWord weightedColumn
  rw [show height a.val = N from a.property]
  exact ha'

end Gromov.CurvedNonlinear.Characteristic.Simple
end
