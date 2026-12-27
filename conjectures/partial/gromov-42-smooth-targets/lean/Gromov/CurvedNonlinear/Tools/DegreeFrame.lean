module

public import Gromov.CurvedNonlinear.Tools.HorizontalCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Flow

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration MvPolynomial Descent
open Gromov.CurvedNonlinear.Frontier Gromov.Differential

open Gromov.CurvedNonlinear.Characteristic.Frame Relations Module

variable {n q : ℕ} {K : Type} [Field K] (p : Pol n q →+* K)
    (D : ℕ) (T : Finset (Pow n))

variable {ι : Type} [Fintype ι] (E : ι → equation n q)

def completeDegree : Prop :=
  ∀ u ∈ Graded.leading n q, listCoeffs p (piece D u) ∈
    Submodule.span K (Set.range fun a => listCoeffs p (principal E a))

lemma unshifted (x : Output n K) : translate (0 : Pow n) x = x := by
  funext a
  simp [translate]

theorem complete_exists :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → equation n q),
      gradedRows (fun _ => D) (principal E) ∧ completeDegree p D E := by
  classical
  have hf := Module.Finite.iff_fg.mp (finite_space p D {0} (Graded.leading n q))
  unfold shiftedSpace at hf
  obtain ⟨S,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  have hh (x : ↥S) : ∃ e : equation n q, x.val = listCoeffs p (principal (fun _ : Unit =>
      gradedPiece e D) ()) := by
    obtain ⟨t,ht,u,hu,h⟩ := hs x.property
    obtain ⟨v,hv⟩ := (show Lead u from hu)
    rw [Finset.mem_singleton.mp ht,unshifted] at h
    exact ⟨⟨(u,v),hv⟩,h⟩
  choose e he' using hh
  let Y := fun x => gradedPiece (e x) D
  refine ⟨↥S,inferInstance,Y,fun x s => homogeneousComponent_isHomogeneous _ _,fun u hu => ?_⟩
  have h := projected_mem p D {0} (Finset.mem_singleton_self _) hu
  rw [unshifted,shiftedSpace,he] at h
  refine Submodule.span_mono ?_ h
  exact fun x hx => ⟨⟨x,hx⟩,(he' ⟨x,hx⟩).symm⟩

omit [Fintype ι] in
lemma all_columns (hc : completeDegree p D E) :
    shiftedSpace p D T (Graded.leading n q) ≤ columns p E T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,u,hu,rfl⟩
  change translate t (listCoeffs p (piece D u)) ∈ columns p E T
  have hx : Submodule.span K (Set.range fun a => listCoeffs p (principal E a)) ≤
      (columns p E T).comap (translate t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine Submodule.subset_span ⟨(a,⟨t,ht⟩),?_⟩
    funext j
    exact (move_coeffs p t _ j).symm
  exact hx (hc u hu)

omit [Fintype ι] in
lemma exact_columns (hw : gradedRows (fun _ => D) (principal E)) (hc : completeDegree p D E) :
    columns p E T = shiftedSpace p D T (Graded.leading n q) := by
  apply le_antisymm _ (all_columns p D T E hc)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,t⟩,rfl⟩
  have h : principal E a ∈ Graded.leading n q := ⟨_,(E a).property⟩
  have he : piece D (principal E a) = principal E a := by
    funext j
    exact (homogeneousComponent_of_mem (m := D) (hw a j)).trans (ite_eq_left rfl)
  have hp := projected_mem p D T t.property h
  rw [he] at hp
  change (Matrix.of (change p (shifts (principal E) T))).col (a,t) ∈ shiftedSpace p D T (Graded.leading n q)
  convert hp using 1
  funext j
  exact (move_coeffs p t.val _ j).symm

theorem shift_bound (hw : gradedRows (fun _ => D) (principal E)) (hc : completeDegree p D E)
    {i : Fin n} {S : Finset (Probe n q)} (hf : FullDegree (table i S) (RingHom.ker p) D) :
    shiftLoss p E T ≤ horizontalCost p D T i S := by
  have hh := cost_formula p D T i S hf
  rw [← exact_columns p D T E hw hc,column_rank] at hh
  have hu := capacity_bound (genericPoint n q) E T hw
  unfold shiftLoss
  omega

end Gromov.CurvedNonlinear.Characteristic.Flow
end
