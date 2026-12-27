module

public import Gromov.CurvedNonlinear.Tools.ShiftColumns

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

def cells (n : ℕ) (K : Type) [Field K] (D : ℕ) (T : Finset (Pow n)) :
    Submodule K (Output n K) :=
  Submodule.span K ((fun j => Pi.single j (1 : K)) '' box n D T)

lemma finite_cells : Module.Finite K (cells n K D T) :=
  Module.Finite.span_of_finite K ((finite_box n D T).image _)

lemma cell_count : finrank K (cells n K D T) = (box n D T).ncard := by
  classical
  let S := box n D T
  have := (finite_box n D T).fintype
  let v : SymSlot n × Pow n → Output n K := fun j => Pi.single j 1
  have hi := (Pi.linearIndependent_single_one (SymSlot n × Pow n) K).comp
    (Subtype.val : S → _) Subtype.val_injective
  change finrank K (Submodule.span K (v '' S)) = S.ncard
  have he : v '' S = Set.range (v ∘ (Subtype.val : S → _)) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
    · rintro ⟨a,rfl⟩; exact ⟨a.val,a.property,rfl⟩
  rw [he,finrank_span_eq_card hi]
  exact (Nat.card_eq_fintype_card (α := ↥S)).symm

def listCoeffs (u : Vec n q) : Output n K := fun a => p ((u a.1).coeff a.2)

def translate (t : Pow n) : Output n K →ₗ[K] Output n K where
  toFun x a := if t ≤ a.2 then x (a.1,a.2-t) else 0
  map_add' x y := by funext a; by_cases h : t ≤ a.2 <;> simp [h]
  map_smul' c x := by funext a; by_cases h : t ≤ a.2 <;> simp [h]

lemma move_coeffs (t : Pow n) (u : Vec n q) (a : SymSlot n × Pow n) :
    translate (K := K) t (listCoeffs p u) a =
      p ((monomial t 1 * u a.1).coeff a.2) := by
  simp [translate,listCoeffs,coeff_monomial_mul',apply_ite p]

def shiftedSpace (M : Submodule (Symb n q) (Vec n q)) : Submodule K (Output n K) :=
  Submodule.span K {x | ∃ t ∈ T, ∃ u ∈ M, x = translate t (listCoeffs p (piece D u))}

lemma projected_mem {M : Submodule (Symb n q) (Vec n q)}
    {t : Pow n} (ht : t ∈ T) {u : Vec n q} (hu : u ∈ M) :
    translate t (listCoeffs p (piece D u)) ∈ shiftedSpace p D T M :=
  Submodule.subset_span ⟨t,ht,u,hu,rfl⟩

lemma fit_cells {x : Output n K} (h : ∀ a, a ∉ box n D T → x a = 0) :
    x ∈ cells n K D T := by
  classical
  let S := (finite_box n D T).toFinset
  have he : x = ∑ a ∈ S, x a • Pi.single a (1 : K) := by
    funext a
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq]
    split
    next => rfl
    next hh => exact h a (fun ha => hh ((finite_box n D T).mem_toFinset.mpr ha))
  rw [he]
  refine Submodule.sum_mem _ (fun a ha => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨a,(finite_box n D T).mem_toFinset.mp ha,rfl⟩

lemma shifted_le (M : Submodule (Symb n q) (Vec n q)) :
    shiftedSpace p D T M ≤ cells n K D T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,u,_,rfl⟩
  apply fit_cells
  intro j hj
  rw [move_coeffs,coeff_monomial_mul']
  split
  next h =>
    have hv : (j.2 - t).degree ≠ D :=
      fun he => hj ⟨t,ht,_,he,(add_tsub_cancel_of_le h).symm⟩
    simp [piece,coeff_homogeneousComponent,hv]
  next => exact map_zero _

lemma finite_space (M : Submodule (Symb n q) (Vec n q)) :
    Module.Finite K (shiftedSpace p D T M) := by
  have := finite_cells (n := n) (K := K) D T
  exact Submodule.finiteDimensional_of_le (shifted_le p D T M)

end Gromov.CurvedNonlinear.Characteristic.Flow
end
