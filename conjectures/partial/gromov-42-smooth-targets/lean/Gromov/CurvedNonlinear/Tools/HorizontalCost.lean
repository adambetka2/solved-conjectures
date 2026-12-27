module

public import Gromov.CurvedNonlinear.Tools.ProjectedRows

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

def derivativeRows (i : Fin n) (S : Finset (Probe n q)) : Submodule (Symb n q) (Vec n q) :=
  table i (S.filter fun a => 0 < a.order) • (⊤ : Submodule (Symb n q) (Vec n q))

lemma split_minor {i : Fin n} {S : Finset (Probe n q)} {G : Symb n q} (hg : G ∈ table i S)
    (s : SymSlot n) :
    G • basic q s ∈ Graded.leading n q ⊔ derivativeRows i S := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    by_cases h : 0 < a.order
    · apply Submodule.mem_sup_right
      exact Submodule.smul_mem_smul
        (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,h⟩))) Submodule.mem_top
    · apply Submodule.mem_sup_left
      change a.read i • basic q s ∈ Graded.leading n q
      rw [Probe.read,Nat.eq_zero_of_not_pos h,Function.iterate_zero_apply]
      exact Graded.minor_mem _ _ a.normal _
  | zero => rw [zero_smul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_assoc]; exact Submodule.smul_mem _ _ hx

lemma shifted_add (u v : Vec n q) (t : Pow n) :
    translate t (listCoeffs p (piece D (u+v))) =
      translate t (listCoeffs p (piece D u)) + translate t (listCoeffs p (piece D v)) := by
  rw [← map_add]
  congr 1
  funext a
  simp [listCoeffs,piece]

lemma monomial_entry {G : Symb n q} {m : Pow n} {c : Pol n q}
    (hg : homogeneousComponent D G = monomial m c) (t : Pow n) (s : SymSlot n) :
    translate t (listCoeffs p (piece D (G • basic q s))) =
      (p c) • Pi.single (s,t + m) (1 : K) := by
  funext j
  rw [move_coeffs]
  by_cases h : j.1 = s
  · simp [piece,basic,h,hg,coeff_monomial,Pi.single_apply,Prod.ext_iff,apply_ite p]
  · simp [piece,basic,h,Prod.ext_iff]

variable (i : Fin n) (S : Finset (Probe n q))

theorem fill (hf : FullDegree (table i S) (RingHom.ker p) D) :
    shiftedSpace p D T (Graded.leading n q) ⊔ shiftedSpace p D T (derivativeRows i S) =
      cells n K D T := by
  apply le_antisymm (sup_le (shifted_le _ _ _ _) (shifted_le _ _ _ _))
  obtain ⟨c,hc,h⟩ := hf
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨s,a⟩,⟨t,ht,m,hm,he⟩,rfl⟩
  change a = t + m at he
  subst a
  obtain ⟨G,hg,hG⟩ := h m hm
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (split_minor hg s)
  have hsum := Submodule.add_mem_sup (projected_mem p D T ht hu) (projected_mem p D T ht hv)
  rw [← shifted_add,he,monomial_entry _ _ hG] at hsum
  have h' := Submodule.smul_mem _ (p c)⁻¹ hsum
  rw [inv_smul_smul₀ (show p c ≠ 0 from hc)] at h'
  exact h'

def horizontalCost : ℕ :=
  let U := shiftedSpace p D T (Graded.leading n q)
  let V := shiftedSpace p D T (derivativeRows i S)
  finrank K V - finrank K ↥(V ⊓ U)

theorem cost_formula (hf : FullDegree (table i S) (RingHom.ker p) D) :
    finrank K (shiftedSpace p D T (Graded.leading n q)) + horizontalCost p D T i S =
      (box n D T).ncard := by
  let U := shiftedSpace p D T (Graded.leading n q)
  let V := shiftedSpace p D T (derivativeRows i S)
  have : Module.Finite K U := finite_space _ _ _ _
  have : Module.Finite K V := finite_space _ _ _ _
  have he := V.finrank_sup_add_finrank_inf_eq U
  have hh : V ⊔ U = cells n K D T := (sup_comm V U).trans (fill p D T i S hf)
  rw [hh,cell_count] at he
  have hl := Submodule.finrank_mono (inf_le_left : V ⊓ U ≤ V)
  change finrank K U + (finrank K V - finrank K ↥(V ⊓ U)) = _
  omega

end Gromov.CurvedNonlinear.Characteristic.Flow
end
