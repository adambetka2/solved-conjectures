module

public import Gromov.CurvedNonlinear.Tools.MissingSlot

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

lemma clip_stable (M : Submodule (Symb n q) (Vec n q)) (k : ℕ) {x : Output n K}
    (hx : x ∈ shiftedSpace p D T M) : clip output k x ∈ shiftedSpace p D T M := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,u,hu,rfl⟩ := hx
    let y := translate t (listCoeffs p (piece D u))
    have he : clip output k y = if t.degree + D = k then y else 0 := by
      funext a
      have hh : output a ≠ t.degree + D → y a = 0 := by
        intro h
        unfold y
        rw [move_coeffs,piece,
          ((isHomogeneous_monomial (d := t) (1 : Pol n q) rfl).mul
          (homogeneousComponent_isHomogeneous D (u a.1))).coeff_eq_zero h,map_zero]
      by_cases h : output a = t.degree + D
      · simp [clip,h,apply_ite (fun x : Output n K => x a)]
      · split <;> simp [clip,hh h]
    rw [he]
    split
    · exact projected_mem p D T ht hu
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable (s : SymSlot n) (r : Fin n)

lemma clip_spike (k l : ℕ) : clip output k (spike (K := K) s r l) =
    if l = k then spike s r l else 0 := by
  funext a
  by_cases h : a = (s,Finsupp.single r l)
  · subst a
    by_cases h : l = k <;> simp [clip,output,h,spike]
  · split <;> simp [spike,clip,h]

theorem gap_count (d : ℕ) (ht : fullThrough T d)
    (hs : ∀ k, spike (K := K) s r k ∉ shiftedSpace p D T (Graded.leading n q)) :
    finrank K (shiftedSpace p D T (Graded.leading n q)) + (d+1) ≤ (box n D T).ncard := by
  classical
  let U := shiftedSpace p D T (Graded.leading n q)
  let v : Fin (d+1) → Output n K := fun a => spike s r (D + a.val)
  let V := Submodule.span K (Set.range v)
  have he (f : Fin (d+1) → K) (h : ∑ a, f a • v a ∈ U) (b : Fin (d+1)) : f b = 0 := by
    have hh := clip_stable p D T _ (D+b.val) h
    rw [map_sum,Finset.sum_eq_single b] at hh
    · rw [map_smul,show v b = _ from rfl,clip_spike,ite_eq_left rfl] at hh
      by_contra hb
      exact hs _ ((Submodule.smul_mem_iff _ hb).mp hh)
    · intro a _ ha
      rw [map_smul,show v a = _ from rfl,clip_spike,ite_eq_right
        (fun h => ha (Fin.ext (Nat.add_left_cancel h))),smul_zero]
    · simp
  have hi : LinearIndependent K v := Fintype.linearIndependent_iff.mpr fun f hf =>
    he f (by rw [hf]; exact Submodule.zero_mem _)
  have hd : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
    simp [he f hx]
  have hl : V ≤ cells n K D T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine Submodule.subset_span ⟨(s,Finsupp.single r (D+a.val)),?_,rfl⟩
    exact ⟨_,ht (Finsupp.single r a.val) (by rw [Finsupp.degree_single]; omega),
      Finsupp.single r D,Finsupp.degree_single _ _,by simp [Finsupp.single_add,add_comm]⟩
  have : Module.Finite K U := finite_space _ _ _ _
  have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range _)
  have : Module.Finite K (cells n K D T) := finite_cells _ _
  have hm := Submodule.finrank_mono (sup_le (show U ≤ _ from shifted_le p D T _) hl)
  have hh := U.finrank_sup_add_finrank_inf_eq V
  have hv : finrank K V = d + 1 := (finrank_span_eq_card hi).trans (Fintype.card_fin _)
  rw [hd.eq_bot,finrank_bot,add_zero,hv] at hh
  rw [hh,cell_count] at hm
  exact hm

end Gromov.CurvedNonlinear.Characteristic.Flow
end
