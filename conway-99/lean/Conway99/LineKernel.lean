module

public import Conway99.BranchLoss

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}

local notation "H" => siteModes (eigenspaceF G) S
local notation "v" => faceColumn H
local notation "Q" => Submodule.map (branchRestrict H) (outerRemainder G S)
local notation "row" => LinearMap.applyₗ (R := ℚ) (M₂ := Dual ℚ H)

lemma line_cut (A : Submodule ℚ (H →ₗ[ℚ] H →ₗ[ℚ] ℚ)) (l : A ≤ Q)
    (U : Submodule ℚ H)
    (sp : ∀ φ : Dual ℚ H, (∀ i, v i ∈ U → φ (v i) = 0) → ∀ x ∈ U, φ x = 0)
    (z : ∀ B ∈ A, ∀ x ∈ U, B x = 0) :
    ∃ D ⊆ S, finrank ℚ (siteModes (eigenspaceF G) D) + finrank ℚ U ≤ finrank ℚ H ∧
      finrank ℚ A ≤ finrank ℚ (outerRemainder G D) := by
  classical
  let D := S.filter fun i => v i ∉ U
  let F := (H).subtype.comp (faceDual H).symm.toLinearMap
  have b : siteModes (eigenspaceF G) D ≤ U.dualAnnihilator.map F := by
    intro x m
    let y : H := ⟨x,m.1,fun j n => m.2 j (fun p => n (mem_filter.mp p).1)⟩
    refine ⟨faceDual H y,(Submodule.mem_dualAnnihilator _).mpr (sp _ ?_),?_⟩
    · intro i hi
      rw [← branch_section_eval,LinearEquiv.symm_apply_apply]
      exact m.2 i (fun p => (mem_filter.mp p).2 hi)
    exact congrArg (H).subtype ((faceDual H).symm_apply_apply y)
  have a : A ≤ (outerRemainder G D).map (branchRestrict H) := by
    intro B m
    obtain ⟨X,p,rfl⟩ := l m
    refine ⟨X,⟨p.1,p.2.1,p.2.2.1,fun j => ⟨(p.2.2.2 j).1,fun i n => ?_⟩⟩,rfl⟩
    by_cases h : i ∈ S
    · have y : v i ∈ U := by by_contra f; exact n (mem_filter.mpr ⟨h,f⟩)
      have e := LinearMap.congr_fun (z _ m _ y) (v j)
      change branchRead H (branchRestrict H X) i j = 0 at e
      rw [branch_read p.1 p.2.2.2] at e
      exact e
    exact (p.2.2.2 j).2 i h
  refine ⟨D,filter_subset _ _,?_,(Submodule.finrank_mono a).trans (Submodule.finrank_map_le _ _)⟩
  have c := (Submodule.finrank_mono b).trans (Submodule.finrank_map_le _ _)
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [add_comm]
  exact (Nat.add_le_add_left c _).trans e.le

lemma line_pair (h : G.IsSRGWith 99 14 1 2) (d : finrank ℚ H = 7)
    (i j : V) (ni : v i ≠ 0) (nj : v j ∉ Submodule.span ℚ {v i}) :
    finrank ℚ ↥(Q ⊓ LinearMap.ker (row (v i)) ⊓ LinearMap.ker (row (v j))) ≤ 2 := by
  let U := Submodule.span ℚ {v i} ⊔ Submodule.span ℚ {v j}
  have ui : v i ∈ U := Submodule.mem_sup_left (Submodule.subset_span (by simp))
  have uj : v j ∈ U := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have u : finrank ℚ U = 2 := by
    unfold U
    rw [Submodule.finrank_sup_span_singleton nj,finrank_span_singleton ni]
  obtain ⟨D,_,e,c⟩ := line_cut (S := S) (Q ⊓ LinearMap.ker (row (v i)) ⊓ LinearMap.ker (row (v j)))
    (inf_le_left.trans inf_le_left) U (fun φ r =>
      show U ≤ LinearMap.ker φ from sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (r i ui))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (r j uj))) (fun B m =>
      show U ≤ LinearMap.ker B from sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr m.1.2)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr m.2))
  by_cases a : finrank ℚ (siteModes (eigenspaceF G) D) = 5
  · exact c.trans (branch_five h a)
  have p := Nat.choose_le_choose 2
    (show finrank ℚ (siteModes (eigenspaceF G) D) - 2 ≤ 2 by omega)
  rw [Nat.choose_self] at p
  exact c.trans ((outer_remainder_bound h D).trans (p.trans (by decide)))

lemma line_tangent (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    (sub : S ⊆ outerPoints G T) (d : finrank ℚ H = 7) (q : finrank ℚ Q = 9)
    (i : V) (ni : v i ≠ 0) : finrank ℚ (branchTangent Q (v i)) ≤ 3 := by
  let U := Submodule.span ℚ {v i}
  have ui : v i ∈ U := Submodule.subset_span (by simp)
  have u : finrank ℚ U = 1 := finrank_span_singleton ni
  obtain ⟨D,m,e,c⟩ := line_cut (S := S) (Q ⊓ LinearMap.ker (row (v i))) inf_le_left U
    (fun φ r => show U ≤ LinearMap.ker φ from (Submodule.span_singleton_le_iff_mem _ _).mpr (r i ui))
    (fun B m => show U ≤ LinearMap.ker B from (Submodule.span_singleton_le_iff_mem _ _).mpr m.2)
  have b : finrank ℚ (outerRemainder G D) ≤ 5 := by
    by_cases a : 5 ≤ finrank ℚ (siteModes (eigenspaceF G) D)
    · have r := branch_saving h t (m.trans sub) a
      dsimp only at r
      have p := Nat.choose_le_choose 2
        (show finrank ℚ (siteModes (eigenspaceF G) D) - 2 ≤ 4 by omega)
      rw [show (4 : ℕ).choose 2 = 6 by decide] at p
      omega
    have p := Nat.choose_le_choose 2
      (show finrank ℚ (siteModes (eigenspaceF G) D) - 2 ≤ 2 by omega)
    rw [Nat.choose_self] at p
    exact (outer_remainder_bound h D).trans (p.trans (by decide))
  have r := branch_tangent_rank Q (v i)
  rw [q,d] at r
  omega

end Conway99.Correspondence
