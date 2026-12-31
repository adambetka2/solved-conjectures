module

public import Conway99.ChannelTest
public import Conway99.ReadingSpace
public import Conway99.EdgeSection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y : Matrix V V ℚ}

local notation "End'" => Module.End ℚ (Matrix V V ℚ)
local notation "L" => shift G
local notation "D" => signs G
local notation "O" => outputs G
local notation "M" => squareSpace G

noncomputable def filterProject (H : Submodule ℚ (Matrix V V ℚ)) : End' :=
  H.subtype ∘ₗ rowProject H

omit [DecidableEq V] in
lemma filter_project_range (H : Submodule ℚ (Matrix V V ℚ)) (X : Matrix V V ℚ) :
    filterProject H X ∈ H := (rowProject H X).property

omit [DecidableEq V] in
lemma filter_project_fix {H : Submodule ℚ (Matrix V V ℚ)} (p : X ∈ H) :
    filterProject H X = X :=
  congrArg Subtype.val (row_project_fix H ⟨X,p⟩)

omit [DecidableEq V] in
lemma filter_project_pair {H : Submodule ℚ (Matrix V V ℚ)} (p : Y ∈ H) (X : Matrix V V ℚ) :
    entryPair (filterProject H X) Y = entryPair X Y :=
  row_project_pair H X ⟨Y,p⟩

lemma filter_project_dual (H : Submodule ℚ (Matrix V V ℚ)) :
    dualMap (filterProject H) = filterProject H := by
  refine dual_unique fun X Y => ?_
  rw [← filter_project_pair (filter_project_range H Y) X, entry_comm _ Y,
    ← filter_project_pair (filter_project_range H X) Y, entry_comm]

omit [DecidableEq V] in
lemma filter_project_zero {H : Submodule ℚ (Matrix V V ℚ)} :
    filterProject H X = 0 ↔ ∀ Y ∈ H, entryPair X Y = 0 := by
  constructor
  · intro p Y q
    rw [← filter_project_pair q X,p]
    simp [entryPair]
  · intro p
    apply entry_zero
    rw [filter_project_pair (filter_project_range H X),p _ (filter_project_range H X)]

noncomputable def contactPart (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  filterProject (signs G) - filterProject (outputs G)

noncomputable def contactRegion (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (filterProject (outputs G))

noncomputable def filterKernel (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (squareSpace G).map (contactPart G)

local notation "P" => contactPart G
local notation "U" => contactRegion G
local notation "N" => filterKernel G

lemma filter_outputs (h : G.IsSRGWith 99 14 1 2) : O ≤ D := by
  rintro _ ⟨W,_,rfl⟩
  exact boundary_signs h W

lemma contact_part_dual : dualMap P = P := by
  refine dual_unique fun X Y => ?_
  simp only [contactPart, LinearMap.sub_apply, entry_sub, entry_sub_right, dual_pair,
    filter_project_dual]

lemma contact_part_mem (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : P X ∈ U := by
  refine ⟨(signs G).sub_mem (filter_project_range D X) (filter_outputs h (filter_project_range O X)),?_⟩
  apply LinearMap.mem_ker.mpr
  rw [contactPart,LinearMap.sub_apply,filter_project_zero]
  intro Y p
  rw [entry_sub,filter_project_pair (filter_outputs h p),filter_project_pair p,sub_self]

lemma contact_part_fix (p : X ∈ U) : P X = X := by
  rw [contactPart,LinearMap.sub_apply,filter_project_fix p.1,
    show filterProject O X = 0 from p.2,sub_zero]

lemma contact_part_silent (h : G.IsSRGWith 99 14 1 2) : U ≤ readingSilent G := by
  rintro X ⟨(p : Opposed G X),q⟩
  refine ⟨p,fun i j e => ?_⟩
  have t := filter_project_zero.mp (LinearMap.mem_ker.mp q)
    (boundary G (dartSkew i j)) ⟨_,dart_mem e,rfl⟩
  rw [entry_trace p.symm,opposed_edge_test h p e] at t
  linarith

lemma contact_part_diff (p : X ∈ D) : X - P X ∈ O := by
  rw [contactPart, LinearMap.sub_apply, filter_project_fix p, sub_sub_cancel]
  exact filter_project_range O X

lemma contact_part_ker (h : G.IsSRGWith 99 14 1 2) :
    M ⊓ LinearMap.ker P = M ⊓ O := by
  apply le_antisymm
  · rintro X ⟨p,q⟩
    have d := contact_part_diff p.1
    rw [LinearMap.mem_ker.mp q,sub_zero] at d
    exact ⟨p,d⟩
  · rintro X ⟨p,q⟩
    refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
    rw [contactPart,LinearMap.sub_apply,filter_project_fix (filter_outputs h q),
      filter_project_fix q,sub_self]

theorem filter_kernel_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ N + 231 + finrank ℚ (edgeKernel G) =
      finrank ℚ M + finrank ℚ (silent G) := by
  have v := restrict_rank M P
  rw [contact_part_ker h] at v
  have e := square_outputs h
  unfold filterKernel
  omega

lemma contact_part_pair (p : Y ∈ U) (X : Matrix V V ℚ) :
    entryPair (P X) Y = entryPair X Y := by
  rw [dual_pair,contact_part_dual,contact_part_fix p]

lemma contact_part_factors (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    P (signProjection G X) = P X := by
  have d : P (signProjection G X) - P X ∈ U :=
    (contactRegion G).sub_mem (contact_part_mem h _) (contact_part_mem h _)
  let Z := P (signProjection G X) - P X
  have b : Opposed G Z := d.1
  apply sub_eq_zero.mp
  apply entry_zero
  change entryPair (P (signProjection G X) - P X) Z = 0
  rw [entry_sub,contact_part_pair d,contact_part_pair d,entry_comm _ Z,
    entry_comm X Z,entry_trace b.symm,entry_trace b.symm,trace_mul_comm,
    sign_test h b,trace_mul_comm,sub_self]

theorem contact_region_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ U = 1386 + finrank ℚ (silent G) := by
  have a : (signs G).map (filterProject O) = O := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact filter_project_range O X
    exact fun X p => ⟨X,filter_outputs h p,filter_project_fix p⟩
  have b := restrict_rank D (filterProject O)
  rw [a,signs_dimension h] at b
  have v := restrict_rank (skewEdges G) (boundary G)
  rw [skew_dimension h] at v
  change finrank ℚ O + finrank ℚ (silent G) = 693 at v
  unfold contactRegion
  omega

lemma filter_kernel_mem (h : G.IsSRGWith 99 14 1 2) : N ≤ U := by
  rintro _ ⟨X,_,rfl⟩
  exact contact_part_mem h X

def filterOutputs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  outputs G ⊓ readingSpace G

lemma contact_part_loss (h : G.IsSRGWith 99 14 1 2) (p : X ∈ M) :
    X - P X ∈ filterOutputs G :=
  ⟨contact_part_diff p.1,(readingSpace G).sub_mem (reading_square h p)
    (reading_silent h (contact_part_silent h (contact_part_mem h X)))⟩

lemma filter_outputs_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ filterOutputs G) :
    P X = 0 := by
  rw [contactPart, LinearMap.sub_apply,filter_project_fix (filter_outputs h p.1),
    filter_project_fix p.1,sub_self]

lemma filter_outputs_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ filterOutputs G) :
    P (L X) = 0 := by
  have v : reduced G X = 0 := by
    obtain ⟨W,q,rfl⟩ := p.1
    exact reduced_boundary h q
  rw [reduced_centered h p.2.1 p.2.2] at v
  rw [← contact_part_factors h,v,map_zero]

end Conway99.Correspondence
