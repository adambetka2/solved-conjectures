module

public import Conway99.ContactDefect
public import Conway99.EdgeNine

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

local notation "P" => contactPart G
local notation "U" => contactRegion G
local notation "N" => filterKernel G
local notation "B" => filterOutputs G

local notation "K" => defectGram G
local notation "T" => shortContact G
local notation "tr" => LinearMap.trace ℚ (Matrix V V ℚ)

inductive ContactStep where
  | move (i : ℕ)
  | gram (i j : ℕ)
deriving DecidableEq

def ContactStep.reverse : ContactStep → ContactStep
  | .move i => .move i
  | .gram i j => .gram j i

noncomputable def contactStep (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ContactStep → End'
  | .move i => shortContact G ^ (i+1)
  | .gram i j => (shortContact G ^ i) ∘ₗ defectGram G ∘ₗ (shortContact G ^ j)

noncomputable def contactFilter (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (a : List (ℚ × ContactStep)) : End' :=
  (a.map fun t => t.1 • contactStep G t.2).sum

noncomputable def contactScore (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (a : List (ℚ × ContactStep)) : ℚ :=
  2 * tr (contactFilter G a) - entryNorm (contactFilter G a)

def ContactScoreBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ a : List (ℚ × ContactStep),
      (finrank ℚ (squareSpace G) : ℚ) + contactScore G a ≤
        1617 + finrank ℚ (edgeKernel G)

lemma short_contact_mem (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    T X ∈ U := contact_part_mem h _

lemma short_contact_iterate (h : G.IsSRGWith 99 14 1 2) (i : ℕ) (p : X ∈ U) :
    (T ^ i) X ∈ U := by
  cases i with
  | zero => simpa
  | succ i =>
    rw [pow_succ',mul_apply_eq_comp]
    exact short_contact_mem h _

lemma contact_step_mem (h : G.IsSRGWith 99 14 1 2) (u : ContactStep) (X : Matrix V V ℚ) :
    contactStep G u X ∈ U := by
  cases u with
  | move i =>
    rw [contactStep,pow_succ',mul_apply_eq_comp]
    exact short_contact_mem h _
  | gram i j =>
    rw [contactStep,LinearMap.comp_apply,LinearMap.comp_apply]
    exact short_contact_iterate h i (defect_gram_mem h _)

lemma contact_step_zero (h : G.IsSRGWith 99 14 1 2) (u : ContactStep) (p : X ∈ N) :
    contactStep G u X = 0 := by
  cases u with
  | move i =>
    rw [contactStep,pow_succ,mul_apply_eq_comp,short_contact_zero h p,map_zero]
  | gram i j =>
    have t : K X = 0 := ((defect_gram_kernel h).symm ▸ p :
      X ∈ U ⊓ LinearMap.ker K).2
    rw [contactStep,LinearMap.comp_apply,LinearMap.comp_apply]
    cases j with
    | zero => simp [t]
    | succ j =>
      rw [pow_succ,mul_apply_eq_comp,short_contact_zero h p,map_zero,map_zero,map_zero]

lemma contact_filter_pair (h : G.IsSRGWith 99 14 1 2) (a : List (ℚ × ContactStep)) :
    (∀ X, contactFilter G a X ∈ U) ∧ (∀ X ∈ N, contactFilter G a X = 0) := by
  induction a with
  | nil =>
    simp [contactFilter]
  | cons u a ih =>
    have e : contactFilter G (u::a) = u.1 • contactStep G u.2 + contactFilter G a := by
      simp only [contactFilter,List.map_cons,List.sum_cons]
    rw [e]
    constructor
    · intro X
      rw [LinearMap.add_apply,LinearMap.smul_apply]
      exact (contactRegion G).add_mem
        ((contactRegion G).smul_mem _ (contact_step_mem h _ _)) (ih.1 X)
    · intro X p
      rw [LinearMap.add_apply,LinearMap.smul_apply,contact_step_zero h _ p,ih.2 X p,
        smul_zero,add_zero]

theorem contact_projection_norm (h : G.IsSRGWith 99 14 1 2) (F : End')
    (p : ∀ X, F X ∈ U) :
    entryNorm (P-F) = finrank ℚ U - 2 * tr F + entryNorm F := by
  have b : P ∘ₗ P = P := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply, contact_part_fix (contact_part_mem h X)]
  have c : P ∘ₗ F = F := by
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply, contact_part_fix (p X)]
  have d : dualMap F ∘ₗ P = dualMap F := by
    have e := congrArg dualMap c
    rwa [dual_comp,contact_part_dual] at e
  have v : LinearMap.IsProj U P := ⟨contact_part_mem h,fun _ e => contact_part_fix e⟩
  have w : dualMap (P-F) = P-dualMap F := by
    refine dual_unique fun X Y => ?_
    rw [LinearMap.sub_apply,LinearMap.sub_apply,entry_sub,entry_sub_right,dual_pair,
      dual_pair,contact_part_dual]
  rw [norm_trace,w,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.comp_sub,
    b,c,d,map_sub,map_sub,map_sub,v.trace,dual_trace,← norm_trace]
  ring

theorem contact_score_bound : ContactScoreBound := by
  intro V _ _ G _ h a
  obtain ⟨f,g⟩ := contact_filter_pair h a
  have t := channel_fixed_norm (filterKernel G) (contactPart G-contactFilter G a) 1
    (fun X p => by rw [LinearMap.sub_apply,contact_part_fix (filter_kernel_mem h p),
      g X p,sub_zero,one_smul])
  rw [contact_projection_norm h _ f,one_pow,mul_one,contact_region_dimension h,
    Nat.cast_add,Nat.cast_ofNat] at t
  have d := congrArg (Nat.cast : ℕ → ℚ) (filter_kernel_dimension h)
  simp only [Nat.cast_add,Nat.cast_ofNat] at d
  unfold contactScore
  linarith only [t,d]

theorem contact_filter_upper (h : G.IsSRGWith 99 14 1 2) (a : List (ℚ × ContactStep))
    (p : 1066 + (finrank ℚ (edgeKernel G) : ℚ) < contactScore G a) :
    finrank ℚ M ≤ 550 := by
  by_contra! e
  have t : (551 : ℚ) ≤ finrank ℚ M := by exact_mod_cast e
  linarith only [contact_score_bound h a,p,t]

theorem contact_filter_target (h : G.IsSRGWith 99 14 1 2) (a : List (ℚ × ContactStep))
    (p : 1075 < contactScore G a) : finrank ℚ M ≤ 550 := by
  refine contact_filter_upper h a ?_
  have t : (finrank ℚ (edgeKernel G) : ℚ) ≤ 9 := by exact_mod_cast edge_nine h
  linarith only [t,p]

end Conway99.Correspondence
