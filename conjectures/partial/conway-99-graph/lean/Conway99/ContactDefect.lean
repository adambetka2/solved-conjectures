module

public import Conway99.ReducedContact
public import Conway99.ReadingRanks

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

noncomputable def contactLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  let Z := shift G ∘ₗ contactPart G
  (1 / 7 : ℚ) • (Z - filterProject ((filterOutputs G).map (shift G)) ∘ₗ Z)

noncomputable def defectGram (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  dualMap (contactLoss G) ∘ₗ contactLoss G

noncomputable def shortContact (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : End' :=
  contactPart G ∘ₗ contactLoss G

local notation "R" => contactLoss G
local notation "K" => defectGram G
local notation "T" => shortContact G

lemma contact_loss_apply (X : Matrix V V ℚ) :
    R X = (1/7 : ℚ) • (L (P X) - filterProject ((filterOutputs G).map L) (L (P X))) := rfl

lemma contact_loss_part (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : R (P X) = R X := by
  rw [contact_loss_apply,contact_part_fix (contact_part_mem h X),contact_loss_apply]

lemma contact_loss_pair (X : Matrix V V ℚ) (p : Y ∈ B) :
    entryPair (R X) (L Y) = 0 := by
  have v : L Y ∈ (filterOutputs G).map L := ⟨Y,p,rfl⟩
  rw [contact_loss_apply,entry_smul,entry_sub,filter_project_pair v,sub_self,mul_zero]

lemma contact_loss_witness (X : Matrix V V ℚ) :
    ∃ Y ∈ B, (7 : ℚ) • R X = L (P X - Y) := by
  obtain ⟨Y,p,e⟩ := filter_project_range ((filterOutputs G).map L) (L (P X))
  refine ⟨Y,p,?_⟩
  rw [contact_loss_apply,smul_smul,map_sub,e]
  norm_num

lemma defect_gram_pair (X Y : Matrix V V ℚ) :
    entryPair X (K Y) = entryPair (R X) (R Y) := (dual_pair R X (R Y)).symm

lemma defect_gram_dual : dualMap K = K := by
  rw [defectGram,dual_comp,dual_twice]

lemma defect_gram_zero : K X = 0 ↔ R X = 0 := by
  constructor
  · intro p
    apply entry_zero
    rw [← defect_gram_pair,p]
    simp [entryPair]
  · intro p
    rw [defectGram,LinearMap.comp_apply,p,map_zero]

lemma defect_gram_part (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : K (P X) = K X := by
  rw [defectGram,LinearMap.comp_apply,contact_loss_part h,LinearMap.comp_apply]

lemma defect_gram_mem (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) : K X ∈ U := by
  have a : P (K X) = K X := by
    refine entry_ext fun W => ?_
    rw [← contact_part_dual (G := G),← dual_pair,defect_gram_pair,defect_gram_pair,contact_loss_part h]
  exact a ▸ contact_part_mem h (K X)

theorem contact_loss_exact (h : G.IsSRGWith 99 14 1 2) (p : X ∈ U) :
    R X = 0 ↔ X ∈ N := by
  constructor
  · intro e
    obtain ⟨Y,q,v⟩ := contact_loss_witness (G := G) X
    rw [contact_part_fix p,e,smul_zero] at v
    have d : Opposed G (X-Y) := (signs G).sub_mem p.1 q.2.1
    refine ⟨X-Y,⟨d,d.symm,LinearMap.mem_ker.mpr v.symm⟩,?_⟩
    rw [map_sub,contact_part_fix p,filter_outputs_zero h q,sub_zero]
  · rintro ⟨Z,q,rfl⟩
    have v : L (P Z) ∈ (filterOutputs G).map L := by
      refine ⟨-(Z-P Z),(filterOutputs G).neg_mem (contact_part_loss h q),?_⟩
      rw [map_neg,map_sub,show L Z = 0 from q.2.2,zero_sub,neg_neg]
    rw [contact_loss_part h,contact_loss_apply,filter_project_fix v,sub_self,smul_zero]

theorem defect_gram_kernel (h : G.IsSRGWith 99 14 1 2) :
    U ⊓ LinearMap.ker K = N := by
  exact le_antisymm (fun X p =>
    (contact_loss_exact h p.1).mp (defect_gram_zero.mp p.2))
    (fun X p => ⟨filter_kernel_mem h p,defect_gram_zero.mpr
      ((contact_loss_exact h (filter_kernel_mem h p)).mpr p)⟩)

theorem defect_gram_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.range K) + finrank ℚ M = 1617 + finrank ℚ (edgeKernel G) := by
  have a : (contactRegion G).map K = LinearMap.range K := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨X,_,rfl⟩
      exact ⟨X,rfl⟩
    rintro _ ⟨X,rfl⟩
    exact ⟨P X,contact_part_mem h X,defect_gram_part h X⟩
  have d := restrict_rank U K
  rw [a,defect_gram_kernel h,contact_region_dimension h] at d
  have b := filter_kernel_dimension h
  omega

theorem defect_gram_interval (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ finrank ℚ M ∧ finrank ℚ M ≤ 550) ↔
      1067 + finrank ℚ (edgeKernel G) ≤ finrank ℚ (LinearMap.range K) ∧
        finrank ℚ (LinearMap.range K) ≤ 1167 + finrank ℚ (edgeKernel G) := by
  have a := defect_gram_rank h
  omega

lemma short_contact_apply (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    T X = (1/7 : ℚ) • P (L (P X)) := by
  obtain ⟨Y,p,e⟩ := filter_project_range ((filterOutputs G).map L) (L (P X))
  rw [shortContact,LinearMap.comp_apply,contact_loss_apply,map_smul,map_sub,
    ← e,filter_outputs_shift h p,sub_zero]

lemma short_contact_dual (h : G.IsSRGWith 99 14 1 2) : dualMap T = T := by
  refine dual_unique fun X Y => ?_
  have a : Opposed G (P X) := (contact_part_mem h X).1
  have b : Opposed G (P Y) := (contact_part_mem h Y).1
  have e (Z W : Matrix V V ℚ) : entryPair (P Z) W = entryPair Z (P W) := by
    rw [dual_pair,contact_part_dual]
  rw [short_contact_apply h,short_contact_apply h,entry_smul,entry_smul_right,
    e,← e X (L (P Y)),entry_trace (shift_symm a.symm),entry_trace a.symm,shift_pairing]

lemma short_contact_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ N) : T X = 0 := by
  rw [shortContact,LinearMap.comp_apply,(contact_loss_exact h (filter_kernel_mem h p)).mpr p,
    map_zero]

lemma contact_loss_cube (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    L (L (R X)) = (49 : ℚ) • R X := by
  obtain ⟨Y,p,t⟩ := contact_loss_witness (G := G) X
  have a := (readingSpace G).sub_mem
    (reading_silent h (contact_part_silent h (contact_part_mem h X))) p.2
  have b := reading_third h a
  rw [← t,map_smul,map_smul,smul_comm (49 : ℚ)] at b
  exact smul_right_injective _ (by norm_num : (7 : ℚ) ≠ 0) b

lemma contact_loss_symm (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    (R X).IsSymm := by
  obtain ⟨Y,p,t⟩ := contact_loss_witness (G := G) X
  have a : Opposed G (P X-Y) := (signs G).sub_mem (contact_part_mem h X).1 p.2.1
  have b := (shift_symm (G := G) a.symm).eq
  rw [← t,transpose_smul] at b
  exact smul_right_injective _ (by norm_num : (7 : ℚ) ≠ 0) b

lemma contact_loss_minimum (X : Matrix V V ℚ)
    (p : Y ∈ B) :
    49 * entryPair X (K X) ≤ entryPair (L (P X-Y)) (L (P X-Y)) := by
  obtain ⟨Z,q,t⟩ := contact_loss_witness (G := G) X
  have d := contact_loss_pair (G := G) X ((filterOutputs G).sub_mem q p)
  have e : L (P X-Y) = (7 : ℚ) • R X + L (Z-Y) := by
    rw [t,← map_add,sub_add_sub_cancel]
  rw [defect_gram_pair,e,entry_add,entry_add_right,entry_add_right,
    entry_smul,entry_smul,entry_smul_right,entry_smul_right,entry_comm (L (Z-Y)) (R X),d]
  linarith [entry_nonneg (L (Z-Y))]

theorem short_contact_pair (h : G.IsSRGWith 99 14 1 2) (X Y : Matrix V V ℚ) :
    7 * entryPair X (T Y) = entryPair (R X) (L (R Y)) := by
  obtain ⟨Z,p,e⟩ := contact_loss_witness (G := G) X
  have b : Opposed G (P X - Z) := (signs G).sub_mem (contact_part_mem h X).1 p.2.1
  have c := congrArg (fun W => entryPair W (L (R Y))) e
  change entryPair ((7 : ℚ) • R X) (L (R Y)) = entryPair (L (P X - Z)) (L (R Y)) at c
  rw [entry_smul,entry_trace (shift_symm b.symm),shift_pairing,contact_loss_cube h,
    ← entry_trace b.symm,entry_smul_right,entry_sub] at c
  have d : entryPair Z (R Y) = 0 := by
    obtain ⟨W,q,t⟩ := contact_loss_witness (G := G) Y
    have z : Opposed G (P Y-W) := (signs G).sub_mem (contact_part_mem h Y).1 q.2.1
    have z' : Opposed G Z := p.2.1
    have v := congrArg (entryPair Z) t
    rw [entry_smul_right,entry_trace z'.symm (L (P Y-W)),← shift_pairing,← sign_test h z,
      ← reduced_centered h p.2.1 p.2.2] at v
    have f : reduced G Z = 0 := by
      obtain ⟨V',r,rfl⟩ := p.1
      exact reduced_boundary h r
    rw [f,Matrix.zero_mul,trace_zero] at v
    linarith
  rw [d,sub_zero] at c
  rw [shortContact,LinearMap.comp_apply,← contact_part_dual (G := G),← dual_pair]
  linarith

theorem defect_gram_bounds (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    entryPair (T X) (T X) ≤ entryPair X (K X) ∧
    entryPair X (K X) ≤ entryPair (P X) (P X) := by
  constructor
  · have i : P ∘ₗ P = P := by
      apply LinearMap.ext
      intro Y
      rw [LinearMap.comp_apply, contact_part_fix (contact_part_mem h Y)]
    rw [defect_gram_pair,shortContact,LinearMap.comp_apply]
    exact projection_shrinks i contact_part_dual (R X)
  · have b := contact_loss_minimum (G := G) X ((filterOutputs G).zero_mem)
    have c := reading_silent h (contact_part_silent h (contact_part_mem h X))
    have s : Opposed G (P X) := c.1
    have d := shift_bound h s.symm c.2
    rw [sub_zero,entry_trace (shift_symm s.symm)] at b
    rw [entry_trace s.symm]
    linarith

theorem short_contact_bounds (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    |entryPair X (T X)| ≤ entryPair X (K X) := by
  have a : entryPair (L (R X)) (L (R X)) = 49 * entryPair (R X) (R X) := by
    have b := contact_loss_symm h X
    rw [entry_trace (shift_symm b),shift_pairing,contact_loss_cube h,
      ← entry_trace b,entry_smul_right]
  have p := entry_nonneg ((7 : ℚ) • R X + L (R X))
  have q := entry_nonneg ((7 : ℚ) • R X - L (R X))
  rw [entry_add,entry_add_right,entry_add_right,entry_smul,entry_smul,
    entry_smul_right,entry_smul_right,a,entry_comm (L (R X)) (R X)] at p
  rw [entry_sub,entry_sub_right,entry_sub_right,entry_smul,entry_smul,
    entry_smul_right,entry_smul_right,a,entry_comm (L (R X)) (R X)] at q
  rw [defect_gram_pair,abs_le]
  constructor <;> linarith [short_contact_pair h X X]

end Conway99.Correspondence
