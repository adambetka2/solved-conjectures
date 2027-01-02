module

public import Conway99.ReadingCount
public import Conway99.BalancedCancellation

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y Z : Matrix V V ℚ} {x y z u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "J" => onesMatrix V
local notation "P" => signProjection G
local notation "L" => shift G
local notation "T" => contact G

local notation "K" => readingForce G
local notation "O" => reading G
local notation "D" => readingSpace G
local notation "M" => squareSpace G
local notation "H" => readingSilent G

local notation "F" => projF G
local notation "E" => projE G
local notation "R" => readingLayer G

def readingPositive (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  signs G ⊓ LinearMap.ker (pairing (negativeImage G))

local notation "B" => readingPositive G

lemma reading_negative_pair (h : G.IsSRGWith 99 14 1 2) (p : Opposed G X)
    (b : Y ∈ negativeBlock G) :
    (X * P Y).trace = ((F * X * F) * Y).trace := by
  have t := (negative_projection h).map_id Y b
  change F * symmetrize V Y * F = _ at t
  rw [symmetrize_proj.map_id Y b.1] at t
  rw [trace_mul_comm,sign_test h p,trace_mul_comm _ Y,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,t]

theorem reading_positive_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ B ↔ X ∈ D ∧ F * X * F = 0 := by
  constructor
  · rintro ⟨(s : Opposed G X),p⟩
    have q := LinearMap.mem_ker.mp p
    have a : potential G (loads V X) ∈ negativeImage G := negative_potentials h ⟨_,rfl⟩
    have r : (X * potential G (loads V X)).trace = 0 := LinearMap.congr_fun q ⟨_,a⟩
    rw [trace_mul_comm,potential_pair h s] at r
    have z := eq_zero_of_dotProduct_self_eq_zero ((mul_eq_zero.mp r).resolve_left (by norm_num))
    refine ⟨⟨s,LinearMap.mem_ker.mpr z⟩,?_⟩
    have y : (F * X * F).IsSymm := by
      rw [Matrix.IsSymm,transpose_mul,transpose_mul,projF_transpose,s.symm.eq,← Matrix.mul_assoc]
    have b := negative_iff_block.mpr ⟨y,negative_sandwich h X⟩
    apply eq_zero_of_trace_squares
    rw [y.eq,← reading_negative_pair h s b]
    exact LinearMap.congr_fun q ⟨_,_,b,rfl⟩
  rintro ⟨⟨(s : Opposed G X),_⟩,t⟩
  refine ⟨s,LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  rintro ⟨_,Y,b,rfl⟩
  change (X * P Y).trace = 0
  rw [reading_negative_pair h s b,t,Matrix.zero_mul,trace_zero]

theorem reading_positive_rank (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ B = 1090 + finrank ℚ (negativeTests G) := by
  have i : negativeImage G ≤ signs G := by
    rintro _ ⟨Y,_,rfl⟩
    exact (sign_proj h).map_mem Y
  have d := trace_complement_dim i (show signs G ≤ symSpace V from fun _ p => p.symm)
  rw [signs_dimension h] at d
  have t := negative_rank h
  unfold readingPositive
  omega

theorem reading_positive_shift (h : G.IsSRGWith 99 14 1 2) (p : X ∈ B) :
    L X ∈ farMode G 3 := by
  obtain ⟨d,z⟩ := (reading_positive_iff h).mp p
  have s : Opposed G X := d.1
  refine far_mode_iff.mpr ⟨shift_symm s.symm,s.shift_diag,fun _ _ => s.shift_edge h,?_⟩
  rw [shift_blocks s.symm (reading_center d),z,smul_zero,sub_zero,
    Matrix.smul_mul,Matrix.mul_assoc _ E,projE_mul_adjMatrix h,Matrix.mul_smul,smul_comm]

theorem reading_positive_step (h : G.IsSRGWith 99 14 1 2) (p : X ∈ B) :
    O X = 0 ∧ K X = (7 : ℚ) • T X := by
  have a := (far_mode_shift (reading_positive_shift h p)).1
  norm_num at a
  have s : Opposed G X := p.1
  constructor
  · ext i j
    by_cases e : G.Adj i j
    · rw [reading_entry s.symm e,a,Matrix.smul_apply,s.shift_edge h e,smul_zero,Matrix.zero_apply]
    exact half_off _ e
  change P (L (L X)) = _
  rw [a,map_smul,contact_apply,(sign_proj h).map_id X s]

def readingPositiveLayer (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  readingPositive G ⊓ LinearMap.ker ((reading G).comp (contact G))

theorem reading_positive_layer (h : G.IsSRGWith 99 14 1 2) :
    readingPositiveLayer G ≤ R 2 := by
  rintro X ⟨p,q⟩
  have t : O (T X) = 0 := q
  obtain ⟨u,v⟩ := reading_positive_step h p
  rw [reading_three_kernel h]
  refine ⟨((reading_positive_iff h).mp p).1,LinearMap.mem_ker.mpr ?_⟩
  change (O X,O (T X),O (K X)) = 0
  rw [u,v,map_smul,t,smul_zero]
  rfl

theorem reading_positive_count (h : G.IsSRGWith 99 14 1 2) :
    496 + finrank ℚ (negativeTests G) ≤ finrank ℚ (readingPositiveLayer G) := by
  have i : (readingPositive G).map ((reading G).comp T) ≤ (readingSpace G).map O := by
    rintro _ ⟨X,p,rfl⟩
    exact ⟨_,reading_silent h (reading_contact h ((reading_positive_iff h).mp p).1),rfl⟩
  have r := (Submodule.finrank_mono i).trans (reading_rank h)
  have a := restrict_rank B ((reading G).comp T)
  rw [reading_positive_rank h] at a
  unfold readingPositiveLayer
  omega

theorem reading_three_limit (h : G.IsSRGWith 99 14 1 2) :
    496 + finrank ℚ (negativeTests G) ≤ finrank ℚ (R 2) ∧
    threeRank G + finrank ℚ (negativeTests G) ≤ 1485 := by
  have s := (reading_positive_count h).trans (Submodule.finrank_mono (reading_positive_layer h))
  have a := reading_three_count h
  omega

theorem reading_four_needed (h : G.IsSRGWith 99 14 1 2) (u : finrank ℚ M ≤ 400) :
    96 + finrank ℚ (negativeTests G) ≤ threeRemainder G := by
  have a := (reading_three_limit h).2
  have b := reading_three_defect h
  omega

end Conway99.Correspondence
