module

public import Conway99.BalancedVectors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {X Y W : Matrix V V ℚ} {x y u v : V}

local notation "A" => G.adjMatrix ℚ
local notation "L" => shift G
local notation "P" => signProjection G
local notation "K" => commutator G

local notation "J" => onesMatrix V
local notation "E" => projE G
local notation "F" => projF G

def matchingSpace (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  farMode G 3 ⊓ (negativeImage G).comap (signProjection G)

def MatchedPeriodBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 →
      Module.finrank ℚ (farMode G 3) = 792 + Module.finrank ℚ (edgeKernel G) ∧
      Module.finrank ℚ (periodSpace G) =
        Module.finrank ℚ (negativeTests G) + Module.finrank ℚ (matchingSpace G) ∧
      Module.finrank ℚ (balancedSpace G) + 2 * Module.finrank ℚ (edgeKernel G) =
        67 + Module.finrank ℚ (silent G) + Module.finrank ℚ (negativeTests G) +
          Module.finrank ℚ (matchingSpace G) + Module.finrank ℚ (periodRadical G)

def positiveBlock (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  symSpace V ⊓ LinearMap.ker (LinearMap.mulRight ℚ (G.adjMatrix ℚ) - (3 : ℚ) • LinearMap.id)

def positiveProjector (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) :=
  (LinearMap.mulRight ℚ (projE G)).comp ((LinearMap.mulLeft ℚ (projE G)).comp (symmetrize V))

def centeredClose (G : _root_.SimpleGraph V) :=
  closeSpace G ⊓ LinearMap.ker (loads V)

def edgeForms (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (centeredClose G).map (positiveProjector G)

def modeImage (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (farMode G 3).map (signProjection G) ⊔ negativeImage G

lemma positive_iff_block : X ∈ positiveBlock G ↔ X.IsSymm ∧ X * A = (3 : ℚ) • X :=
  ⟨fun p => ⟨p.1,sub_eq_zero.mp p.2⟩,fun p => ⟨p.1,sub_eq_zero.mpr p.2⟩⟩

lemma negative_iff_block : X ∈ negativeBlock G ↔ X.IsSymm ∧ X * A = (-4 : ℚ) • X := by
  constructor
  · intro p
    refine ⟨p.1,?_⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left p.2
  rintro ⟨s,r⟩
  refine ⟨s,LinearMap.mem_ker.mpr ?_⟩
  change X * A + (4 : ℚ) • X = 0
  rw [r,neg_smul,neg_add_cancel]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma centered_close_iff : X ∈ centeredClose G ↔ X ∈ closeSpace G ∧ X * J = 0 := by
  constructor
  · intro p
    refine ⟨p.1,?_⟩
    ext i j
    rw [loads_ones,show loads V X = 0 from p.2]
    rfl
  rintro ⟨p,d⟩
  refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
  funext i
  rw [← loads_ones X i i,d]
  rfl

theorem matching_iff :
    X ∈ matchingSpace G ↔ X ∈ farMode G 3 ∧
      ∃ Y : Matrix V V ℚ, Y.IsSymm ∧ Y * A = (-4 : ℚ) • Y ∧ P X = P Y := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨Y,y,e⟩ := Submodule.mem_comap.mp q
    exact ⟨p,Y,(negative_iff_block.mp y).1,(negative_iff_block.mp y).2,e.symm⟩
  rintro ⟨p,Y,s,a,e⟩
  exact ⟨p,Submodule.mem_comap.mpr ⟨Y,negative_iff_block.mpr ⟨s,a⟩,e.symm⟩⟩

theorem paired_matching (h : G.IsSRGWith 99 14 1 2) :
    pairedModes G ≤ matchingSpace G := by
  intro X p
  have n : exchangeDiagonals G X ∈ farMode G (-4) := Submodule.mem_comap.mp p.2
  obtain ⟨s,_,_,e⟩ := far_mode_iff.mp ((farMode G (-4)).neg_mem n)
  refine matching_iff.mpr ⟨p.1,_,s,e,?_⟩
  change P X = P (-(X - (2 : ℚ) • P X))
  rw [map_neg,map_sub,map_smul,(sign_proj h).map_id _ ((sign_proj h).map_mem X)]
  module

lemma positive_fix (h : G.IsSRGWith 99 14 1 2) (p : X ∈ positiveBlock G) :
    X * E = X ∧ E * X = X := by
  obtain ⟨s,t⟩ := positive_iff_block.mp p
  have a : X * J = 0 := by
    have d := congrArg (fun M => M * J) t
    rw [Matrix.mul_assoc,adjMatrix_mul_ones h,Matrix.mul_smul,Matrix.smul_mul] at d
    ext i j
    have e := congrArg (fun M => M i j) d
    simp only [Matrix.smul_apply,smul_eq_mul] at e
    rw [Matrix.zero_apply]
    linarith
  have e : X * E = X := by
    rw [projE,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,t,a]
    module
  have d := congrArg transpose e
  rw [transpose_mul,projE_transpose,s.eq] at d
  exact ⟨e,d⟩

lemma positive_projector (s : X.IsSymm) : positiveProjector G X = E * X * E := by
  change E * symmetrize V X * E = _
  rw [symmetrize_proj.map_id X s]

lemma positive_projection (h : G.IsSRGWith 99 14 1 2) :
    LinearMap.IsProj (positiveBlock G) (positiveProjector G) := by
  constructor
  · intro X
    let B := symmetrize V X
    have t : B.IsSymm := symmetrize_proj.map_mem X
    rw [positive_iff_block]
    change (E * B * E).IsSymm ∧ E * B * E * A = _
    constructor
    · rw [Matrix.IsSymm,transpose_mul,transpose_mul,projE_transpose,t.eq,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc,projE_mul_adjMatrix h,Matrix.mul_smul]
    rfl
  intro X p
  have e := positive_fix h p
  rw [positive_projector (positive_iff_block.mp p).1,e.2,e.1]

theorem positive_block_rank (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank ℚ (positiveBlock G) = 1485 := by
  apply rank_projector (positive_projection h)
  have f (X : Matrix V V ℚ) : positiveProjector G X = (1/2 : ℚ) •
      (E * X * E + E * Xᵀ * E) := by
    change E * ((1/2 : ℚ) • (X + Xᵀ)) * E = _
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  simp only [f,transpose_single,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,
    product_single,← mul_sum,sum_add_distrib]
  have t : ∑ x, ∑ y, E x y * E x y = 54 := by
    change (E * Eᵀ).trace = _
    rw [projE_transpose,projE_mul_self h,trace_projE h]
  rw [t]
  simp only [← sum_mul]
  change 1 / 2 * ((projE G).trace * (projE G).trace + 54) = _
  rw [trace_projE h]
  norm_num

end Conway99.Correspondence
