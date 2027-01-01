module

public import Conway99.LineStarRecovery

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l x : V} {X Y : Matrix V V ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "C" => closedPeriods G
local notation "P" => periodSpace G
local notation "R" => Cells.Root G x false

local notation "F" => lineStarForm G
variable {a b d : Fin 7} {r : Cells.Root G x false} {t : ℚ}

variable {u v : V}

local notation "E" => periodEdges G

local notation "D" => lineStarTurn G
local notation "Y₀" => lineStarCore G

variable {W : Matrix V V ℚ}

local notation "T" => (Y + W)
local notation "Z" => ((Y + W) * A - (Y + W))

lemma LineStarLift.dual (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    Z ∈ centeredDual G := by
  have t := p.symm.add p.weight.1
  have e : (T * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,t.eq,adjMatrix_transpose,p.commute]
  have z : (Z).IsSymm := e.sub t
  apply channel_dual_lift h
  · ext i j
    by_cases a : j ∈ Diagonal.across G i
    · obtain ⟨u,v,q⟩ := circuit_of_across h a
      rw [channel_swap_circuit h _ q,z.apply u v,p.eq_pair h q]
      ring
    rw [channel_swap_close _ a]
    by_cases n : i = j
    · subst j
      exact (p.diagonal h i).symm
    exact (p.far h (by_contra fun b => a (Diagonal.mem_across.mpr ⟨n,b⟩))).symm
  · apply (channel_turn_equal h z (p.center h)).mpr
    rw [Matrix.mul_sub,← Matrix.mul_assoc,p.commute,Matrix.sub_mul]

lemma LineStarLift.entry (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2)
    (a : G.Adj i j) : (Z * A) i j = 10 * W i j := by
  have c := congrArg (fun M => M i j) (p.times h)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at c
  rw [p.far h a,p.edge a] at c
  linarith

theorem LineStarLift.closed (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    Z ∈ C := by
  refine (closed_centered_iff h).mpr ⟨p.dual h,?_⟩
  intro i j k a b c
  rw [p.entry h c,p.entry h b,p.tips a b c]

lemma LineStarLift.edges (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    E Z = (10 : ℚ) • W := by
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases a : G.Adj i j
  · rw [period_edges_edge h (p.dual h).1 a,p.entry h a]
  rw [period_edges_apply,half_off _ a]
  by_cases n : i = j
  · subst j
    rw [p.zero,mul_zero]
  rw [p.weight.2 n a,mul_zero]

theorem LineStarLift.inverse (p : LineStarLift G Y W) (h : G.IsSRGWith 99 14 1 2) :
    (1 / 10 : ℚ) • Z ∈ C ∧ Y₀ ((1 / 10 : ℚ) • Z) = Y ∧ E ((1 / 10 : ℚ) • Z) = W := by
  refine ⟨(C).smul_mem _ (p.closed h),?_,?_⟩
  · rw [map_smul,lineStarCore_apply,lineStarTurn_apply,p.times h,p.edges h]
    module
  · rw [map_smul,p.edges h]
    module

theorem lineStarCore_range (h : G.IsSRGWith 99 14 1 2) :
    Y ∈ (C).map (lineStarCore G) ↔ ∃ W, LineStarLift G Y W := by
  constructor
  · rintro ⟨X,p,rfl⟩
    exact ⟨_,lineStar_lift h p⟩
  · rintro ⟨W,p⟩
    exact ⟨_,(p.inverse h).1,(p.inverse h).2.1⟩

end Conway99.Correspondence
