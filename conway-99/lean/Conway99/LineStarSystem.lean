module

public import Conway99.LineStarCombination
public import Conway99.BalancedLift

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

local notation "W" => edgeHalf G

local notation "L" => lineStarResponse G
local notation "σ" => exchangeDiagonals G

local notation "α" => lineStarAngle

local notation "E" => periodEdges G
local notation "Y₀" => lineStarCore G

local notation "D" => lineStarCompanion G
local notation "U" => L 3 (D X)
local notation "V₋" => L (-4) (F X)

variable {Q N K : Matrix V V ℚ}

structure LineStarPair (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (Q N K : Matrix V V ℚ) : Prop where
  positive : Q * G.adjMatrix ℚ = (3 : ℚ) • Q
  negative : N * G.adjMatrix ℚ = (-4 : ℚ) • N
  diag : ∀ i, Q i i = 0 ∧ N i i = 0
  edge : ∀ ⦃i j⦄, G.Adj i j → Q i j = 0 ∧ N i j = 0
  symm : (Q + N).IsSymm
  fixed : exchangeDiagonals G ((2 : ℚ) • Q - (5 : ℚ) • N) = (2 : ℚ) • Q - (5 : ℚ) • N
  weight : K ∈ closeSpace G
  zero : ∀ i, K i i = 0
  center : K * TriangleForest.onesMatrix V = 0
  skew : Q - Qᵀ = G.adjMatrix ℚ * K - K * G.adjMatrix ℚ

theorem lineStar_response_system (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C) :
    LineStarPair G U V₋ (E X) := by
  obtain ⟨s,w,e,f⟩ := lineStar_response_factor h p.1
  refine ⟨e,f,fun i => ⟨(lineStarCompanion_mode h p.1).response_diag i,
    (lineStarForm_mode h p.1).response_diag i⟩,fun _ _ => lineStar_response_level h p,s,w,
    periodEdges_close X,fun i => half_off _ (by simp),?_,(lineStar_response_skew h p.1).1⟩
  rw [← lineStarCompanion_weight h p.1]
  exact (lineStarCompanion_mode h p.1).weight_center

lemma LineStarPair.skew_edge (p : LineStarPair G Q N K) (e : G.Adj i j) :
    (A * K) i j = (K * A) i j := by
  have g := congrArg (fun M => M i j) p.skew
  rw [Matrix.sub_apply,Matrix.transpose_apply,Matrix.sub_apply,(p.edge e).1,
    (p.edge e.symm).1,sub_self] at g
  exact sub_eq_zero.mp g.symm

theorem LineStarPair.tips (p : LineStarPair G Q N K) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj i j) (b : G.Adj i k) (c : G.Adj j k) : K j k = K i k := by
  have H := p.skew_edge e
  rw [symm_adj p.weight.1,close_common p.weight (fun _ => p.zero j),
    close_common p.weight (fun _ => p.zero i),triangle_common h e.symm c b,
    triangle_common h e b c,sum_singleton,sum_singleton] at H
  exact H

lemma LineStarPair.merge (p : LineStarPair G Q N K) :
    (Q + N) * A = (3 : ℚ) • Q - (4 : ℚ) • N := by
  rw [Matrix.add_mul,p.positive,p.negative]
  module

lemma LineStarPair.merge_skew (p : LineStarPair G Q N K) :
    (Q + N) * A - A * (Q + N) = (7 : ℚ) • (Q - Qᵀ) := by
  have e := congrArg transpose p.merge
  rw [transpose_mul,adjMatrix_transpose,p.symm.eq,transpose_sub,transpose_smul,transpose_smul] at e
  have H : Nᵀ = Q + N - Qᵀ := by
    have d := p.symm.eq
    rw [transpose_add] at d
    rw [← d]
    abel
  rw [p.merge,e,H]
  module

end Conway99.Correspondence
