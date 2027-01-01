module

public import Conway99.LineStarAngles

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

omit [DecidableEq V] in
lemma LineStarMode.neighbors (p : LineStarMode G t Y) (i x : V) :
    ∑ j ∈ G.neighborFinset x, Y i j = t * Y i x := by
  rw [← _root_.SimpleGraph.mul_adjMatrix_apply,p.eigen,Matrix.smul_apply,smul_eq_mul]

omit [DecidableEq V] in
lemma LineStarMode.angle_total (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (e : t = 3 ∨ t = -4) (x i : V) :
    ∑ j ∈ G.neighborFinset x, α t Y x i j = (t - 2) * Y i x := by
  have E : ∑ j ∈ G.neighborFinset x, Y j x = 0 := by
    refine (sum_congr rfl fun j _ => p.symm.apply x j).trans ?_
    rw [p.neighbors,p.diag,mul_zero]
  simp only [lineStarAngle,sum_sub_distrib,← mul_sum,sum_add_distrib,p.neighbors,E,
    sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,nsmul_eq_mul]
  rcases e with rfl | rfl <;> norm_num <;> ring

theorem LineStarMode.angle_margin (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (e : t = 3 ∨ t = -4) (q : lineStarLevel G Y)
    (a : G.Adj x i) (b : G.Adj x j) (c : G.Adj i j) :
    ∑ k ∈ ((G.neighborFinset x).erase i).erase j, α t Y x i k = 0 := by
  have k : i ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr a
  have l : j ∈ (G.neighborFinset x).erase i :=
    mem_erase.mpr ⟨c.ne.symm,(G.mem_neighborFinset _ _).mpr b⟩
  have H := p.angle_total h e x i
  have s : Y i x = Y j x := by rw [q a.symm b c.symm,p.symm.apply x j]
  have z : Y i j = Y j x := q c b.symm a
  rw [← add_sum_erase _ _ k,← add_sum_erase _ _ l] at H
  rw [lineStarAngle,lineStarAngle,p.diag,z,s] at H
  linarith

end Conway99.Correspondence
