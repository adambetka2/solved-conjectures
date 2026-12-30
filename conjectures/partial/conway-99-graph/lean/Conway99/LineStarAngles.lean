module

public import Conway99.LineStarExchange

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

def lineStarAngle (t : ℚ) (Y : Matrix V V ℚ) (x i j : V) :=
  (t + 2) * Y i j - (Y i x + Y j x)

lemma LineStarMode.angle (p : LineStarMode G t Y) (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G i u j v) :
    σ (L t Y) i j = lineStarAngle t Y i u v := by
  rw [p.exchange_pair h w,lineStarAngle,p.symm.apply i u,p.symm.apply i v]

lemma LineStarMode.angle_top (p : LineStarMode G t Y)
    (q : lineStarLevel G Y) (r : R) (a : Fin 7) :
    Y (r.pt a false) x = Y (r.pt a true) x := by
  rw [q (r.touch a false).symm (r.touch a true) (lineStar_pair r a).symm,
    p.symm.apply x (r.pt a true)]

lemma LineStarMode.angle_bottom (p : LineStarMode G t Y)
    (q : lineStarLevel G Y) (r : R) (a : Fin 7) :
    Y (r.pt a false) (r.pt a true) = Y (r.pt a false) x := by
  rw [q (lineStar_pair r a) (r.touch a true).symm (r.touch a false),
    p.angle_top q r a]

theorem LineStarMode.angle_cell (p : LineStarMode G t Y) (r : R) (a b : Fin 7) :
    lineStarAngle t Y x (r.pt a false) (r.pt b false) +
      lineStarAngle t Y x (r.pt a false) (r.pt b true) +
      lineStarAngle t Y x (r.pt a true) (r.pt b false) +
      lineStarAngle t Y x (r.pt a true) (r.pt b true) =
      (t + 2) * lineStarBlock r Y a b - (t + 4) *
        (Y (r.pt a false) x + Y (r.pt a true) x + Y (r.pt b false) x + Y (r.pt b true) x) := by
  simp only [lineStarAngle,lineStarBlock_apply,p.diag,p.symm.apply x (r.pt b false),
    p.symm.apply x (r.pt b true)]
  ring

theorem LineStarNegative.angle_cell (p : LineStarNegative G Y) (r : R) (e : a ≠ b) :
    lineStarAngle (-4) Y x (r.pt a false) (r.pt b false) +
      lineStarAngle (-4) Y x (r.pt a false) (r.pt b true) +
      lineStarAngle (-4) Y x (r.pt a true) (r.pt b false) +
      lineStarAngle (-4) Y x (r.pt a true) (r.pt b true) = 0 := by
  rw [p.mode.angle_cell r a b,p.orthogonal r e]
  ring

theorem LineStarNegative.angle_rigid (p : LineStarNegative G Y) (h : G.IsSRGWith 99 14 1 2)
    (q : ∀ ⦃x i j⦄, G.Adj x i → G.Adj x j → i ≠ j → ¬G.Adj i j →
      lineStarAngle (-4) Y x i j = 0) : Y = 0 := by
  refine p.mode.turn_zero h (by norm_num) (p.level h) ?_
  intro i u j v w
  have z := q w.2.2.1 w.2.2.2.2.2.symm w.2.1 (w.rot.missing h)
  rw [lineStarAngle,p.symm.apply i u,p.symm.apply i v] at z
  exact sub_eq_zero.mp z

end Conway99.Correspondence
