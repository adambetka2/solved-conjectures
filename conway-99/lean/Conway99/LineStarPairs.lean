module

public import Conway99.LineStarEdges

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

lemma lineStar_separate (r : R) (n : a ≠ b) (s t : Bool) :
    ¬ G.Adj (r.pt a s) (r.pt b t) := by
  intro e
  have v := Diagonal.unique r.h (r.touch a s) (r.touch a (!s)) (r.flip a s)
    (r.touch b t) e
  exact n (r.inj v).1

lemma lineStarBlock_edges (r : R) (p : X ∈ P) (n : a ≠ b) :
    lineStarBlock r (E X) a b = lineStarLoad r X a + lineStarLoad r X b := by
  have z (i j : V) (w : ¬ G.Adj i j) : E X i j = 0 := half_off _ w
  have y (c : Fin 7) (s : Bool) :=
    period_edges_edge r.h p.1.1 (r.touch c s).symm
  have h := (periodEdges_close (G := G) X).1
  rw [lineStarBlock_apply,z x x (by simp),h.apply (r.pt b false) x,h.apply (r.pt b true) x,
    y,y,y,y,z _ _ (lineStar_separate r n false false),
    z _ _ (lineStar_separate r n false true),z _ _ (lineStar_separate r n true false),
    z _ _ (lineStar_separate r n true true),lineStarLoad_apply,lineStarLoad_apply]
  ring

theorem lineStarCore_array (r : R) (p : X ∈ P) :
    lineStarArray r (-5) X = -lineStarBlock r (Y₀ X) := by
  ext a b
  rw [lineStarArray_apply,Matrix.neg_apply]
  by_cases n : a = b
  · subst b
    rw [ite_eq_left rfl,lineStarBlock_diag r (lineStarCore_symm r.h p) (lineStarCore_diag r.h p),
      lineStarCore_edge r.h p (r.touch a false).symm,lineStarCore_edge r.h p (r.touch a true).symm,
      lineStarCore_edge r.h p (lineStar_pair r a)]
    ring
  · rw [ite_eq_right n,lineStarRaw_apply,lineStarCore_apply,map_sub,Matrix.sub_apply,
      lineStarBlock_edges r p n,show D X = (5 : ℚ) • X - F X from rfl,
      map_sub,map_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring

theorem lineStarCore_cell (r : R) (p : X ∈ P) (a b : Fin 7) :
    lineStarArray r (-5) X a b = -(
      Y₀ X (r.pt a false) (r.pt b false) + Y₀ X (r.pt a false) (r.pt b true) +
      Y₀ X (r.pt a true) (r.pt b false) + Y₀ X (r.pt a true) (r.pt b true)) := by
  rw [lineStarCore_array r p,Matrix.neg_apply,lineStarBlock_apply,lineStarCore_diag r.h p,
    lineStarCore_edge r.h p (r.touch a false).symm,lineStarCore_edge r.h p (r.touch a true).symm,
    lineStarCore_edge r.h p (r.touch b false),lineStarCore_edge r.h p (r.touch b true)]
  ring

end Conway99.Correspondence
