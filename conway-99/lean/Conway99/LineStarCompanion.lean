module

public import Conway99.LineStarAngleSums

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

def lineStarCompanion (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) := (7 : ℚ) • LinearMap.id - lineStarForm G

omit [DecidableEq V] in
lemma lineStarCompanion_apply (X : Matrix V V ℚ) :
    lineStarCompanion G X = (4 : ℚ) • X + X * A := by
  change (7 : ℚ) • X - ((3 : ℚ) • X - X * A) = (4 : ℚ) • X + X * A
  module

lemma lineStarForm_mode (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    LineStarMode G (-4) (F X) :=
  ⟨lineStarForm_symm h p,lineStarForm_diag h p,lineStarForm_eigen h p⟩

lemma lineStarCompanion_mode (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    LineStarMode G 3 (lineStarCompanion G X) := by
  rw [lineStarCompanion_apply]
  have z := (dual_iff h).mp p.1.1
  refine ⟨(z.1.smul _).add (dual_product_symm h p.1.1),fun i => ?_,?_⟩
  · rw [Matrix.add_apply,Matrix.smul_apply,z.2.1,dual_product_diag h p.1.1,smul_zero,add_zero]
  · rw [Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,adjMatrix_sq_rat h]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      centered_rows h p.1,smul_zero]
    module

lemma lineStarPeriod_far (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) : W X = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  by_cases a : G.Adj i j
  · have z := ((dual_iff h).mp p.1.1).2.2.1
    rw [half_edge _ a,z a,z a.symm]
    ring
  exact half_off _ a

lemma lineStarCompanion_weight (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    W (lineStarCompanion G X) = E X := by
  rw [lineStarCompanion_apply,map_add,map_smul,lineStarPeriod_far h p,smul_zero,zero_add]
  rfl

lemma lineStarForm_weight (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    W (F X) = -E X := by
  change W ((3 : ℚ) • X - X * A) = -E X
  rw [map_sub,map_smul,lineStarPeriod_far h p,smul_zero,zero_sub]
  rfl

lemma lineStarPeriod_tips (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C) :
    lineStarLevel G (X * A) := by
  intro i j k a b c
  rw [(dual_product_symm h p.1.1.1).apply k j,((closed_period_iff h).mp p).2 c.symm a b.symm]

lemma lineStarCompanion_level (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C) :
    lineStarLevel G (lineStarCompanion G X) := by
  intro i j k a b c
  have z := ((dual_iff h).mp p.1.1.1).2.2.1
  simp only [lineStarCompanion_apply,Matrix.add_apply,Matrix.smul_apply,z a,z b,
    lineStarPeriod_tips h p a b c]

lemma lineStarForm_level (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C) :
    lineStarLevel G (F X) := by
  intro i j k a b c
  rw [lineStarForm_edge h p.1 a,lineStarForm_edge h p.1 b,lineStarPeriod_tips h p a b c]

end Conway99.Correspondence
