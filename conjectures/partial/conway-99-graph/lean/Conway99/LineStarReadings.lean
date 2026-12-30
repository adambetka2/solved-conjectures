module

public import Conway99.LineStarRank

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

local notation "I₇" => Fin 7
local notation "S₇" => Sym2 (Fin 7) → ℚ

def lineStarRead (r : R) (t : ℚ) : ↥C →ₗ[ℚ] (S₇) where
  toFun X := Sym2.lift ⟨lineStarArray r t X.1,
    fun a b => (lineStarArray_symm r t X.2.1).apply b a⟩
  map_add' X Y := by
    funext p
    induction p using Sym2.ind with
    | _ a b => simp only [Sym2.lift_mk,Pi.add_apply,Submodule.coe_add,map_add,Matrix.add_apply]
  map_smul' c X := by
    funext p
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk,Pi.smul_apply,Submodule.coe_smul,map_smul,Matrix.smul_apply,
        RingHom.id_apply]

lemma lineStarRead_apply (r : R) (t : ℚ) (X : ↥C) (a b : I₇) :
    lineStarRead r t X s(a,b) = lineStarArray r t X.1 a b := rfl

lemma lineStarRead_mem (r : R) (t : ℚ) (X : ↥C) :
    lineStarRead r t X ∈ LinearMap.ker lineStarMargins := by
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · funext i
    exact lineStarArray_diag r t X.1 i
  · funext i
    exact lineStar_zero_sum r t X.2 i

def lineStarSample (r : R) (t : ℚ) : ↥C →ₗ[ℚ] ↥(LinearMap.ker lineStarMargins) :=
  (lineStarRead r t).codRestrict _ (lineStarRead_mem r t)

def lineStarViews (roots : ∀ x, Cells.Root G x false) (t : V → ℚ) (U : Finset V) :
    ↥C →ₗ[ℚ] (↥U → ↥(LinearMap.ker lineStarMargins)) :=
  LinearMap.pi fun i => lineStarSample (roots i) (t i)

theorem lineStarViews_rank (roots : ∀ x, Cells.Root G x false) (t : V → ℚ) (U : Finset V) :
    finrank ℚ (LinearMap.range (lineStarViews roots t U)) ≤ 14 * U.card := by
  refine (Submodule.finrank_le _).trans ?_
  rw [Module.finrank_pi_fintype]
  simp [lineStarMargins_rank,Nat.mul_comm]

end Conway99.Correspondence
