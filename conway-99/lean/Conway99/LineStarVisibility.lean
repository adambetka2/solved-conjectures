module

public import Conway99.LineStarEquivalence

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

def lineStarVisibility (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] (∀ x, Cells.Root G x false → Matrix (Fin 7) (Fin 7) ℚ) :=
  LinearMap.pi fun _ => LinearMap.pi fun r => lineStarArray r 0

def lineStarBlind (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  closedPeriods G ⊓ LinearMap.ker (lineStarVisibility G)

def lineStarPure (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  closedPeriods G ⊓ LinearMap.ker (lineStarForm G)

lemma lineStarVisibility_off (r : R) (n : a ≠ b) :
    lineStarVisibility G X x r a b = lineStarBlock r (F X) a b := by
  change lineStarArray r 0 X a b = _
  rw [lineStarArray_apply,ite_eq_right n,lineStarRaw_apply,zero_mul,add_zero]

theorem lineStarBlind_iff (h : G.IsSRGWith 99 14 1 2) :
    X ∈ lineStarBlind G ↔ X ∈ C ∧ LineStarNegative G (F X) := by
  constructor
  · intro p
    have d := lineStarForm_mode h p.1.1
    refine ⟨p.1,d.symm,d.diag,d.eigen,?_⟩
    intro x r a b e
    rw [← lineStarVisibility_off r e,LinearMap.mem_ker.mp p.2]
    rfl
  · rintro ⟨p,q⟩
    refine ⟨p,LinearMap.mem_ker.mpr ?_⟩
    funext x r
    ext a b
    change lineStarArray r 0 X a b = 0
    by_cases n : a = b
    · subst b
      exact lineStarArray_diag r 0 X a
    rw [lineStarArray_apply,ite_eq_right n,lineStarRaw_apply,zero_mul,add_zero,q.orthogonal r n]

theorem lineStarPure_iff :
    X ∈ lineStarPure G ↔ X ∈ C ∧ X * A = (3 : ℚ) • X := by
  constructor
  · intro p
    exact ⟨p.1,(sub_eq_zero.mp (show (3 : ℚ) • X - X * A = 0 from p.2)).symm⟩
  · rintro ⟨p,q⟩
    exact ⟨p,sub_eq_zero.mpr q.symm⟩

theorem lineStarBlind_frame (h : G.IsSRGWith 99 14 1 2) :
    (lineStarBlind G).map F ≤ lineStarFrame G := by
  rintro Y ⟨X,p,rfl⟩
  exact ((lineStarBlind_iff h).mp p).2

theorem lineStarBlind_kernel (h : G.IsSRGWith 99 14 1 2) :
    lineStarBlind G ⊓ LinearMap.ker (lineStarForm G) = lineStarPure G := by
  refine le_antisymm (fun X p => ⟨p.1.1,p.2⟩) ?_
  intro X p
  refine ⟨(lineStarBlind_iff h).mpr ⟨p.1,?_⟩,p.2⟩
  rw [LinearMap.mem_ker.mp p.2]
  exact (lineStarFrame G).zero_mem

end Conway99.Correspondence
