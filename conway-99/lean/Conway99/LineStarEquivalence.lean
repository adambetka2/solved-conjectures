module

public import Conway99.LineStarMerge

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

def lineStarFactors (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℚ →ₗ[ℚ] Matrix V V ℚ × Matrix V V ℚ :=
  ((lineStarResponse G 3).comp (lineStarCompanion G)).prod
    ((lineStarResponse G (-4)).comp (lineStarForm G))

def lineStarPairs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (closedPeriods G).map (lineStarFactors G)

omit [DecidableEq V] in
lemma lineStarFactors_apply :
    lineStarFactors G X = (U,V₋) := rfl

theorem LineStarPair.recover (p : LineStarPair G Q N K) (h : G.IsSRGWith 99 14 1 2) :
    ∃ X ∈ C, lineStarFactors G X = (Q,N) ∧ E X = K := by
  let Z := Q + N + (7 : ℚ) • K
  let Y := (1 / 10 : ℚ) • (Z * A - Z)
  have f : Y ∈ C ∧ Y₀ Y = Q + N ∧ E Y = (7 : ℚ) • K := ((p.lift h).inverse h)
  let X := (1 / 7 : ℚ) • Y
  have g : X ∈ C := (closedPeriods G).smul_mem _ f.1
  have d : Y₀ X = (1 / 7 : ℚ) • (Q + N) := by
    unfold X
    rw [map_smul,f.2.1]
  refine ⟨X,g,?_,?_⟩
  · rw [lineStarFactors_apply,lineStar_response_positive h g.1,lineStar_response_negative h g.1,
      d,Matrix.smul_mul,p.merge]
    exact Prod.ext (by dsimp; module) (by dsimp; module)
  · change E ((1 / 7 : ℚ) • Y) = K
    rw [map_smul,f.2.2]
    module

theorem lineStarPairs_iff (h : G.IsSRGWith 99 14 1 2) :
    (Q,N) ∈ lineStarPairs G ↔ ∃ K, LineStarPair G Q N K := by
  constructor
  · rintro ⟨X,p,e⟩
    rw [lineStarFactors_apply,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨_,lineStar_response_system h p⟩
  · rintro ⟨K,p⟩
    obtain ⟨X,q,e,_⟩ := p.recover h
    exact ⟨X,q,e⟩

theorem lineStarPairs_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (lineStarPairs G) = finrank ℚ (closedPeriods G) := by
  have e := restrict_rank (closedPeriods G) (lineStarFactors G)
  have f : C ⊓ LinearMap.ker (lineStarFactors G) = ⊥ := by
    refine eq_bot_iff.mpr fun X p => ?_
    have d := LinearMap.mem_ker.mp p.2
    exact lineStar_response_pair_zero h p.1.1 (congrArg Prod.fst d) (congrArg Prod.snd d)
  rw [f,finrank_bot,add_zero] at e
  exact e

theorem lineStarPairs_balance (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) =
      298 + finrank ℚ ((periodSpace G).map (periodLoads G)) + finrank ℚ (lineStarPairs G) := by
  rw [lineStarPairs_dimension h,surface_square_identity h]

end Conway99.Correspondence
