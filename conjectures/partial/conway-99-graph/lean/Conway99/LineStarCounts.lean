module

public import Conway99.LineStarVisibility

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

theorem lineStarPure_mode (h : G.IsSRGWith 99 14 1 2) :
    X ∈ lineStarPure G ↔ X ∈ farMode G 3 ∧ σ X = X := by
  rw [lineStarPure_iff]
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨s,d,a,_⟩ := (dual_iff h).mp p.1.1.1
    exact ⟨far_mode_iff.mpr ⟨s,d,a,q⟩,lineStarPeriod_exchange h p.1⟩
  · rintro ⟨p,q⟩
    obtain ⟨s,d,a,t⟩ := far_mode_iff.mp p
    have c := (far_mode_shift p).2
    rw [commutator_apply] at c
    refine ⟨quiet_closed h ((quiet_iff h).mpr
      ⟨(dual_iff h).mpr ⟨s,d,a,?_,sub_eq_zero.mp c⟩,?_⟩),t⟩
    · intro i u j v w
      exact (congrArg (fun M => M i j) q.symm).trans (exchange_entry h s w)
    · intro i j e
      rw [t,Matrix.smul_apply,a e,smul_zero]

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "k₀" => finrank ℚ (edgeKernel G)
local notation "u₀" => finrank ℚ (Submodule.map (lineStarVisibility G) (closedPeriods G))
local notation "a₀" => finrank ℚ (lineStarPure G)
local notation "b₀" => finrank ℚ (Submodule.map (lineStarForm G) (lineStarBlind G))
local notation "s₀" => finrank ℚ (lineStarFrame G)
local notation "r₀" => finrank ℚ (Submodule.map (periodLoads G) (periodSpace G))

theorem lineStarVisibility_balance (h : G.IsSRGWith 99 14 1 2) :
    m₀ + k₀ = 298 + r₀ + u₀ + a₀ + b₀ := by
  have v := restrict_rank (closedPeriods G) (lineStarVisibility G)
  have f := restrict_rank (lineStarBlind G) (lineStarForm G)
  rw [lineStarBlind_kernel h] at f
  change u₀ + finrank ℚ (lineStarBlind G) = finrank ℚ (closedPeriods G) at v
  rw [surface_square_identity h,← v,← f]
  omega

theorem lineStarVisibility_bounds (h : G.IsSRGWith 99 14 1 2) :
    298 + r₀ + u₀ + a₀ ≤ m₀ + k₀ ∧ m₀ + k₀ ≤ 298 + r₀ + u₀ + a₀ + s₀ := by
  rw [lineStarVisibility_balance h]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Submodule.finrank_mono (lineStarBlind_frame h)) _⟩

theorem lineStarVisibility_targets (h : G.IsSRGWith 99 14 1 2) :
    (152 + k₀ ≤ r₀ + u₀ + a₀ → 450 ≤ m₀) ∧
    (r₀ + u₀ + a₀ + s₀ ≤ 252 + k₀ → m₀ ≤ 550) := by
  have e := lineStarVisibility_bounds h
  omega

end Conway99.Correspondence
