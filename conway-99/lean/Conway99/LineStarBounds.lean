module

public import Conway99.LineStarReadings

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

variable (roots : ∀ x, Cells.Root G x false) (s : V → ℚ) (U : Finset V)
local notation "L" => lineStarViews roots s U
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "k₀" => finrank ℚ (edgeKernel G)
local notation "u₀" => finrank ℚ (LinearMap.range L)
local notation "z₀" => finrank ℚ (LinearMap.ker L)
local notation "r₀" => finrank ℚ (Submodule.map (periodLoads G) (periodSpace G))

theorem lineStarViews_zero (X : ↥C) :
    L X = 0 ↔ ∀ x ∈ U, ∀ a b, lineStarArray (roots x) (s x) X.1 a b = 0 := by
  constructor
  · intro h x hx a b
    have e := congrArg (fun f : ↥U → ↥(LinearMap.ker lineStarMargins) =>
      (f ⟨x,hx⟩).1 s(a,b)) h
    exact e
  · intro h
    funext x
    apply Subtype.ext
    funext p
    induction p using Sym2.ind with
    | _ a b => exact h x x.2 a b

theorem lineStar_balance (h : G.IsSRGWith 99 14 1 2) :
    m₀ + k₀ = 298 + r₀ + u₀ + z₀ := by
  rw [surface_square_identity h,← LinearMap.finrank_range_add_finrank_ker L]
  omega

theorem lineStar_upper (h : G.IsSRGWith 99 14 1 2) :
    m₀ + k₀ ≤ 396 + 14 * U.card + z₀ := by
  have a := closed_square_bound h
  have b := LinearMap.finrank_range_add_finrank_ker L
  have c := lineStarViews_rank roots s U
  omega

theorem lineStar_lower (h : G.IsSRGWith 99 14 1 2)
    (r₁ : 152 + k₀ ≤ r₀ + u₀) : 450 ≤ m₀ := by
  have a := lineStar_balance roots s U h
  omega

theorem lineStar_cap (h : G.IsSRGWith 99 14 1 2)
    (e : 14 * U.card + z₀ ≤ 154 + k₀) : m₀ ≤ 550 := by
  have a := lineStar_upper roots s U h
  omega

theorem lineStar_eleven (h : G.IsSRGWith 99 14 1 2)
    (d₀ : U.card ≤ 11) (e : Function.Injective L) : m₀ + k₀ ≤ 550 := by
  have a := lineStar_upper roots s U h
  rw [LinearMap.ker_eq_bot.mpr e,finrank_bot] at a
  omega

theorem lineStar_three (h : G.IsSRGWith 99 14 1 2)
    (d₀ : U.card ≤ 3) (e : Function.Injective L) : m₀ + k₀ ≤ 438 := by
  have a := lineStar_upper roots s U h
  rw [LinearMap.ker_eq_bot.mpr e,finrank_bot] at a
  omega

end Conway99.Correspondence
