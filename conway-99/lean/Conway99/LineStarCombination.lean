module

public import Conway99.LineStarFactors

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

lemma lineStarPeriod_exchange (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) : σ X = X := by
  ext i j
  by_cases a : j ∈ Diagonal.across G i
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    obtain ⟨s,_,_,f,_⟩ := (dual_iff h).mp p.1.1
    rw [exchange_entry h s q,f q]
  exact lineStar_exchange_close X a

theorem lineStar_response_fixed (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    σ ((2 : ℚ) • U - (5 : ℚ) • V₋) = (2 : ℚ) • U - (5 : ℚ) • V₋ := by
  have E₀ : D X = (7 : ℚ) • X - F X := rfl
  rw [map_sub,map_smul,map_smul,(lineStarCompanion_mode h p).exchange_identity h,
    (lineStarForm_mode h p).exchange_identity h,E₀,map_sub (exchangeDiagonals G),
    map_smul (exchangeDiagonals G),lineStarPeriod_exchange h p]
  module

theorem lineStar_response_factor (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P) :
    (U + V₋).IsSymm ∧ σ ((2 : ℚ) • U - (5 : ℚ) • V₋) = (2 : ℚ) • U - (5 : ℚ) • V₋ ∧
      U * A = (3 : ℚ) • U ∧ V₋ * A = (-4 : ℚ) • V₋ := by
  exact ⟨by rw [lineStar_response_sum h p]; exact (lineStarCore_symm h p).smul _,
    lineStar_response_fixed h p,(lineStarCompanion_mode h p).response_eigen h (Or.inl rfl),
    (lineStarForm_mode h p).response_eigen h (Or.inr rfl)⟩

theorem lineStar_response_pair_zero (h : G.IsSRGWith 99 14 1 2) (p : X ∈ P)
    (e : U = 0) (f : V₋ = 0) : X = 0 := by
  have H := lineStar_response_sum h p
  rw [e,f,add_zero] at H
  exact lineStarCore_faithful h p ((smul_eq_zero.mp H.symm).resolve_left (by norm_num))

lemma lineStar_response_level (h : G.IsSRGWith 99 14 1 2) (p : X ∈ C)
    (e : G.Adj i j) : U i j = 0 ∧ V₋ i j = 0 :=
  ⟨(lineStarCompanion_mode h p.1).response_edge h (lineStarCompanion_level h p) e,
   (lineStarForm_mode h p.1).response_edge h (lineStarForm_level h p) e⟩

end Conway99.Correspondence
