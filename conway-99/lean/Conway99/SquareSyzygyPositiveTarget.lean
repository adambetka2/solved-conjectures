module

public import Conway99.SquareSyzygyPositiveExcess

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset
local notation "𝓙" => squareSyzygyActive (V:=V)
variable {P : Finset V} {f : V → ℚ}
local notation "𝓟" => squareSyzygyPositive (V:=V)
local notation "𝓔" => squareSyzygyPositiveSigns G
local notation "Ω" => eigenspaceE G
variable {r : Cells.Root G x false} {a₀ : Fin 7}
local notation "𝓢" => squareSyzygyPositiveShell G

theorem squareSyzygy_square_rank (h : G.IsSRGWith 99 14 1 2)
    (w : circuit G x u y v) :
    (𝓑) ((𝓢) x) y ≤ finrank ℚ (squareSyzygySquareModes G x u y v) :=
  Submodule.finrank_mono (squareSyzygy_positive_exterior h w)

theorem squareSyzygy_positive_thirteen (h : G.IsSRGWith 99 14 1 2)
    (q : ∀ i ∈ across G x, (𝓑) ((𝓢) x) i ≤ 13) :
    finrank ℚ ((𝓢) x) ≤ 205 ∧ finrank ℚ (𝓔) ≤ 545 := by
  have t := (squareSyzygy_shell_uniform h q).trans_lt squareSyzygy_cost_thirteen
  have u : finrank ℚ ((𝓢) x) < 206 := by
    exact_mod_cast (show (finrank ℚ ((𝓢) x) : ℚ) < 206 by linarith)
  have a := squareSyzygy_positive_anchor h x
  omega

theorem squareSyzygy_thirteen_target (h : G.IsSRGWith 99 14 1 2)
    (q : ∀ i ∈ across G x, (𝓑) ((𝓢) x) i ≤ 13)
    (a : squareSyzygyRootDefect h ≤ 12 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  have b := (squareSyzygy_positive_thirteen h q).1
  apply squareSyzygy_positive_target h (x:=x)
  omega

theorem squareSyzygy_square_obstruction (h : G.IsSRGWith 99 14 1 2)
    (b : 551 ≤ finrank ℚ (M))
    (a : squareSyzygyRootDefect h ≤ 12 + squareSyzygyBlockLoss h univ)
    (x : V) :
    ∃ u y v, circuit G x u y v ∧ 14 ≤ (𝓑) ((𝓢) x) y ∧
      14 ≤ finrank ℚ (squareSyzygySquareModes G x u y v) := by
  have t : ¬∀ i ∈ across G x, (𝓑) ((𝓢) x) i ≤ 13 := by
    intro w
    have d := squareSyzygy_thirteen_target h w a
    omega
  push Not at t
  obtain ⟨y,e,f⟩ := t
  obtain ⟨u,v,w⟩ := circuit_of_across h e
  exact ⟨u,y,v,w,f,le_trans f (squareSyzygy_square_rank h w)⟩

theorem squareSyzygy_recovery_excess (p : SquareSyzygyRootRecovery h)
    (b : 551 ≤ finrank ℚ (M)) (x : V) :
    50 + 4 * squareSyzygyBlockLoss h univ ≤ squareSyzygyShellExcess G x := by
  have a := squareSyzygy_recovery_defect p
  by_contra v
  have c := squareSyzygy_excess_target h (x:=x) (by omega)
  omega

end Conway99.Correspondence
