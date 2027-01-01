module

public import Conway99.SquareSyzygyExteriorRanks

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
open scoped Classical
local notation "W₀" => squareSyzygyOuterNodes G 0 0
local notation "R₀" => squareSyzygyRootPairs G 0 0
local notation "L₀" => SquareSyzygyLevel G 0 0
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

local notation "Σ₀" => squareSyzygyExteriorSquares G
local notation "Ω" => (↥(W₀) → ℚ)
local notation "𝓜" => squareSpace G

local notation "δ₀" => squareSyzygyExteriorPad G
local notation "P₀" => squareSyzygyExteriorRead G
local notation "T₀" => squareSyzygyExteriorMove G

local notation "m₀" => finrank ℚ (squareSpace G)
local notation "𝓟" => LinearMap.piMap (squareSyzygyExteriorRead G)

variable {S : Finset V}
local notation "G₀" => squareSyzygyGradient G
local notation "F₀" => squareSyzygyExteriorFlat G
local notation "E₀" => squareSyzygyExteriorLocal G
local notation "C₀" => squareSyzygyExteriorChange G
local notation "B₀" => squareSyzygyExteriorLoss G

open TriangleForest
local notation "𝓧" => squareSyzygyExteriorFields G
local notation "A" => G.adjMatrix ℚ
local notation "π₀" => projF G
local notation "𝓕" => eigenspaceF G
local notation "𝓔" => eigenspaceE G

variable {h : G.IsSRGWith 99 14 1 2}

local notation "𝓚" => LinearMap.ker (squareSyzygyExteriorRoot h)

noncomputable def squareSyzygyExteriorColumn (h : G.IsSRGWith 99 14 1 2) (x : V) :=
  LinearMap.pi (squareSyzygyExteriorAt h x)

theorem squareSyzygy_exterior_column_cost (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ (LinearMap.range (squareSyzygyExteriorColumn h x)) ≤ 4200 := by
  have b (i : V) : finrank ℚ (LinearMap.range (squareSyzygyExteriorAt h x i)) +
      (if i = x then 43 else 0) + (if G.Adj x i then 1 else 0) ≤ 43 := by
    have d := squareSyzygy_exterior_at_rank h x i
    by_cases q : i = x
    · subst i
      simp only [↓reduceIte] at d
      simp [d]
    by_cases e : G.Adj x i
    · simp [q,e,e.symm] at d ⊢
      omega
    simpa [q,e,show ¬ G.Adj i x from fun a => e a.symm] using d
  have a := sum_le_sum (s:=univ) fun i _ => b i
  have c : ∑ i, (if G.Adj x i then (1:ℕ) else 0) = 14 := by
    rw [← card_filter,← _root_.SimpleGraph.neighborFinset_eq_filter,
      _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
  rw [sum_add_distrib,sum_add_distrib,c,sum_ite_eq',ite_eq_left (mem_univ _),
    sum_const,card_univ,h.card,smul_eq_mul] at a
  exact (squareSyzygy_exterior_joint (squareSyzygyExteriorAt h x)).trans (by omega)

noncomputable def squareSyzygyExteriorPins (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  LinearMap.pi fun x : ↥H => squareSyzygyExteriorColumn h x.val

noncomputable def squareSyzygyExteriorPinned (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :=
  finrank ℚ (LinearMap.ker (squareSyzygyExteriorPins h H))

theorem squareSyzygy_exterior_pins (Y : ↥(𝓚)) :
    Y ∈ LinearMap.ker (squareSyzygyExteriorPins h H) ↔
      ∀ x ∈ H, ∀ i, (Y.val.val i).val x ∈ eigenspaceE G := by
  constructor
  · intro p x m i
    apply (squareSyzygy_exterior_project_zero h _ x).mp
    exact congrFun (congrFun (LinearMap.mem_ker.mp p) ⟨x,m⟩) i
  intro p
  apply LinearMap.mem_ker.mpr
  funext x i
  exact (squareSyzygy_exterior_project_zero h _ x.val).mpr (p _ x.property i)

end Conway99.Correspondence
