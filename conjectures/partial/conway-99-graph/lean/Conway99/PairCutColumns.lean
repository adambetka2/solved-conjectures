module

public import Conway99.PairCutClosure

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k l u v : V} {X Y W : Matrix V V ℚ} {a b c d : V → ℚ}

local notation "A" => G.adjMatrix ℚ
local notation "J" => TriangleForest.onesMatrix V
local notation "R" => pairCutFrame G
local notation "δ" => (fun i : V => (Pi.single i (1 : ℚ) : V → ℚ))
local notation "F" => pairCutForm
local notation "Γ" => pairCutOperator G
local notation "H" => pairCutPair
local notation "E₀" => extendedSquares G ⊓ mixed G
local notation "C₀" => commutator G
local notation "L₊" => pairCutFiber G 33
local notation "O" => Diagonal.across G
local notation "N" => G.neighborFinset
local notation "U" => advances G

variable {B D S T : Finset V} {x y z a₁ a₂ b₁ b₂ : V}
local notation "P" => pairCutPinned G
local notation "d₊" => fun S : Finset V => finrank ℚ (pairCutPinned G S)

def pairCutRead (S : Finset V) : Matrix V V ℚ →ₗ[ℚ] (↥S → V → ℚ) where
  toFun X y := X y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pairCutRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :=
  finrank ℚ ((pairCutFiber G 33).map (pairCutRead S))

theorem pairCut_read_exact (S : Finset V) : pairCutRank G S + d₊ S = finrank ℚ (L₊) := by
  have t : P S = (L₊) ⊓ LinearMap.ker (pairCutRead S) := by
    refine le_antisymm ?_ ?_
    · intro X p
      exact ⟨p.1,LinearMap.mem_ker.mpr (funext fun i => funext (p.2 _ i.property))⟩
    intro X p
    have d : pairCutRead S X = 0 := p.2
    exact ⟨p.1,fun i m j => congrFun (congrFun d ⟨i,m⟩) j⟩
  have z := restrict_rank (L₊) (pairCutRead S)
  rw [← t] at z
  exact z

lemma pairCut_read_first (h : G.IsSRGWith 99 14 1 2) (i : V) :
    pairCutRank G {i} ≤ 83 := by
  have d := pairCut_pin_one (G := G) h ∅ i
  change finrank ℚ (P ∅) ≤ 83 + finrank ℚ (P {i}) at d
  rw [pairCut_pinned_empty] at d
  have a := pairCut_read_exact (G := G) {i}
  dsimp only at a
  omega

lemma pairCut_read_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj i u) :
    pairCutRank G {u,i} ≤ 153 := by
  have a := pairCut_pin_edge h e.symm (show i ∈ ({i} : Finset V) by simp)
  have d := pairCut_read_first h i
  have c := pairCut_read_exact (G := G) {i}
  have z := pairCut_read_exact (G := G) {u,i}
  dsimp only at a c z
  omega

theorem pairCut_read_path (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) :
    pairCutRank G {j,u,i} ≤ 222 := by
  have a := pairCut_pin_path h q.rot.rot.rev
    (show u ∈ ({u,i} : Finset V) by simp) (by simp)
  have d := pairCut_read_edge h q.2.2.1
  have c := pairCut_read_exact (G := G) {u,i}
  have z := pairCut_read_exact (G := G) {j,u,i}
  dsimp only at a c z
  omega

theorem pairCut_read_square (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v) :
    pairCutRank G {v,j,u,i} ≤ 279 := by
  have a := pairCut_pin_close h q.rot.rot.rot
    (show i ∈ ({j,u,i} : Finset V) by simp) (by simp) (by simp)
  have d := pairCut_read_path h q
  have c := pairCut_read_exact (G := G) {j,u,i}
  have z := pairCut_read_exact (G := G) {v,j,u,i}
  dsimp only at a c z
  omega

theorem pairCut_path_test (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (t : 222 - pairCutRank G {j,u,i} ≤ 3) : 450 ≤ finrank ℚ (squareSpace G) := by
  have a := pairCut_dimension h
  have b := pairCut_read_exact (G := G) {j,u,i}
  have c := pairCut_read_path h q
  omega

theorem pairCut_square_test (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (t : finrank ℚ (P {v,j,u,i}) ≤ 40) : finrank ℚ (squareSpace G) ≤ 550 := by
  have a := pairCut_dimension h
  have b := pairCut_read_exact (G := G) {v,j,u,i}
  have c := pairCut_read_square h q
  dsimp only at b
  omega

theorem pairCut_path_cross (h : G.IsSRGWith 99 14 1 2) (q : circuit G i u j v)
    (t : finrank ℚ (P {j,u,i}) + 4 ≤ 222 - pairCutRank G {j,u,i}) :
    finrank ℚ (squareSpace G) < 450 := by
  have a := pairCut_dimension h
  have b := pairCut_read_exact (G := G) {j,u,i}
  have c := pairCut_read_path h q
  dsimp only at b
  omega

end Conway99.Correspondence
