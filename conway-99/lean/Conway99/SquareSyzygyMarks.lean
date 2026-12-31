module

public import Conway99.SquareSyzygyWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Θ" => squareSyzygyCorrect G
local notation "Δ" => squareSyzygyPath G

local notation "D₀" => Face G → ℚ × ℚ × ℚ

def squareSyzygyMarks (C : Corners G) (f : Face G → ℚ × ℚ × ℚ)
    (t : Face G) (i : V) : ℚ :=
  if i = C.x t then (f t).1 else if i = C.y t then (f t).2.1 else (f t).2.2

noncomputable def squareSyzygyEdges (h : G.IsSRGWith 99 14 1 2) (C : Corners G)
    (f : Face G → ℚ × ℚ × ℚ) : Matrix V V ℚ :=
  Matrix.of fun i j => if e : G.Adj i j then
    squareSyzygyMarks C f (squareSyzygyFace h e) i +
    squareSyzygyMarks C f (squareSyzygyFace h e) j else 0

lemma squareSyzygy_edges (h : G.IsSRGWith 99 14 1 2) (C : Corners G) (f : D₀)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) {s : Face G} (t : s.val = {x,y,z}) :
    squareSyzygyEdges h C f x y = squareSyzygyMarks C f s x + squareSyzygyMarks C f s y := by
  rw [squareSyzygyEdges,Matrix.of_apply,dite_eq_left e,squareSyzygy_face h e a b t]

lemma squareSyzygy_edges_zero (h : G.IsSRGWith 99 14 1 2) (C : Corners G) (f : D₀)
    (e : ¬ G.Adj i j) : squareSyzygyEdges h C f i j = 0 := dite_eq_right e

lemma squareSyzygy_edges_symm (h : G.IsSRGWith 99 14 1 2) (C : Corners G) (f : D₀) :
    (squareSyzygyEdges h C f).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases e : G.Adj i j
  · obtain ⟨k,a,b⟩ := Diagonal.triangle h e
    let s : Face G := ⟨{i,j,k},_root_.SimpleGraph.mem_cliqueFinset_iff.mpr
      (_root_.SimpleGraph.is3Clique_triple_iff.mpr ⟨e,a,b⟩)⟩
    rw [squareSyzygy_edges h C f e a b (s:=s) rfl,
      squareSyzygy_edges h C f e.symm b a (s:=s) (by change ({i,j,k} : Finset V) = _; rw [insert_comm]),
      add_comm]
  rw [squareSyzygy_edges_zero h C f e,squareSyzygy_edges_zero h C f (fun w => e w.symm)]

lemma squareSyzygy_mark (h : G.IsSRGWith 99 14 1 2) (C : Corners G) (f : D₀)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) {s : Face G} (t : s.val = {x,y,z}) :
    (Θ) x y z (squareSyzygyWeight G (squareSyzygyEdges h C f)) = squareSyzygyMarks C f s z := by
  rw [squareSyzygy_correct_weight h (squareSyzygy_edges_symm h C f)
      (fun _ _ d => squareSyzygy_edges_zero h C f d) e a b,
    squareSyzygy_edges h C f e a b t,
    squareSyzygy_edges h C f a e b.symm (s:=s) (by rw [t,pair_comm y z]),
    squareSyzygy_edges h C f b e.symm a.symm (s:=s)
      (by rw [t]; ext i; simp only [mem_insert,mem_singleton]; tauto)]
  ring

noncomputable def squareSyzygyThree (C : Corners G) :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] (Face G → ℚ × ℚ × ℚ) :=
  LinearMap.pi fun s =>
    (squareSyzygyCorrect G (C.y s) (C.z s) (C.x s)).prod
      ((squareSyzygyCorrect G (C.z s) (C.x s) (C.y s)).prod
        (squareSyzygyCorrect G (C.x s) (C.y s) (C.z s)))

theorem squareSyzygy_three_surjective (h : G.IsSRGWith 99 14 1 2) (C : Corners G) :
    Function.Surjective (squareSyzygyThree C) := by
  intro f
  refine ⟨squareSyzygyWeight G (squareSyzygyEdges h C f),?_⟩
  funext s
  obtain ⟨e,a,b⟩ := C.sides s
  have t : s.val = {C.y s,C.z s,C.x s} := by
    rw [C.points]; ext i; simp only [mem_insert,mem_singleton]; tauto
  have u : s.val = {C.z s,C.x s,C.y s} := by
    rw [C.points]; ext i; simp only [mem_insert,mem_singleton]; tauto
  simp only [squareSyzygyThree,LinearMap.pi_apply,LinearMap.prod_apply,Function.prod]
  rw [squareSyzygy_mark h C f b e.symm a.symm t,squareSyzygy_mark h C f a.symm b.symm e u,
    squareSyzygy_mark h C f e a b (C.points s)]
  simp [squareSyzygyMarks,e.ne.symm,a.ne.symm,b.ne.symm]

end Conway99.Correspondence
