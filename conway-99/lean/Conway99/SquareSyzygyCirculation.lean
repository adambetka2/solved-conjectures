module

public import Conway99.SquareSyzygyContraction
public import Conway99.ParallelModes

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

lemma squareSyzygy_sum_rows (W : Matrix V V ℚ) (e : G.Adj x y)
    (a : G.Adj x z) (b : G.Adj y z) :
    ∑ i ∈ exterior G x y z, W y i = (W * A) y x - W y y - W y z := by
  rw [sum_exterior _ e a b.ne,_root_.SimpleGraph.adjMatrix_mulVec_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply]

lemma squareSyzygy_edge (h : G.IsSRGWith 99 14 1 2) (s : W.IsSymm)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    2 * ((π₀) W * A) x y =
      (W * A) x y - W x x - W x z - ((W * A) y x - W y y - W y z) := by
  let c : G.Dart := ⟨(x,y),e⟩
  have p : Opposed G ((π₀) W) := (sign_proj h).map_mem _
  rw [← p.exterior_sum e.symm b a,← squareSyzygy_sum_rows W e.symm b a,
    ← squareSyzygy_sum_rows W e a b,← parallel_sum_snd (a:=c) h a b,
    ← parallel_sum_snd (a:=c) h a b,← parallel_sum (a:=c) h a b,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d t => ?_
  have q : circuit G x y d.snd d.fst :=
    square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp t)
  rw [sign_circuit h W q,s.apply x d.snd,s.apply y d.fst]
  ring

lemma squareSyzygy_eigen_circuit (h : G.IsSRGWith 99 14 1 2) (s : W.IsSymm)
    {r : ℚ} (f : W * A = r • W)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    ((π₀) W * A) x y + ((π₀) W * A) y z + ((π₀) W * A) z x = 0 := by
  have v := squareSyzygy_edge h s e a b
  have u := squareSyzygy_edge h s b e.symm a.symm
  have t := squareSyzygy_edge h s a.symm b.symm e
  rw [f,Matrix.smul_apply,Matrix.smul_apply,s.apply x y] at v
  rw [f,Matrix.smul_apply,Matrix.smul_apply,s.apply y z] at u
  rw [f,Matrix.smul_apply,Matrix.smul_apply,s.apply x z] at t
  linarith only [v,u,t,s.apply x y,s.apply x z,s.apply y z]

theorem squareSyzygy_circulation (h : G.IsSRGWith 99 14 1 2) (u : W ∈ U)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (W * A) x y + (W * A) y z + (W * A) z x = 0 := by
  obtain ⟨X,⟨D,s,rfl⟩,Y,⟨N,t,rfl⟩,rfl⟩ := Submodule.mem_sup.mp u
  obtain ⟨d,_,_,f⟩ := far_mode_iff.mp s
  obtain ⟨n,g⟩ := negative_iff_block.mp t
  rw [Matrix.add_mul,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply]
  linarith only [squareSyzygy_eigen_circuit h d f e a b,
    squareSyzygy_eigen_circuit h n g e a b]

end Conway99.Correspondence
