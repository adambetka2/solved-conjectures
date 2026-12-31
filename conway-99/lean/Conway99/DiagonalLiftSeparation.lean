module

public import Conway99.DiagonalLiftIdentification

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "B" => squareDual G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "D" => bracket G
local notation "C" => commutator G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "F₀" => boundaryTurnExterior G H
local notation "Z₀" => boundaryTurnSquares G H
local notation "r₀" => boundaryTurnOrdered G H

variable {X Y W : Matrix V V ℚ}

local notation "F" => diagonalLiftFaces G
local notation "I₀" => diagonalLiftInactive G H
local notation "U" => diagonalLiftSpace G
local notation "P" => diagonalLiftPart G

variable {L : Finset (Finset V)} {d : Finset V → V × V}

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
  {X₁ X₂ Y₁ Y₂ : Matrix V V R}

local notation "K" => diagonalLiftKernel G H d L

local notation "d₀" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d L n)
local notation "d₁" => fun (n : ℕ) => finrank 𝔽 (diagonalLiftResidues G H d (F₀) n)

variable {X₂' Y₂' W₂' : Matrix V V 𝔽} {w : V × V → 𝔽}

local notation "ι₀" => boundaryTurnEmbedding G H

local notation "F₁" => boundaryTurnExteriorPairs G H
local notation "Z₁" => boundaryTurnExteriorKernel G H

open TriangleForest Diagonal
local notation "A₀" => G.adjMatrix R
local notation "J₀" => Matrix.of (fun _ _ : V => (1 : R))

lemma diagonalLift_square_adj (h : G.IsSRGWith 99 14 1 2) :
    A₀ * A₀ = (12 : R) • (1 : Matrix V V R) + (2 : R) • (J₀) - A₀ := by
  let f := Int.castRingHom R
  have a : f.mapMatrix (Matrix.of (Rigidity.edge G)) = A₀ := by
    ext i j
    simp [f,_root_.SimpleGraph.adjMatrix_apply,Rigidity.edge]
  have b : f.mapMatrix (constantMatrix V) = J₀ := by
    ext i j
    simp [constantMatrix]
  rw [← a,← map_mul,Transport.adj_square h,map_sub,map_add,map_nsmul,map_nsmul,map_one,b]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]
  simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]

lemma diagonalLift_exterior_sum (di : ∀ i, Y₁ i i = 0)
    (ed : ∀ ⦃i j⦄, G.Adj i j → Y₁ i j = 0)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (∑ i ∈ exterior G x y z, Y₁ y i) = (Y₁ * A₀) y x := by
  have m : y ∈ G.neighborFinset x := by simpa using e
  have n : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, exterior]
  have s := sum_erase_add _ (Y₁ y) m
  have t := sum_erase_add _ (Y₁ y) n
  rw [di, add_zero] at s
  rw [ed b, add_zero] at t
  exact t.trans s

lemma diagonalLift_vanish_edge (h : G.IsSRGWith 99 14 1 2) (sy : Y₁.IsSymm)
    (di : ∀ i, Y₁ i i = 0) (ed : ∀ ⦃i j⦄, G.Adj i j → Y₁ i j = 0)
    (sq : ∀ ⦃i u j v⦄, circuit G i u j v → Y₁ i j = Y₁ u v) (e : G.Adj x y) :
    (A₀ * Y₁ - Y₁ * A₀) x y = 0 := by
  obtain ⟨z,i,j⟩ := Diagonal.triangle h e
  let a : G.Dart := ⟨(x,y),e⟩
  have m : (∑ b ∈ (parallel G).neighborFinset a, Y₁ y b.fst) =
      ∑ b ∈ (parallel G).neighborFinset a, Y₁ x b.snd := by
    refine sum_congr rfl fun b k => ?_
    have q : circuit G x y b.snd b.fst :=
      square_iff.mp ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp k)
    exact (sq q).symm
  have c : (Y₁ * A₀) y x = (A₀ * Y₁) x y := by
    change (Y₁ * A₀)ᵀ x y = _
    rw [transpose_mul,sy.eq]
    rw [(show (A₀).IsSymm from G.isSymm_adjMatrix).eq]
  rw [Matrix.sub_apply,sub_eq_zero,← c,← diagonalLift_exterior_sum di ed e i j,
    ← diagonalLift_exterior_sum di ed e.symm j i]
  exact (parallel_sum (a:=a) h i j (Y₁ y)).symm.trans
    (m.trans (parallel_sum_snd (a:=a) h i j (Y₁ x)))

lemma diagonalLift_difference_law (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V R) :
    A₀ * (A₀ * X - X * A₀) + (A₀ * X - X * A₀) * A₀ + (A₀ * X - X * A₀) =
      (2 : R) • (J₀ * X - X * J₀) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc X, diagonalLift_square_adj h, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  module

lemma diagonalLift_sum_law (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V R) :
    A₀ * (A₀ * X + X * A₀ + X) - (A₀ * X + X * A₀ + X) * A₀ =
      (2 : R) • (J₀ * X - X * J₀) := by
  rw [← diagonalLift_difference_law h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A₀ X A₀]
  abel

end Conway99.Correspondence
