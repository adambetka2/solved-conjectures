module

public import Conway99.SquareSyzygyNeighborLoss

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

noncomputable def squareSyzygyActive (S : Submodule ℚ (Matrix V V ℚ)) (x : V) : Finset V := by
  classical
  exact univ.filter fun y => ∃ Z ∈ S, Z x y ≠ 0

def squareSyzygyNonzero (f : V → ℚ) : Finset V := univ.filter fun j => f j ≠ 0

def SquareSyzygyDistance (S : Submodule ℚ (Matrix V V ℚ)) (d : ℕ) :=
  ∀ Z ∈ S, ∀ i, Z i ≠ 0 → d ≤ (squareSyzygyNonzero (Z i)).card

local notation "𝓙" => squareSyzygyActive (V:=V)

omit [DecidableEq V] in
lemma SquareSyzygyDistance.mono {d : ℕ} (p : SquareSyzygyDistance S d) (a : T ≤ S) :
    SquareSyzygyDistance T d := fun Z b => p Z (a b)

omit [DecidableEq V] in
lemma squareSyzygy_active : j ∈ (𝓙) S x ↔ ∃ Z ∈ S, Z x j ≠ 0 := by
  classical
  simp [squareSyzygyActive]

omit [DecidableEq V] in
lemma squareSyzygy_nonzero {f : V → ℚ} : j ∈ squareSyzygyNonzero f ↔ f j ≠ 0 := by
  simp [squareSyzygyNonzero]

omit [DecidableEq V] in
theorem squareSyzygy_row_support (S : Submodule ℚ (Matrix V V ℚ)) (x : V) :
    (𝓑) S x ≤ ((𝓙) S x).card := by
  let R := S.map ((𝓡) x)
  let f := pairCutPointEval ((𝓙) S x)
  have t : R ⊓ LinearMap.ker f = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨Z,b,rfl⟩,d⟩
    rw [Submodule.mem_bot]
    funext j
    by_contra v
    exact v (congrFun (LinearMap.mem_ker.mp d) ⟨j,squareSyzygy_active.mpr ⟨Z,b,v⟩⟩)
  have s := restrict_rank R f
  rw [t,finrank_bot,add_zero] at s
  change finrank ℚ R ≤ _
  rw [← s]
  exact (R.map f).finrank_le.trans_eq (by rw [finrank_pi,Fintype.card_coe])

theorem squareSyzygy_support_distance {d : ℕ} (p : SquareSyzygyDistance S d)
    (u : 0 < (𝓑) S x) :
    d + (𝓑) S x ≤ ((𝓙) S x).card + 1 := by
  let R := S.map ((𝓡) x)
  have c := squareSyzygy_row_support S x
  obtain ⟨H,a,b⟩ := exists_subset_card_eq
    (show (𝓑) S x - 1 ≤ ((𝓙) S x).card by omega)
  let f := pairCutPointEval H
  have t := restrict_rank R f
  have m := (R.map f).finrank_le
  rw [finrank_pi,Fintype.card_coe,b] at m
  have e : R ⊓ LinearMap.ker f ≠ ⊥ := by
    intro w
    rw [w,finrank_bot] at t
    change _ + 0 = (𝓑) S x at t
    omega
  obtain ⟨_,⟨⟨Z,k,rfl⟩,q⟩,n⟩ := Submodule.ne_bot_iff _ |>.mp e
  have r : squareSyzygyNonzero (Z x) ⊆ (𝓙) S x \ H := by
    intro j v
    have l := squareSyzygy_nonzero.mp v
    exact mem_sdiff.mpr ⟨squareSyzygy_active.mpr ⟨Z,k,l⟩,
      fun y => l (congrFun (LinearMap.mem_ker.mp q) ⟨j,y⟩)⟩
  have s := (p Z k x n).trans (card_le_card r)
  rw [card_sdiff_of_subset a,b] at s
  omega

end Conway99.Correspondence
