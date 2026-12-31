module

public import Conway99.BoundaryTurnTriangles

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V}

local notation "𝔽" => ZMod 2
local notation "A" => G.adjMatrix (ZMod 2)
local notation "D" => bracket G
local notation "S" => evenSpace G
local notation "T" => turning G
local notation "I₂" => (evenSpace G ⊓ LinearMap.ker (bracket G - LinearMap.id))
local notation "C₂" => (evenSpace G ⊓ LinearMap.ker (bracket G))
local notation "R" => (balancedPairs G ⊓ LinearMap.ker (bracket G))

variable {X Y : Matrix V V 𝔽} {f g : V → 𝔽}

lemma boundaryTurn_eq_zero :
    T X = 0 ↔ ∀ x u y v, circuit G x u y v → D X x y = D X u v := by
  constructor
  · intro l x u y v q
    have a := congrFun l (x,u,y,v)
    change (if circuit G x u y v then D X x y + D X u v else 0) = 0 at a
    rw [ite_eq_left q] at a
    exact CharTwo.add_eq_zero.mp a
  intro l
  funext p
  change (if circuit G p.1 p.2.1 p.2.2.1 p.2.2.2 then D X _ _ + D X _ _ else 0) = 0
  split
  · next q => rw [l _ _ _ _ q,two_same]
  · rfl

lemma boundaryTurn_bracket (h : G.IsSRGWith 99 14 1 2) (p : X ∈ S) :
    T X = 0 ↔ D X ∈ S := by
  rw [boundaryTurn_eq_zero]
  refine ⟨fun q => ?_,fun q => q.2.2.2⟩
  have far : X ∈ faceChains G := ⟨p.1,p.2.1,fun i j k e f _ =>
    (p.2.2.1 i j e).trans (p.2.2.1 j k f).symm,p.2.2.2⟩
  refine ⟨?_,?_,fun i j e => face_edge h far e,q⟩
  · intro i j
    rw [bracket_value,bracket_value,add_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => p.1 i k)
      (sum_congr rfl fun k _ => p.1 k j)
  intro i
  have b : ∑ k ∈ G.neighborFinset i, X k i = ∑ k ∈ G.neighborFinset i, X i k :=
    sum_congr rfl fun k _ => p.1 k i
  rw [bracket_value,b,two_same]

theorem boundaryTurn_split (h : G.IsSRGWith 99 14 1 2) :
    S ⊓ LinearMap.ker (T) = I₂ ⊔ C₂ := by
  apply le_antisymm
  · rintro X ⟨p,q⟩
    have z := (boundaryTurn_bracket h p).mp (LinearMap.mem_ker.mp q)
    refine Submodule.mem_sup.mpr ⟨D X,⟨z,LinearMap.mem_ker.mpr ?_⟩,X + D X,
      ⟨Submodule.add_mem _ p z,LinearMap.mem_ker.mpr ?_⟩,?_⟩
    · exact sub_eq_zero.mpr (bracket_twice h X)
    · rw [map_add,bracket_twice h,matrix_same]
    · rw [add_left_comm,matrix_same,add_zero]
  refine sup_le ?_ ?_
  · rintro X ⟨p,q⟩
    have z : D X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp q)
    exact ⟨p,LinearMap.mem_ker.mpr ((boundaryTurn_bracket h p).mpr (z.symm ▸ p))⟩
  rintro X ⟨p,q⟩
  refine ⟨p,LinearMap.mem_ker.mpr ((boundaryTurn_bracket h p).mpr ?_)⟩
  rw [LinearMap.mem_ker.mp q]
  exact zero_mem _

noncomputable def boundaryTurnRank (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank (ZMod 2) ((evenSpace G).map (turning G))

noncomputable def boundaryTurnLoss (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  finrank (ZMod 2) (paritySpace G) - finrank ℚ (squareSpace G)

theorem boundaryTurn_parity (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank 𝔽 (paritySpace G) + boundaryTurnRank G = 1968 := by
  have eq := image_dimension (S) (T)
  have sup := Submodule.finrank_sup_add_finrank_inf_eq (I₂) (C₂)
  have z : I₂ ⊓ C₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro X ⟨⟨_,m⟩,⟨_,n⟩⟩
    have e : D X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp m)
    exact e.symm.trans (LinearMap.mem_ker.mp n)
  rw [boundaryTurn_split h,even_dimension_exact h] at eq
  rw [z,finrank_bot,boundaryTurn_commuting h,← parity_even] at sup
  unfold boundaryTurnRank
  omega

theorem boundaryTurn_balance (h : G.IsSRGWith 99 14 1 2) :
    2 * finrank ℚ (squareSpace G) + boundaryTurnRank G + 2 * boundaryTurnLoss G = 1968 := by
  have a := boundaryTurn_parity h
  have b := parity_dimension G
  unfold boundaryTurnLoss
  omega

theorem boundaryTurn_targets (h : G.IsSRGWith 99 14 1 2) :
    (450 ≤ finrank ℚ (squareSpace G) ↔ boundaryTurnRank G + 2 * boundaryTurnLoss G ≤ 1068) ∧
    (finrank ℚ (squareSpace G) ≤ 550 ↔ 868 ≤ boundaryTurnRank G + 2 * boundaryTurnLoss G) := by
  have b := boundaryTurn_balance h
  omega

end Conway99.Correspondence
