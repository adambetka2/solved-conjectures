module

public import Conway99.SquareSyzygyTriangles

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

local notation "R" => LinearMap.ker (squareSyzygyMap G univ (U))
local notation "ι" => squareSyzygyAt (univ : Finset V) (U)
variable {f : V → ℚ}

abbrev SquareSyzygyPairs (V : Type*) [Fintype V] [DecidableEq V] :=
  ↥((univ : Finset V).powersetCard 2)

lemma squareSyzygy_orient (s : SquareSyzygyPairs V) : ∃ p : V × V, p.1 ≠ p.2 ∧
    s.val = {p.1,p.2} := by
  obtain ⟨i,j,v,e⟩ := card_eq_two.mp (mem_powersetCard.mp s.property).2
  exact ⟨(i,j),v,e⟩

noncomputable def squareSyzygyPair (s : SquareSyzygyPairs V) :=
  Classical.choose (squareSyzygy_orient s)

lemma squareSyzygy_pair (s : SquareSyzygyPairs V) :
    (squareSyzygyPair s).1 ≠ (squareSyzygyPair s).2 ∧
      s.val = {(squareSyzygyPair s).1,(squareSyzygyPair s).2} :=
  Classical.choose_spec (squareSyzygy_orient s)

theorem squareSyzygy_pairs (h : G.IsSRGWith 99 14 1 2) :
    Fintype.card (SquareSyzygyPairs V) = 4851 := by
  unfold SquareSyzygyPairs
  rw [Fintype.card_coe,card_powersetCard,card_univ,h.card]
  decide

def squareSyzygyRows (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ)
    (X : LinearMap.ker (squareSyzygyMap G univ (modeImage G))) : Matrix V V ℚ :=
  Matrix.of fun i j => ∑ k, f k * squareSyzygyAt univ (modeImage G) i X.val j k

noncomputable def squareSyzygySkew (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) :
    LinearMap.ker (squareSyzygyMap G univ (modeImage G)) →ₗ[ℚ] (SquareSyzygyPairs V → ℚ) where
  toFun X s := let p := squareSyzygyPair s
               squareSyzygyRows G f X p.1 p.2 - squareSyzygyRows G f X p.2 p.1
  map_add' X Y := by
    funext s
    simp only [squareSyzygyRows,Matrix.of_apply,Submodule.coe_add,map_add,Matrix.add_apply,
      mul_add,sum_add_distrib,Pi.add_apply]
    abel
  map_smul' c X := by
    funext s
    simp only [squareSyzygyRows,Matrix.of_apply,Submodule.coe_smul_of_tower,map_smul,
      Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub,mul_sum]
    simp only [mul_left_comm c]

local notation "π₁" => squareSyzygySkew G f

set_option maxHeartbeats 800000 in
theorem squareSyzygy_skew_ker {Y : LinearMap.ker (squareSyzygyMap G univ (modeImage G))}
    {g : V → ℚ} :
    Y ∈ LinearMap.ker (squareSyzygySkew G g) ↔ (squareSyzygyRows G g Y).IsSymm := by
  constructor
  · intro e
    ext i j
    rw [Matrix.transpose_apply]
    by_cases q : i = j
    · rw [q]
    let s : SquareSyzygyPairs V :=
      ⟨{i,j},mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,j,q,rfl⟩⟩⟩
    let a := squareSyzygyPair s
    have d : squareSyzygyRows G g Y a.1 a.2 = squareSyzygyRows G g Y a.2 a.1 :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp e) s)
    obtain ⟨v,h⟩ := squareSyzygy_pair s
    have x : a.1 ∈ ({i,j} : Finset V) := by change a.1 ∈ s.val; rw [h]; exact mem_insert_self _ _
    have y : a.2 ∈ ({i,j} : Finset V) := by change a.2 ∈ s.val; rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at x y
    rcases x with x|x <;> rcases y with y|y
    · exact (v (x.trans y.symm)).elim
    · rw [x,y] at d; exact d.symm
    · rwa [x,y] at d
    exact (v (x.trans y.symm)).elim
  · intro e
    apply LinearMap.mem_ker.mpr
    funext s
    exact sub_eq_zero.mpr (e.apply _ _)

set_option maxHeartbeats 800000 in
theorem squareSyzygy_recovery (h : G.IsSRGWith 99 14 1 2) (f : V → ℚ) :
    e₁ ≤ 4851 + finrank ℚ (LinearMap.ker (squareSyzygySkew G f)) := by
  have a := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(R))
    (V₂:=SquareSyzygyPairs V → ℚ) (squareSyzygySkew G f)
  have b := Submodule.finrank_le (LinearMap.range (squareSyzygySkew G f))
  rw [finrank_pi,squareSyzygy_pairs h] at b
  exact a.symm.le.trans (Nat.add_le_add_right b _)

theorem squareSyzygy_row_lower (h : G.IsSRGWith 99 14 1 2)
    (b : finrank ℚ (LinearMap.ker (π₁)) ≤ 131) : 450 ≤ m₀ :=
  squareSyzygy_floor h (by have a := squareSyzygy_recovery h f; omega)

end Conway99.Correspondence
