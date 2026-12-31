module

public import Conway99.SquareSyzygyBalance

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

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_local (p : P ≤ Q) (X : ↥H → P) (i : V) :
    Opposed G (L i X) :=
  p (squareSyzygy_member X i)

omit [Fintype V] in
lemma squareSyzygy_value (X : ↥H → P) (i j k : V) :
    (τ) i j k X = L i X j k + L j X k i + L k X i j := rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma squareSyzygy_sum (p : P ≤ Q) (X : ↥H → P)
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    2 * (τ) i j k X =
      ∑ r ∈ ({i,j,k} : Finset V), ∑ s ∈ ({i,j,k} : Finset V), ∑ t ∈ ({i,j,k} : Finset V),
        if r = s ∨ r = t ∨ s = t then 0 else L r X s t := by
  have v := squareSyzygy_local p X
  simp [a,b,c,a.symm,b.symm,c.symm,squareSyzygy_value]
  rw [(v i).symm.apply j k,(v j).symm.apply k i,(v k).symm.apply i j]
  ring

lemma squareSyzygy_read (p : P ≤ Q) (X : ↥H → P) (s : ↥(T))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (e : s.val = {i,j,k}) :
    (B) X s = (τ) i j k X := by
  let r := squareSyzygyOrder s
  change (τ) r.1 r.2.1 r.2.2 X = _
  obtain ⟨l,m,n,v⟩ := squareSyzygy_order s
  apply mul_left_cancel₀ (show (2 : ℚ) ≠ 0 from by norm_num)
  rw [squareSyzygy_sum p X l m n,squareSyzygy_sum p X a b c,← e,← v]

lemma squareSyzygy_distinct (p : P ≤ Q) (e : X ∈ LinearMap.ker (B))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    (τ) i j k X = 0 := by
  by_cases u : ({i,j,k} : Finset V) ∈ G.cliqueFinset 3
  · obtain ⟨r,s,t⟩ := _root_.SimpleGraph.is3Clique_triple_iff.mp
      (_root_.SimpleGraph.mem_cliqueFinset_iff.mp u)
    have f := squareSyzygy_local p X
    rw [squareSyzygy_value,(f i).edge t,(f j).edge s.symm,(f k).edge r,add_zero,add_zero]
  have z : ({i,j,k} : Finset V) ∈ T := mem_sdiff.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,card_eq_three.mpr ⟨i,j,k,a,b,c,rfl⟩⟩,u⟩
  rw [← squareSyzygy_read p X ⟨_,z⟩ a b c rfl,LinearMap.mem_ker.mp e]
  rfl

lemma squareSyzygy_corner (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q)
    (e : X ∈ LinearMap.ker (B)) (i j : V) : L i X i j = 0 := by
  have f := squareSyzygy_local p X
  by_cases a : i = j
  · subst j
    exact (f i).diag i
  by_cases b : G.Adj i j
  · exact (f i).edge b
  obtain ⟨u,v,q⟩ := circuit_of_across h (Diagonal.mem_across.mpr ⟨a,b⟩)
  have w := squareSyzygy_distinct p e q.2.2.1.ne q.2.2.2.2.2.ne.symm q.2.1
  rw [squareSyzygy_value,(f u).edge q.2.2.2.2.2,(f v).edge q.2.2.1,add_zero,add_zero] at w
  rw [(f i).square q,w,neg_zero]

theorem squareSyzygy_kernel (h : G.IsSRGWith 99 14 1 2) (p : P ≤ Q) :
    X ∈ LinearMap.ker (B) ↔ ∀ i j k, (τ) i j k X = 0 := by
  refine ⟨fun e i j k => ?_,fun v => LinearMap.mem_ker.mpr ?_⟩
  · have f := squareSyzygy_local p X
    have d := squareSyzygy_corner h p e
    by_cases a : i = j
    · subst j
      rw [squareSyzygy_value,d,(f i).symm.apply i k,d,(f k).diag,add_zero,add_zero]
    by_cases b : i = k
    · subst k
      rw [squareSyzygy_value,(f i).symm.apply i j,d,(f j).diag,add_zero,add_zero]
    by_cases c : j = k
    · subst k
      rw [squareSyzygy_value,(f i).diag,d,(f j).symm.apply j i,d,add_zero,add_zero]
    exact squareSyzygy_distinct p e a b c
  funext s
  exact v _ _ _

end Conway99.Correspondence
