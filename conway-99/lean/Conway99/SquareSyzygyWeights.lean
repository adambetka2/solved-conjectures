module

public import Conway99.SquareSyzygyPaths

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

def squareSyzygyWeight (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (W : Matrix V V ℚ) (s : ↥(squareSyzygyTriples G)) : ℚ :=
  (∑ i ∈ s.val, ∑ j ∈ s.val, W i j) / 48

local notation "Z" => squareSyzygyWeight G W

lemma squareSyzygy_weight (s : W.IsSymm) (d : ∀ i, W i i = 0)
    (t : ↥(T)) (m : t.val = {i,j,k}) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    (Z) t = (W i j + W i k + W j k) / 24 := by
  simp [squareSyzygyWeight,m,a,b,c,d]
  rw [s.apply i j,s.apply i k,s.apply j k]
  ring

lemma squareSyzygy_side_weight (h : G.IsSRGWith 99 14 1 2)
    (s : W.IsSymm) (v : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (Σ₀) x y z (Z) = W x y / 2 := by
  trans ∑ _ ∈ exterior G z x y, W x y / 24
  · apply sum_congr rfl
    intro i m
    obtain ⟨p,q,f,g,k⟩ := squareSyzygy_attach h e a b m
    rw [dite_eq_left k,squareSyzygy_weight s (fun i => v (G.loopless.irrefl i)) _ rfl e.ne p q,
      v f,v g,add_zero,add_zero]
  rw [sum_const,twelve_side h a e b.symm,nsmul_eq_mul]
  norm_num
  ring

lemma squareSyzygy_path_weight (h : G.IsSRGWith 99 14 1 2)
    (s : W.IsSymm) (v : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (Δ) x y z (Z) = W x y / 2 + (∑ i ∈ exterior G x y z, W x i / 24) := by
  trans ∑ i ∈ exterior G x y z, (W x y / 24 + W x i / 24)
  · apply sum_congr rfl
    intro i m
    obtain ⟨p,q,f,k⟩ := squareSyzygy_path_mem h e a b m
    rw [dite_eq_left k,squareSyzygy_weight s (fun i => v (G.loopless.irrefl i)) _ rfl e.ne p.ne q,
      v f,add_zero,add_div]
  rw [sum_add_distrib,sum_const,twelve_side h e.symm b a,nsmul_eq_mul]
  norm_num
  ring

theorem squareSyzygy_correct_weight (h : G.IsSRGWith 99 14 1 2)
    (s : W.IsSymm) (v : ∀ ⦃i j⦄, ¬ G.Adj i j → W i j = 0)
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) :
    (Θ) x y z (Z) = (W x z + W y z - W x y) / 2 := by
  simp only [squareSyzygyCorrect,LinearMap.add_apply,LinearMap.sub_apply]
  have c : exterior G x y z = exterior G x z y := by simp [exterior,erase_right_comm]
  have d : exterior G y x z = exterior G y z x := by simp [exterior,erase_right_comm]
  rw [squareSyzygy_side_weight h s v e a b,squareSyzygy_path_weight h s v e a b,
    squareSyzygy_path_weight h s v a e b.symm,squareSyzygy_path_weight h s v e.symm b a,
    squareSyzygy_path_weight h s v b e.symm a.symm,c,d,s.apply x y]
  ring

end Conway99.Correspondence
