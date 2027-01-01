module

public import Conway99.SquareSyzygySums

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

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)

local notation "D₁" => squareSyzygyDual G H
local notation "Z₀" => squareSyzygySlice G
local notation "δ₀" => squareSyzygyExtend G

lemma squareSyzygy_signed_iff (h : G.IsSRGWith 99 14 1 2) (Y : Matrix V V ℚ) :
    (π₀) Y ∈ M ↔ ∀ W ∈ U, ∑ j, ∑ k, Y j k * W j k = 0 := by
  have t (W : ↥(U)) : pairing (U) ((π₀) Y) W = ∑ j, ∑ k, Y j k * W.val j k := by
    have d : Opposed G W.val := squareSyzygy_mode h W.property
    refine (sign_test h d Y).trans ?_
    change ∑ j, (Y * W.val) j j = _
    simp only [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [d.symm.apply j k]
  rw [← mode_orthogonal h,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · intro p W w
    rw [← t ⟨W,w⟩,p.2]
    rfl
  intro p
  refine ⟨(sign_proj h).map_mem Y,?_⟩
  ext W
  exact (t W).trans (p W.val W.property)

lemma squareSyzygy_focus (h : G.IsSRGWith 99 14 1 2) {g : Ω}
    (d : g ∈ D₁) (a : i ∈ H) : (π₀) ((Z₀) i g) ∈ M := by
  rw [squareSyzygy_signed_iff h]
  intro W w
  let X : ↥H → U := fun t => if t.val = i then ⟨W,w⟩ else 0
  have t := squareSyzygy_collect (squareSyzygy_mode h) X g
  rw [squareSyzygy_dual_iff.mp d X,mul_zero,sum_eq_single i] at t
  · have v : (L₁) i X = W := by
      change (if a : i ∈ H then (X ⟨i,a⟩).val else 0) = W
      simp [X,a]
    rwa [v] at t
  · intro j _ e
    have v : (L₁) j X = 0 := by
      change (if b : j ∈ H then (X ⟨j,b⟩).val else 0) = 0
      split <;> simp [X,e]
    simp [v]
  simp

theorem squareSyzygy_differences (h : G.IsSRGWith 99 14 1 2) {g : Ω} :
    g ∈ D₁ ↔ ∀ i ∈ H, (π₀) ((Z₀) i g) ∈ M := by
  refine ⟨fun d _ a => squareSyzygy_focus h d a,?_⟩
  intro p
  rw [squareSyzygy_dual_iff]
  intro X
  apply mul_left_cancel₀ (show (2 : ℚ) ≠ 0 from by norm_num)
  rw [mul_zero,← squareSyzygy_collect (squareSyzygy_mode h)]
  refine sum_eq_zero fun i _ => ?_
  by_cases a : i ∈ H
  · exact (squareSyzygy_signed_iff h _).mp (p i a) _ (squareSyzygy_member X i)
  have v : (L₁) i X = 0 := dite_eq_right a
  simp [v]

theorem squareSyzygy_difference (h : G.IsSRGWith 99 14 1 2) (g : Ω)
    (i : V) (q : circuit G j u k v) :
    2 * (π₀) ((Z₀) i g) j k = (δ₀) g {i,j,k} - (δ₀) g {i,u,v} := by
  have d := squareSyzygy_slice_symm g i
  rw [sign_circuit h _ q,d.apply j k,d.apply u v]
  change 2 * (((δ₀) g {i,j,k} + (δ₀) g {i,j,k} -
    ((δ₀) g {i,u,v} + (δ₀) g {i,u,v})) / 4) = _
  ring

end Conway99.Correspondence
