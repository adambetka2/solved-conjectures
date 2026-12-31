module

public import Conway99.SquareSyzygyWeightTarget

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
local notation "U" => modeImage G
local notation "N" => negativeImage G
local notation "D" => signs G
local notation "π₀" => signProjection G
local notation "𝓧" => squareSyzygyFields h univ

local notation "𝓐" => Matrix V V ℚ
local notation "𝓩" => (Matrix V V ℚ ⧸ (squareSpace G ⊔ negativeImage G))
local notation "π₁" => (Submodule.mkQ (squareSpace G ⊔ negativeImage G))
variable {r s : V → ℚ}

lemma squareSyzygy_weight_regular {P W S : Type*} [AddCommMonoid P] [Module ℚ P]
    [Module.Finite ℚ P] [AddCommMonoid W] [Module ℚ W] [AddCommGroup S] [Module ℚ S]
    (B : S →ₗ[ℚ] P →ₗ[ℚ] W) :
    ∃ r, ∀ s, finrank ℚ (LinearMap.range (B s)) ≤ finrank ℚ (LinearMap.range (B r)) := by
  let _ : AddCommGroup P := Module.addCommMonoidToAddCommGroup ℚ
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℚ
  exact squareSyzygy_exists_regular (P:=P) (W:=W) (S:=S) B

lemma squareSyzygy_weight_expansion {P W S : Type*} [AddCommMonoid P] [Module ℚ P]
    [Module.Finite ℚ P] [AddCommMonoid W] [Module ℚ W] [AddCommGroup S] [Module ℚ S]
    (B : S →ₗ[ℚ] P →ₗ[ℚ] W) (u : S)
    (p : ∀ s, finrank ℚ (LinearMap.range (B s)) ≤ finrank ℚ (LinearMap.range (B u)))
    {y : P} (d : y ∈ LinearMap.ker (B u)) (v : S) : B v y ∈ (B u).range := by
  let _ : AddCommGroup P := Module.addCommMonoidToAddCommGroup ℚ
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℚ
  exact SquareSyzygyRegular.image (P:=P) (W:=W) (S:=S) (B:=B) (u:=u) p
    (LinearMap.mem_ker.mp d) v

def SquareSyzygyWeightMax (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ) :=
  ∀ s, finrank ℚ (LinearMap.range (squareSyzygyWeightTest h s)) ≤
    finrank ℚ (LinearMap.range (squareSyzygyWeightTest h r))

theorem squareSyzygy_weight_max (h : G.IsSRGWith 99 14 1 2) :
    ∃ r, SquareSyzygyWeightMax h r :=
  squareSyzygy_weight_regular (squareSyzygyWeightTest h)

theorem SquareSyzygyWeightMax.minimum (p : SquareSyzygyWeightMax h r) (s : V → ℚ) :
    squareSyzygyWeightNullity h r ≤ squareSyzygyWeightNullity h s := by
  have t (v : V → ℚ) := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(𝓧))
    (V₂:=𝓩) (squareSyzygyWeightTest h v)
  have a := t r
  have b := t s
  have v := p s
  unfold squareSyzygyWeightNullity
  omega

theorem SquareSyzygyWeightMax.image (p : SquareSyzygyWeightMax h r)
    {Y : ↥(𝓧)} (d : Y ∈ LinearMap.ker (squareSyzygyWeightTest h r)) (s : V → ℚ) :
    squareSyzygyWeightTest h s Y ∈ LinearMap.range (squareSyzygyWeightTest h r) :=
  squareSyzygy_weight_expansion (squareSyzygyWeightTest h) r p d s

theorem squareSyzygy_weight_obstruction (h : G.IsSRGWith 99 14 1 2)
    (a : 551 ≤ finrank ℚ (M)) :
    ∃ r, SquareSyzygyWeightMax h r ∧
      117 + squareSyzygyBlockLoss h univ ≤ finrank ℚ (negativeTests G) +
        squareSyzygyWeightNullity h r ∧
      ∀ Y ∈ LinearMap.ker (squareSyzygyWeightTest h r), ∀ s,
        squareSyzygyWeightTest h s Y ∈ LinearMap.range (squareSyzygyWeightTest h r) := by
  obtain ⟨r,p⟩ := squareSyzygy_weight_max h
  refine ⟨r,p,?_,fun _ d s => p.image d s⟩
  have u := squareSyzygy_weight_limit h r
  omega

end Conway99.Correspondence
