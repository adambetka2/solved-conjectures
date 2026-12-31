module

public import Conway99.SquareSyzygyMinimalMates

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
local notation "M₀" => squareSyzygyMates G g t
noncomputable def squareSyzygyMateMap (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun w i := ∑ j ∈ squareSyzygyMates G g t i, w j
  map_add' _ _ := by funext; simp [sum_add_distrib]
  map_smul' _ _ := by funext; simp [mul_sum]

local notation "B₁" => squareSyzygyMateMap G g t

lemma squareSyzygy_mates_apply (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (w : V → ℚ) :
    (B₁) w i = w j + w k + ∑ x ∈ common G j k, w x := by
  change (∑ x ∈ (M₀) i, w x) = _
  rw [squareSyzygy_minimal_mates h p q e s,sum_union squareSyzygy_mate_partition,
    sum_pair (mem_across.mp s.flip.swap.1).1]

lemma squareSyzygy_mates_sum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (d : circuit G j u k v) (w : V → ℚ) :
    (B₁) w i = w j + w k + (w u + w v) := by
  rw [squareSyzygy_mates_apply h p q e s,d.parents h,sum_pair d.2.1]

lemma squareSyzygy_mates_links (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (w : V → ℚ) :
    (B₁) w j + (B₁) w k = 2 * w i + (w j + w k) + ∑ x ∈ (K₀) i j k, w x := by
  rw [squareSyzygy_mates_apply h p q e s.flip,squareSyzygy_mates_apply h p q e s.swap.flip,
    squareSyzygyLinks,sum_union (far_disjoint s.2.1)]
  ring

theorem squareSyzygy_mates_identity (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : i ∈ (P₀)) (w : V → ℚ) :
    (B₁) ((B₁) w) i = 4 * w i + (B₁) w i + ∑ x ∈ G.neighborFinset i ∩ (P₀), w x := by
  obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
  obtain ⟨u,v,d⟩ := circuit_of_across h s.flip.swap.1
  obtain ⟨l,r⟩ := squareSyzygy_minimal_neighbors h p q e s d
  rw [squareSyzygy_mates_sum h p q e s d,squareSyzygy_mates_links h p q e s,
    squareSyzygy_mates_links h p q e (s.diagonal h p d),squareSyzygy_mates_sum h p q e s d,
    r,sum_union l]
  ring

end Conway99.Correspondence
