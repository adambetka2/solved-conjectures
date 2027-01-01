module

public import Conway99.SquareSyzygyMinimalOperator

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
local notation "B₁" => squareSyzygyMateMap G g t
local notation "A" => G.adjMatrix ℚ
noncomputable def squareSyzygyMinimalTest (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) :
    (V → ℚ) →ₗ[ℚ] ((↥((squareSyzygyLabels G g t)ᶜ : Finset V) → ℚ) ×
      (↥(squareSyzygyOuterNodes G g t) → ℚ)) where
  toFun w := (fun i => w i.val,fun S => ∑ i ∈ S.val, w i)
  map_add' u v := by ext <;> simp [sum_add_distrib]
  map_smul' a v := by ext <;> simp [mul_sum]

local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)

theorem squareSyzygy_minimal_rank (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    15 ≤ finrank ℚ (N₁) := by
  have a := (squareSyzygy_minimal_partition h p q e).1
  have b := squareSyzygy_outer_order h g t
  have r := LinearMap.finrank_range_add_finrank_ker (J₁)
  have s := Submodule.finrank_le (LinearMap.range (J₁))
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,
    Fintype.card_coe,card_compl,a,h.1] at s
  rw [Module.finrank_pi,h.1] at r
  omega

lemma squareSyzygy_minimal_support {w : V → ℚ} (r : w ∈ (N₁)) (m : i ∉ (P₀)) :
    w i = 0 :=
  congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp r)) ⟨i,mem_compl.mpr m⟩

lemma squareSyzygy_minimal_triple {w : V → ℚ} (r : w ∈ (N₁)) (s : (L₀) i j k) :
    w i + w j + w k = 0 := by
  have a : ({i,j,k} : Finset V) ∈ (W₀) := squareSyzygy_mem_outer.mpr ⟨i,j,k,s,rfl⟩
  have b : ∑ x ∈ ({i,j,k} : Finset V), w x = 0 :=
    congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp r)) ⟨_,a⟩
  rw [sum_insert (by simp [(mem_across.mp s.1).1,(mem_across.mp s.swap.1).1]),
    sum_pair (mem_across.mp s.flip.swap.1).1] at b
  rw [add_assoc]
  exact b

theorem squareSyzygy_minimal_kernel (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (r : w ∈ (N₁)) : (B₁) w = (-2 : ℚ) • w := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases m : i ∈ (P₀)
  · obtain ⟨j,k,s⟩ := squareSyzygy_label.mp m
    obtain ⟨u,v,d⟩ := circuit_of_across h s.flip.swap.1
    rw [squareSyzygy_mates_sum h p q e s d]
    linarith [squareSyzygy_minimal_triple r s,squareSyzygy_minimal_triple r (s.diagonal h p d)]
  change (∑ j ∈ (M₀) i, w j) = _
  rw [squareSyzygy_mates_empty m,sum_empty,squareSyzygy_minimal_support r m,mul_zero]

end Conway99.Correspondence
