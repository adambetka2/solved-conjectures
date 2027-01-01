module

public import Conway99.SquareSyzygyCubicRoot

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}

variable {S : Finset V} {w c d l r : V}
local notation "δ₀" => squareSyzygyExtend G
local notation "I₀" => SquareSyzygyClaw G g t
local notation "F₀" => SquareSyzygyFlag G g t
local notation "S₀" => squareSyzygySource G
local notation "W₀" => squareSyzygyClaws G g t
local notation "c₀" => squareSyzygyCenter G g t
variable {X Y Z : ↥(squareSyzygyClaws G g t)}
open scoped Classical
local notation "B₀" => squareSyzygyClawGraph G g t
local notation "A₀" => @squareSyzygyAux V _ _ G _ g t
variable {h : G.IsSRGWith 99 14 1 2}
local notation "T₀" => squareSyzygyLevelRows h g t
variable {U Z' : ↥(squareSyzygyClaws G g t)}
open CornerForms
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "C₀" => squareSyzygyCollisions G g t
local notation "J₀" => squareSyzygyDebit h g t
local notation "n₀" => Finset.card (squareSyzygyClaws G g t)

theorem squareSyzygy_claw_minimum (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) : 6 ≤ n₀ := by
  obtain ⟨X,m⟩ := squareSyzygy_claw_present p v e
  have a := (squareSyzygy_claw_chart (t:=t) h p).six ⟨X,m⟩
  rwa [Fintype.card_coe] at a

theorem squareSyzygy_claw_all (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (n : n₀ < 16) : (C₀).card = n₀ := by
  have s (X : ↥(W₀)) : ¬ SquareSyzygyClearClaw X := by
    intro m
    have a := (squareSyzygy_claw_chart (t:=t) h p).sixteen h m
    rw [Fintype.card_coe] at a
    omega
  have e : (C₀) = univ := by ext X; simp [squareSyzygyCollisions,s X]
  rw [e,card_univ,Fintype.card_coe]

theorem squareSyzygy_claw_small (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) (u : squareSyzygyFreeSize h g t < 45) :
    (6 ≤ n₀ ∧ n₀ < 16 ∧ (C₀).card = n₀) ∨
    (n₀ = 16 ∧ 8 ≤ (C₀).card ∧ 40 ≤ squareSyzygyFreeSize h g t) := by
  have l := squareSyzygy_claw_minimum p v e
  by_cases a : n₀ < 16
  · exact .inl ⟨l,a,squareSyzygy_claw_all h p a⟩
  have m := squareSyzygy_claw_count (t:=t) h p
  have b := squareSyzygy_claw_cover p u
  have d (X : ↥(W₀)) : (B₀).degree X = 3 := by simpa using squareSyzygy_claw_degree h p X
  have w := (B₀).sum_degrees_eq_twice_card_edges
  simp only [d,sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at w
  right
  omega

theorem squareSyzygy_claw_debit (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) :
    (J₀) + 30 * min (n₀ : ℤ) 18 ≤ 540 ∧ (J₀) ≤ 360 ∧ (J₀) ≤ 60 * ((C₀).card : ℤ) := by
  have a := squareSyzygy_claw_count (t:=t) h p
  have m := squareSyzygy_claw_minimum p v e
  have z := squareSyzygy_grid_size_nonneg g t
  by_cases u : squareSyzygyFreeSize h g t < 45
  · have l := squareSyzygy_claw_small p v e u
    unfold squareSyzygyDebit
    omega
  unfold squareSyzygyDebit
  omega

end Conway99.Correspondence
