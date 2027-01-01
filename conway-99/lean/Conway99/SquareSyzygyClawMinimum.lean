module

public import Conway99.SquareSyzygyChartMinimum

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
local notation "f₀" => squareSyzygyFreeSize h g t

theorem squareSyzygy_claw_eighteen (h : G.IsSRGWith 99 14 1 2) (p : g ∈ LinearMap.ker (G₀))
    (e : (W₀).Nonempty) : 18 ≤ n₀ ∧ 45 ≤ squareSyzygyFreeSize h g t := by
  obtain ⟨i,m⟩ := e
  have n := (squareSyzygy_claw_chart (t:=t) h p).minimum h squareSyzygy_claw_proper ⟨i,m⟩
  rw [Fintype.card_coe] at n
  exact ⟨n,by have u := squareSyzygy_claw_count (t:=t) h p; omega⟩

theorem squareSyzygy_centered_minimum (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) : 45 ≤ (f₀) :=
  (squareSyzygy_claw_eighteen h p (squareSyzygy_claw_present p v e)).2

theorem squareSyzygy_short_repeated (p : g ∈ LinearMap.ker (G₀))
    (s : t ∈ squareSyzygyShortLevels h g) :
    n₀ = 0 ∧ 0 < (o₀) ∧ (o₀) < 180 ∧ (squareSyzygyLabels G g t).card < 45 ∧
      ∃ i j k, SquareSyzygyLevel G g t i j k ∧ SquareSyzygyMatched G i j k ∧
        8 ≤ (squareSyzygyRootPairs G g t i).card := by
  obtain ⟨v,u,d,_,e⟩ := mem_filter.mp s
  have q : (o₀) ≠ 0 := fun l => u.not_ge (squareSyzygy_centered_minimum p v l)
  have w : ¬ 0 < (n₀) := fun r => u.not_ge
    (squareSyzygy_claw_eighteen h p (card_pos.mp r)).2
  have b := squareSyzygy_support_order h p t
  exact ⟨by omega,by omega,d,e.resolve_left q⟩

theorem squareSyzygy_repeated_obstruction (h : G.IsSRGWith 99 14 1 2)
    (b : 551 ≤ finrank ℚ (squareSpace G)) (q : squareSyzygyCurvatureRank h univ ≤
      squareSyzygyBlockLoss h univ) :
    ∃ g ∈ LinearMap.ker (G₀), 10 ≤ (squareSyzygyShortLevels h g).card ∧
      ∀ t ∈ squareSyzygyShortLevels h g, (squareSyzygyClaws G g t).card = 0 ∧
        ∃ i j k, SquareSyzygyLevel G g t i j k ∧ SquareSyzygyMatched G i j k ∧
          8 ≤ (squareSyzygyRootPairs G g t i).card := by
  obtain ⟨g,p,_,r⟩ := squareSyzygy_deficit_obstruction h b
  refine ⟨g,p,by omega,?_⟩
  intro t l
  obtain ⟨a,_,_,_,e⟩ := squareSyzygy_short_repeated p l
  exact ⟨a,e⟩

end Conway99.Correspondence
