module

public import Conway99.SquareSyzygyCycleMinimum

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

lemma squareSyzygy_claw_proper ⦃X Y : ↥(W₀)⦄ (e : (B₀).Adj X Y) :
    (c₀) X ≠ (A₀) X Y := (mem_across.mp (squareSyzygy_step e).1.2.1).1

theorem squareSyzygy_claw_ten (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) : 10 ≤ n₀ := by
  obtain ⟨X,m⟩ := squareSyzygy_claw_present p v e
  have a := (squareSyzygy_claw_chart (t:=t) h p).ten h squareSyzygy_claw_proper ⟨X,m⟩
  rwa [Fintype.card_coe] at a

theorem squareSyzygy_claw_pentagon (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) (u : (f₀) < 45) :
    SquareSyzygyPentagon (B₀) ∧ (∀ X Y Z U : ↥(W₀), ¬ circuit (B₀) X Y Z U) ∧
    10 ≤ n₀ ∧ n₀ ≤ 16 ∧ (J₀) ≤ 240 := by
  obtain ⟨X,m⟩ := squareSyzygy_claw_present p v e
  have a := squareSyzygy_claw_count (t:=t) h p
  have b : Fintype.card ↥(W₀) < 18 := by rw [Fintype.card_coe]; omega
  have d := squareSyzygy_claw_chart (t:=t) h p
  refine ⟨d.pentagon h squareSyzygy_claw_proper b ⟨X,m⟩,
    fun X Y Z U s => b.not_ge (d.square_order h squareSyzygy_claw_proper s),?_⟩
  have q := squareSyzygy_claw_ten p v e
  have l := squareSyzygy_claw_small p v e u
  have w := (squareSyzygy_claw_debit p v e).1
  omega

theorem squareSyzygy_claw_no_pentagon (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyValues h g) (e : (o₀) = 0) (u : ¬ SquareSyzygyPentagon (B₀)) :
    45 ≤ (f₀) := by
  by_contra! a
  exact u (squareSyzygy_claw_pentagon p v e a).1

theorem squareSyzygy_claw_obstruction (h : G.IsSRGWith 99 14 1 2)
    (b : 551 ≤ finrank ℚ (squareSpace G)) (q : squareSyzygyCurvatureRank h univ ≤
      squareSyzygyBlockLoss h univ) :
    ∃ g ∈ LinearMap.ker (G₀), 10 ≤ (squareSyzygyShortLevels h g).card ∧
      ∀ t ∈ squareSyzygyShortLevels h g, SquareSyzygyPentagon (squareSyzygyClawGraph G g t) ∨
        ∃ i j k, SquareSyzygyLevel G g t i j k ∧ SquareSyzygyMatched G i j k ∧
          8 ≤ (squareSyzygyRootPairs G g t i).card := by
  obtain ⟨g,p,_,r⟩ := squareSyzygy_deficit_obstruction h b
  refine ⟨g,p,by omega,?_⟩
  intro t l
  obtain ⟨v,u,_,_,e|e⟩ := mem_filter.mp l
  · exact .inl (squareSyzygy_claw_pentagon p v e u).1
  exact .inr e.2

end Conway99.Correspondence
