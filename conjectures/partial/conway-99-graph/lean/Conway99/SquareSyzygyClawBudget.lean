module

public import Conway99.SquareSyzygyClawLevels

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

noncomputable def squareSyzygyDeficit (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : ℤ :=
  if squareSyzygyOrderedSize G g t = 0 then 10 * (18 - ((squareSyzygyClaws G g t).card : ℤ))
  else 180 - squareSyzygyOrderedSize G g t

noncomputable def squareSyzygyDeficits (h : G.IsSRGWith 99 14 1 2)
    (g : ↥(squareSyzygyTriples G) → ℚ) : ℤ :=
  ∑ t ∈ squareSyzygyShortLevels h g, squareSyzygyDeficit G g t

theorem squareSyzygy_deficit_range (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyShortLevels h g) :
    0 < squareSyzygyDeficit G g t ∧ squareSyzygyDeficit G g t ≤ 126 := by
  obtain ⟨a,u,w,z,_⟩ := mem_filter.mp v
  have r := squareSyzygy_support_order h p t
  unfold squareSyzygyDeficit
  split
  next e =>
    have b := squareSyzygy_claw_small p a e u
    omega
  next e =>
    have n : 0 < (o₀) := by omega
    have d := squareSyzygy_label_size h p ((squareSyzygy_label_nonempty h p).mpr n)
    have b := squareSyzygy_support_repeat h p z
    have l : ((squareSyzygyLabels G g t).card : ℤ) ≤ 44 := by omega
    have q : (9:ℤ) ≤ (squareSyzygyLabels G g t).card := by omega
    constructor
    · omega
    nlinarith [mul_nonneg (sub_nonneg.mpr q)
      (show 0 ≤ 108 - ((squareSyzygyLabels G g t).card : ℤ) by omega)]

theorem squareSyzygy_deficit_debit (p : g ∈ LinearMap.ker (G₀))
    (v : t ∈ squareSyzygyShortLevels h g) :
    (J₀) ≤ 3 * squareSyzygyDeficit G g t := by
  obtain ⟨a,u,_⟩ := mem_filter.mp v
  unfold squareSyzygyDeficit
  split
  next e =>
    have b := (squareSyzygy_claw_debit p a e).1
    have d := squareSyzygy_claw_count (t:=t) h p
    omega
  next =>
    have d := squareSyzygy_ordered_free h g t
    have q := squareSyzygy_grid_size_nonneg g t
    unfold squareSyzygyDebit
    omega

theorem squareSyzygy_deficit_bounds (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) :
    squareSyzygyExcess h g ≤ 3 * squareSyzygyDeficits h g ∧
    squareSyzygyDeficits h g ≤ 126 * ((squareSyzygyShortLevels h g).card : ℤ) := by
  constructor
  · rw [squareSyzygyExcess,squareSyzygyDeficits,mul_sum]
    calc
      _ ≤ ∑ t ∈ squareSyzygyValues h g, squareSyzygyDebit h g t := by
        apply sum_le_sum
        intro t _
        exact sub_le_self _ (le_max_right _ _)
      _ = ∑ t ∈ squareSyzygyShortLevels h g, squareSyzygyDebit h g t := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t u n
        have d : ¬ 0 < squareSyzygyDebit h g t := fun k =>
          n (mem_filter.mpr ⟨u,squareSyzygy_short_level p k⟩)
        exact le_antisymm (not_lt.mp d) (le_max_right _ _)
      _ ≤ _ := sum_le_sum fun _ m => squareSyzygy_deficit_debit p m
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ m => (squareSyzygy_deficit_range p m).2

theorem squareSyzygy_deficit_upper (h : G.IsSRGWith 99 14 1 2)
    (a : ∀ g ∈ LinearMap.ker (G₀),
      squareSyzygyDeficits h g + 180 * (squareSyzygyCurvatureRank h univ : ℤ) ≤
        1259 + 180 * (squareSyzygyBlockLoss h univ : ℤ)) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  apply squareSyzygy_flat_limit h
  intro g p
  have e := (squareSyzygy_deficit_bounds h p).1
  have r := a g p
  omega

theorem squareSyzygy_deficit_obstruction (h : G.IsSRGWith 99 14 1 2)
    (b : 551 ≤ finrank ℚ (squareSpace G)) :
    ∃ g ∈ LinearMap.ker (G₀),
      1260 + 180 * (squareSyzygyBlockLoss h univ : ℤ) ≤
        squareSyzygyDeficits h g + 180 * (squareSyzygyCurvatureRank h univ : ℤ) ∧
      70 + 10 * squareSyzygyBlockLoss h univ ≤ 7 * (squareSyzygyShortLevels h g).card +
        10 * squareSyzygyCurvatureRank h univ := by
  by_contra! e
  apply b.not_gt
  apply Nat.lt_of_le_of_lt (squareSyzygy_deficit_upper h ?_) (by decide)
  intro g p
  have a := (squareSyzygy_deficit_bounds h p).2
  specialize e g p
  omega

end Conway99.Correspondence
