module

public import Conway99.SquareSyzygyMinimalDescent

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
local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)
local notation "D₁" => squareSyzygyOutsideMap G
local notation "B₀" => squareSyzygyOuterGraph G g t
local notation "E₁" => squareSyzygyInducedSpace G (P₀) 3
local notation "C₁" => ((B₁) - (3:ℚ) • (LinearMap.id : (V → ℚ) →ₗ[ℚ] (V → ℚ)))
def SquareSyzygyIntegral (w : V → ℚ) : Prop := ∀ i, ∃ d : ℤ, w i = d

lemma squareSyzygy_scale_integer (w : V → ℚ) :
    ∃ d : ℕ, d ≠ 0 ∧ SquareSyzygyIntegral ((d:ℚ) • w) := by
  refine ⟨∏ i, (w i).den,prod_ne_zero_iff.mpr fun i _ => (w i).den_nz,fun i => ?_⟩
  refine ⟨(∏ j ∈ univ.erase i, (w j).den : ℕ) * (w i).num,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,← mul_prod_erase univ (fun j => (w j).den) (mem_univ i)]
  push_cast
  rw [mul_comm ((w i).den : ℚ),mul_assoc,Rat.den_mul_eq_num]

omit [DecidableEq V] in
lemma SquareSyzygyIntegral.size {w : V → ℚ} (a : SquareSyzygyIntegral w) :
    ∃ m : ℕ, w ⬝ᵥ w = (m:ℚ) := by
  unfold SquareSyzygyIntegral at a
  choose z hz using a
  refine ⟨∑ i, (z i).natAbs ^ 2,?_⟩
  rw [dotProduct,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hz i,Nat.cast_pow]
  have b : ((z i).natAbs : ℚ) ^ 2 = ((z i : ℤ) : ℚ) ^ 2 := by
    have c : ((z i).natAbs : ℤ) ^ 2 = (z i)^2 := by rw [Int.natCast_natAbs,sq_abs]
    have d := congrArg (fun x : ℤ => (x:ℚ)) c
    rw [Int.cast_pow,Int.cast_pow,Int.cast_natCast] at d
    exact d
  rw [b,sq]

lemma SquareSyzygyIntegral.down {w : V → ℚ} (a : SquareSyzygyIntegral w) :
    SquareSyzygyIntegral ((C₁) w) := by
  unfold SquareSyzygyIntegral at a
  choose z hz using a
  intro i
  refine ⟨(∑ j ∈ (M₀) i, z j) - 3 * z i,?_⟩
  rw [squareSyzygy_minimal_shift,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change ((∑ j ∈ (M₀) i, w j) - 3 * w i) = _
  simp [hz]

theorem squareSyzygy_integral_zero (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (n : ℕ) (w : V → ℚ) (m : w ∈ (E₁)) (a : SquareSyzygyIntegral w)
    (z : w ⬝ᵥ w = (n:ℚ)) : w = 0 := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_contra b
    obtain ⟨d,l⟩ := squareSyzygy_minimal_descent h p q e m b
    obtain ⟨k,v⟩ := (a.down (G:=G) (g:=g) (t:=t)).size
    rw [z,v] at l
    exact d (ih k (by exact_mod_cast l) _ (squareSyzygy_minimal_stable h p q e m) a.down v)

theorem squareSyzygy_minimal_exclusion (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    (E₁) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro w m
  obtain ⟨d,l,a⟩ := squareSyzygy_scale_integer w
  obtain ⟨n,z⟩ := a.size
  have b := squareSyzygy_integral_zero h p q e n _ ((E₁).smul_mem (d:ℚ) m) a z
  exact (smul_eq_zero.mp b).resolve_left (by exact_mod_cast l)

end Conway99.Correspondence
