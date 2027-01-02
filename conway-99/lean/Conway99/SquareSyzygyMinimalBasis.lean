module

public import Conway99.SquareSyzygyMinimalExtension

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
local notation "E" => eigenspaceE G
local notation "F" => eigenspaceF G
local notation "A₁" => pairCutPointEval
lemma squareSyzygy_minimal_indicator (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (d : V → ℚ) (a : ∀ i, d i = if i ∈ (P₀) then 1 else 0) :
    (A) *ᵥ d = (3:ℚ) • d + (5:ℚ) • onesVec V := by
  funext i
  rw [_root_.SimpleGraph.adjMatrix_mulVec_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  simp only [a,sum_boole,filter_mem_eq_inter,(squareSyzygy_minimal_partition h p q e).2,
    onesVec]
  split <;> norm_num

lemma squareSyzygy_negative_zero_sum (h : G.IsSRGWith 99 14 1 2)
    {w : V → ℚ} (a : w ∈ (F)) : ∑ i, w i = 0 := by
  have b : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.1]; decide)
  obtain ⟨i⟩ := b
  rw [eigenspaceF,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at a
  have z := congrArg (fun B : Matrix V V ℚ => (B *ᵥ w) i) (adjMatrix_sq_rat h)
  simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at z
  rw [← Matrix.mulVec_mulVec,a,Matrix.mulVec_smul,a] at z
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] at z
  have b : (TriangleForest.onesMatrix V *ᵥ w) i = ∑ i, w i := by
    simp [Matrix.mulVec,dotProduct,TriangleForest.onesMatrix]
  rw [b] at z
  linarith

theorem squareSyzygy_minimal_sum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    {w : V → ℚ} (a : w ∈ (F)) : ∑ i ∈ (P₀), w i = 0 := by
  let d := fun i => if i ∈ (P₀) then (1:ℚ) else 0
  have b : w ⬝ᵥ ((A) *ᵥ d) = ((A) *ᵥ w) ⬝ᵥ d := by
    rw [dotProduct_mulVec,← Matrix.mulVec_transpose,adjMatrix_transpose]
  have z : w ⬝ᵥ onesVec V = 0 := by
    simpa [dotProduct,onesVec] using squareSyzygy_negative_zero_sum h a
  rw [eigenspaceF,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply] at a
  rw [squareSyzygy_minimal_indicator h p q e d (fun _ => rfl),a,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,z] at b
  simp only [smul_eq_mul] at b
  have l : w ⬝ᵥ d = ∑ i ∈ (P₀), w i := by
    simp [dotProduct,d,mul_ite,sum_ite_mem]
  rw [l] at b
  linarith

theorem squareSyzygy_minimal_basis (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (m : x ∈ (P₀)) : (F).map ((A₁) ((P₀).erase x)) = ⊤ := by
  have z : (F) ⊓ LinearMap.ker ((A₁) ((P₀).erase x)) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w b
    have d (i : V) (l : i ∈ (P₀).erase x) : w i = 0 :=
      congrFun (LinearMap.mem_ker.mp b.2) ⟨i,l⟩
    refine squareSyzygy_minimal_negative_zero h p q e b.1 ?_
    intro j l
    by_cases v : j = x
    · subst j
      have u := squareSyzygy_minimal_sum h p q e b.1
      rwa [← add_sum_erase (P₀) w m,sum_eq_zero d,add_zero] at u
    exact d j (mem_erase.mpr ⟨v,l⟩)
  have b := restrict_rank (F) ((A₁) ((P₀).erase x))
  rw [z,finrank_bot,add_zero,finrank_eigenspaceF h] at b
  apply Submodule.eq_top_of_finrank_eq
  rw [b,Module.finrank_pi,Fintype.card_coe,card_erase_of_mem m,
    (squareSyzygy_minimal_partition h p q e).1]

end Conway99.Correspondence
