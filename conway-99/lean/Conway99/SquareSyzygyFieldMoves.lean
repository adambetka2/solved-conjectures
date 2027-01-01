module

public import Conway99.SquareSyzygyDefectCeiling

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

open Rigidity
variable {h : G.IsSRGWith 99 14 1 2}
local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓧" => squareSyzygyFields h univ
local notation "κ₀" => LinearMap.ker (squareSyzygyBlockTest h univ)
variable {r : SquareSyzygyAxis G i a b} {c d e l : ↥(exterior G i a b)}

noncomputable def squareSyzygyFieldAt (h : G.IsSRGWith 99 14 1 2)
    (Y : ↥(squareSyzygyFields h univ)) (i : V) :=
  (Y.val ⟨i,mem_univ i⟩).val

local notation "Φ" => squareSyzygyFieldAt (V:=V)

lemma squareSyzygy_field_member (Y : ↥(𝓧)) (i : V) : (Φ) h Y i ∈ M :=
  (Y.val ⟨i,mem_univ i⟩).property

lemma squareSyzygy_field_block (Y : ↥(𝓧)) :
    ∃ g : ↥(squareSyzygyTriples G) → ℚ,
      ∀ i j k, j ∈ across G i → k ∈ across G i →
        (Φ) h Y i j k = squareSyzygyGradient G g i j k := by
  obtain ⟨f,w⟩ := Y.property
  refine ⟨squareSyzygyPad h f.val,fun i j k v u => ?_⟩
  have b := congrFun w ⟨i,mem_univ i⟩
  change (Y.val ⟨i,mem_univ i⟩).val j k = _
  rw [← b]
  exact congrArg (fun Z : Matrix ↥(across G i) ↥(across G i) ℚ =>
    Z ⟨j,v⟩ ⟨k,u⟩) (squareSyzygy_canonical ⟨i,mem_univ i⟩ f).2.1

theorem squareSyzygy_field_moves (Y : ↥(𝓧)) :
    ∃ f : Finset V → ℚ, ∀ i j u k v, circuit G j u k v →
      (j ∈ across G i ∧ k ∈ across G i ∨ u ∈ across G i ∧ v ∈ across G i) →
      (Φ) h Y i j k = f {i,j,k} - f {i,u,v} := by
  obtain ⟨g,b⟩ := squareSyzygy_field_block Y
  let f : Finset V → ℚ := fun S => squareSyzygyExtend G g S / 2
  have s (i j u k v) (q : circuit G j u k v) (l : j ∈ across G i) (m : k ∈ across G i) :
      (Φ) h Y i j k = f {i,j,k} - f {i,u,v} := by
    rw [b i j k l m]
    have w : 2 * squareSyzygyGradient G g i j k =
        squareSyzygyExtend G g {i,j,k} - squareSyzygyExtend G g {i,u,v} :=
      squareSyzygy_difference h g i q
    dsimp only [f]
    linarith
  refine ⟨f,fun i j u k v q m => ?_⟩
  rcases m with ⟨l,m⟩|⟨l,m⟩
  · exact s i j u k v q l m
  have d := s i u k v j q.rot l m
  rw [show ({i,k,j} : Finset V) = {i,j,k} by ext; simp; tauto] at d
  have a := (squareSyzygy_field_member Y i).1
  rw [a.square q,d]
  ring

end Conway99.Correspondence
