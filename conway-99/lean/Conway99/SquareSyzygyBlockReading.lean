module

public import Conway99.SquareSyzygyFreeRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

variable {h : G.IsSRGWith 99 14 1 2}
local notation "T" => squareSyzygyTriples G

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ}

noncomputable def squareSyzygyKeep (h : G.IsSRGWith 99 14 1 2) :
    (↥(squareSyzygyTriples G) → ℚ) →ₗ[ℚ] (↥(squareSyzygyFree h) → ℚ) where
  toFun g s := g ⟨s.val,(mem_sdiff.mp s.2).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def squareSyzygyPad (h : G.IsSRGWith 99 14 1 2) :
    (↥(squareSyzygyFree h) → ℚ) →ₗ[ℚ] (↥(squareSyzygyTriples G) → ℚ) where
  toFun g s := if m : s.val ∈ squareSyzygyFree h then g ⟨s.val,m⟩ else 0
  map_add' _ _ := by funext; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

lemma squareSyzygy_keep_pad (h : G.IsSRGWith 99 14 1 2) (f : ↥(squareSyzygyFree h) → ℚ) :
    squareSyzygyKeep h (squareSyzygyPad h f) = f := by
  funext s
  exact dite_eq_left s.property

lemma squareSyzygy_pad_value (h : G.IsSRGWith 99 14 1 2) (g : Ω) (s : Finset V)
    (n : s ∉ squareSyzygyPaths G ∪ squareSyzygyWings h) :
    (δ₀) (squareSyzygyPad h (squareSyzygyKeep h g)) s = (δ₀) g s := by
  by_cases a : s ∈ T
  · have l : s ∈ squareSyzygyFree h := mem_sdiff.mpr ⟨a,n⟩
    simp [squareSyzygyExtend,squareSyzygyPad,squareSyzygyKeep,a,l]
  simp [squareSyzygyExtend,a]

theorem squareSyzygy_pad_block (h : G.IsSRGWith 99 14 1 2) (g : Ω) (i : V) :
    squareSyzygyBlock G i ((G₀) (squareSyzygyPad h (squareSyzygyKeep h g)) i) =
      squareSyzygyBlock G i ((G₀) g i) := by
  let f := squareSyzygyPad h (squareSyzygyKeep h g)
  ext j k
  change signProjection G (squareSyzygySlice G i f) j k =
    signProjection G (squareSyzygySlice G i g) j k
  by_cases a : k.val ∈ across G j.val
  · obtain ⟨u,v,q⟩ := circuit_of_across h a
    apply mul_left_cancel₀ (show (2 : ℚ) ≠ 0 from by norm_num)
    rw [squareSyzygy_difference h f i q,squareSyzygy_difference h g i q,
      squareSyzygy_pad_value h g _ (squareSyzygy_free_before h j.2 k.2 a),
      squareSyzygy_pad_value h g _ (squareSyzygy_free_after h j.2 k.2 q)]
  rw [sign_apply,sign_apply,ite_eq_right a,ite_eq_right a]

noncomputable def squareSyzygyFreeBlock (h : G.IsSRGWith 99 14 1 2) (i : V) :
    (↥(squareSyzygyFree h) → ℚ) →ₗ[ℚ] ↥(squareSyzygyRaw G i) :=
  ((squareSyzygyBlock G i).comp
    (((signProjection G).comp (squareSyzygySlice G i)).comp
      (squareSyzygyPad h))).codRestrict (squareSyzygyRaw G i)
    (fun _ => ⟨_,(sign_proj h).map_mem _,rfl⟩)

theorem squareSyzygy_keep_block (h : G.IsSRGWith 99 14 1 2) (g : Ω) (i : V) :
    (squareSyzygyFreeBlock h i (squareSyzygyKeep h g)).val =
    squareSyzygyBlock G i ((G₀) g i) := squareSyzygy_pad_block h g i

end Conway99.Correspondence
