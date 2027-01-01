module

public import Conway99.SquareSyzygyExteriorTriples

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
open scoped Classical
local notation "W₀" => squareSyzygyOuterNodes G 0 0
local notation "R₀" => squareSyzygyRootPairs G 0 0
local notation "L₀" => SquareSyzygyLevel G 0 0
local notation "φ₀" => fun z : V × V => squareSyzygySignature G (Prod.fst z) (Prod.snd z)

local notation "Σ₀" => squareSyzygyExteriorSquares G
local notation "Ω" => (↥(W₀) → ℚ)
local notation "𝓜" => squareSpace G

lemma squareSyzygy_exterior_choice (i : V) (S : ↥((Σ₀) i)) :
    ∃ z : V × V, (L₀) i z.1 z.2 ∧ (φ₀) z = S.val := by
  obtain ⟨⟨j,k⟩,m,e⟩ := mem_image.mp S.property
  exact ⟨(j,k),squareSyzygy_root_pair.mp m,e⟩

noncomputable def squareSyzygyExteriorRep (i : V) (S : ↥((Σ₀) i)) :=
  Classical.choose (squareSyzygy_exterior_choice i S)

noncomputable def squareSyzygyExteriorPad (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyOuterNodes G 0 0) → ℚ) →ₗ[ℚ] (Finset V → ℚ) where
  toFun f S := if m : S ∈ squareSyzygyOuterNodes G 0 0 then f ⟨S,m⟩ else 0
  map_add' _ _ := by funext S; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext S; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

local notation "δ₀" => squareSyzygyExteriorPad G

lemma squareSyzygy_exterior_pad (f : Ω) (S : ↥(W₀)) : (δ₀) f S = f S := by
  simp [squareSyzygyExteriorPad,S.property]

noncomputable def squareSyzygyExteriorRead (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : ↥(squareSpace G) →ₗ[ℚ] (↥(squareSyzygyExteriorSquares G i) → ℚ) where
  toFun X S := let z := squareSyzygyExteriorRep i S; X.val z.1 z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def squareSyzygyExteriorMove (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (↥(squareSyzygyOuterNodes G 0 0) → ℚ) →ₗ[ℚ]
      (∀ i : V, ↥(squareSyzygyExteriorSquares G i) → ℚ) where
  toFun f i S := let z := squareSyzygyExteriorRep i S
                 squareSyzygyExteriorPad G f {i,z.1,z.2} -
                    squareSyzygyExteriorPad G f (insert i (common G z.1 z.2))
  map_add' _ _ := by
    funext i S
    simp only [map_add,Pi.add_apply]
    ring
  map_smul' _ _ := by
    funext i S
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub]

end Conway99.Correspondence
