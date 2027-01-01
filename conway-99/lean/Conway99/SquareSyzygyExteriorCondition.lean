module

public import Conway99.SquareSyzygyExteriorReadings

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

local notation "δ₀" => squareSyzygyExteriorPad G
local notation "P₀" => squareSyzygyExteriorRead G
local notation "T₀" => squareSyzygyExteriorMove G

theorem squareSyzygy_exterior_iff (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (f : Ω) (i : V) :
    (P₀) i X = (T₀) f i ↔
      ∀ j k, (L₀) i j k → X.val j k = (δ₀) f {i,j,k} - (δ₀) f (insert i (common G j k)) := by
  constructor
  · intro e j k l
    let S : ↥((Σ₀) i) := ⟨squareSyzygySignature G j k,
      mem_image.mpr ⟨(j,k),squareSyzygy_root_pair.mpr l,rfl⟩⟩
    let z := squareSyzygyExteriorRep i S
    have d : X.val z.1 z.2 = (δ₀) f {i,z.1,z.2} - (δ₀) f (insert i (common G z.1 z.2)) :=
      congrFun e S
    have q : (L₀) i z.1 z.2 ∧ squareSyzygySignature G z.1 z.2 = squareSyzygySignature G j k :=
      Classical.choose_spec (squareSyzygy_exterior_choice i S)
    have a : Opposed G X.val := X.property.1
    rcases squareSyzygy_same_square q.2 (mem_across.mp l.flip.swap.1).1
      (mem_across.mp q.1.flip.swap.1).1 with ⟨b,c⟩|⟨b,c⟩|r
    · rwa [b,c] at d
    · rwa [b,c,a.symm.apply j k,pair_comm k j,common_symm G k j] at d
    rw [a.square r,d,r.parents h,r.rot.parents h,pair_comm k j]
    ring
  intro e
  funext S
  exact e _ _ (Classical.choose_spec (squareSyzygy_exterior_choice i S)).1

theorem squareSyzygy_exterior_local (h : G.IsSRGWith 99 14 1 2) (X : ↥(𝓜)) (i : V) :
    X ∈ LinearMap.ker ((P₀) i) ↔
      ∀ j k, j ∈ across G i → k ∈ far G i j → X.val j k = 0 := by
  have b := squareSyzygy_exterior_iff h X 0 i
  simp only [map_zero,Pi.zero_apply,sub_zero,squareSyzygy_exterior_level,and_imp] at b
  exact b

theorem squareSyzygy_exterior_circuit (h : G.IsSRGWith 99 14 1 2)
    (X : ↥(𝓜)) (f : Ω) (i : V) :
    (P₀) i X = (T₀) f i ↔
      ∀ j u k v, (L₀) i j k → circuit G j u k v →
        X.val j k = (δ₀) f {i,j,k} - (δ₀) f {i,u,v} := by
  rw [squareSyzygy_exterior_iff h]
  constructor
  · intro e j u k v l q
    rw [e j k l,q.parents h]
  intro e j k l
  obtain ⟨u,v,q⟩ := circuit_of_across h l.flip.swap.1
  rw [q.parents h]
  exact e j u k v l q

end Conway99.Correspondence
