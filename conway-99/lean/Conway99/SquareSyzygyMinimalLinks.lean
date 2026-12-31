module

public import Conway99.SquareSyzygyMinimalRows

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
lemma squareSyzygy_minimal_meeting (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (v₀ : (n₀) i = 4) (l : (L₀) i u v)
    (w : k ≠ v) (a : x ∈ common G i j) (b : x ∈ common G i u) :
    (n₀) x = 12 := by
  rcases squareSyzygy_minimal_cases h p q e (s.neighbor h p a) with m|m
  · obtain ⟨y,d⟩ := squareSyzygy_circuit_through h s.1 a
    obtain ⟨z,f⟩ := squareSyzygy_circuit_through h l.1 b
    have r := s.transfer h p d
    have n : ((R₀) x).card < 8 := by unfold squareSyzygyLoad at m; omega
    rcases r.root_single h p n z v (l.transfer h p f) with t|t|t
    · exact False.elim (w t.2.symm)
    · exact False.elim ((mem_across.mp s.swap.1).2 (t.1 ▸ f.2.2.2.2.2.symm))
    exact False.elim (squareSyzygy_minimal_clear h p q e s v₀
      ⟨y,mem_common.mpr ⟨d.2.2.2.2.2.symm,d.2.2.2.2.1⟩,
       z,mem_common.mpr ⟨f.2.2.2.2.2.symm,t.2.2.2.1.symm⟩,t.2.2.1⟩)
  exact m

theorem squareSyzygy_minimal_overlap (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180)
    (s : (L₀) i j k) (m : (n₀) i = 4) (d : circuit G j u k v)
    (l : x ∈ (K₀) i j k) (r : x ∈ (K₀) i u v) : (n₀) x = 12 := by
  have b := s.diagonal h p d
  rcases mem_union.mp l with a|a <;> rcases mem_union.mp r with c|c
  · exact squareSyzygy_minimal_meeting h p q e s m b d.2.2.2.2.1.ne a c
  · exact squareSyzygy_minimal_meeting h p q e s m b.swap d.2.2.2.1.ne.symm a c
  · exact squareSyzygy_minimal_meeting h p q e s.swap m b d.2.2.2.2.2.ne.symm a c
  exact squareSyzygy_minimal_meeting h p q e s.swap m b.swap d.2.2.1.ne a c

end Conway99.Correspondence
