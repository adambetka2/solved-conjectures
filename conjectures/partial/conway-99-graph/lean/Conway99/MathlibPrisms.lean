module

public import Conway99.PrismPairs
public import Conway99.MathlibAutomorphisms
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem triangleFinset_ofMathlib (K : _root_.SimpleGraph V) [DecidableRel K.Adj] :
    (SimpleGraph.ofMathlib K).triangleFinset = K.cliqueFinset 3 := by
  ext t
  rw [SimpleGraph.mem_triangleFinset, _root_.SimpleGraph.mem_cliqueFinset_iff,
    _root_.SimpleGraph.isNClique_iff, _root_.SimpleGraph.isClique_iff]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨fun u hu v hv huv => h u hu v hv huv, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨hc, fun u hu v hv huv => h hu hv huv⟩

theorem card_graphPrisms_le (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    ((Finset.univ.filter fun φ : Fin 6 → V => Function.Injective φ ∧
      ∀ i j : Fin 6, i < j →
        (K.Adj (φ i) (φ j) ↔ patAdj [0, 1, 3, 1, 10, 28] i j = true)).card : ℤ) ≤ 10235 := by
  have h1 := cnt_prism_le (isConway99_ofMathlib K h)
  unfold cnt copies at h1
  exact h1

theorem card_cliquePairs_three_le (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    (((K.cliqueFinset 3).powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => K.Adj e.1 e.2).card = 3).card ≤ 852 := by
  have h1 := card_trianglePairs_three_le (isConway99_ofMathlib K h)
  unfold trianglePairs crossEdges at h1
  rw [triangleFinset_ofMathlib] at h1
  exact h1

theorem card_cliquePairs_two_ge (K : _root_.SimpleGraph V) [DecidableRel K.Adj]
    (h : K.IsSRGWith 99 14 1 2) :
    1602 ≤ (((K.cliqueFinset 3).powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
      Disjoint L M ∧ ((L ×ˢ M).filter fun e => K.Adj e.1 e.2).card = 2).card := by
  have h1 := card_trianglePairs_two_ge (isConway99_ofMathlib K h)
  unfold trianglePairs crossEdges at h1
  rw [triangleFinset_ofMathlib] at h1
  exact h1

end Conway99
