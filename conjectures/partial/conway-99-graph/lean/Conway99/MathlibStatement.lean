module

public import Conway99.Statement
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section MathlibStatement

variable {V : Type*}

def SimpleGraph.toMathlib (G : SimpleGraph V) : _root_.SimpleGraph V where
  Adj := G.Adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨fun u => G.loopless u⟩

def SimpleGraph.ofMathlib (H : _root_.SimpleGraph V) : SimpleGraph V where
  Adj := H.Adj
  symm _ _ h := h.symm
  loopless _ := H.irrefl

instance SimpleGraph.toMathlibDecidableRel (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toMathlib.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

instance SimpleGraph.ofMathlibDecidableRel (H : _root_.SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (SimpleGraph.ofMathlib H).Adj :=
  inferInstanceAs (DecidableRel H.Adj)

@[simp] lemma SimpleGraph.toMathlib_adj (G : SimpleGraph V) (u w : V) :
    G.toMathlib.Adj u w ↔ G.Adj u w := Iff.rfl

@[simp] lemma SimpleGraph.ofMathlib_adj (H : _root_.SimpleGraph V) (u w : V) :
    (SimpleGraph.ofMathlib H).Adj u w ↔ H.Adj u w := Iff.rfl

lemma SimpleGraph.toMathlib_ofMathlib (H : _root_.SimpleGraph V) :
    (SimpleGraph.ofMathlib H).toMathlib = H := rfl

variable [Fintype V]

lemma SimpleGraph.toMathlib_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.toMathlib.neighborFinset u = G.neighborFinset u := by
  ext x
  simp

lemma SimpleGraph.toMathlib_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.toMathlib.degree u = G.degree u := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.toMathlib_neighborFinset,
    SimpleGraph.degree]

variable [DecidableEq V]

lemma SimpleGraph.toMathlib_card_commonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (u w : V) :
    Fintype.card (G.toMathlib.commonNeighbors u w) = (G.commonNeighborFinset u w).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext x
  simp [_root_.SimpleGraph.mem_commonNeighbors]

theorem isStronglyRegular_iff_isSRGWith (G : SimpleGraph V) [DecidableRel G.Adj]
    (v k lam mu : ℕ) :
    IsStronglyRegular G v k lam mu ↔ G.toMathlib.IsSRGWith v k lam mu := by
  constructor
  · intro h
    refine ⟨h.card_eq, ?_, ?_, ?_⟩
    · intro u
      rw [SimpleGraph.toMathlib_degree]
      exact h.degree_eq u
    · intro u w huw
      rw [SimpleGraph.toMathlib_card_commonNeighbors]
      exact h.card_commonNeighborFinset_adj huw
    · intro u w hne hnot
      rw [SimpleGraph.toMathlib_card_commonNeighbors]
      exact h.card_commonNeighborFinset_not_adj hne hnot
  · intro h
    refine ⟨h.card, ?_, ?_, ?_⟩
    · intro u
      rw [← SimpleGraph.toMathlib_degree]
      exact h.regular u
    · intro u w huw
      rw [← SimpleGraph.toMathlib_card_commonNeighbors]
      exact h.of_adj u w huw
    · intro u w hne hnot
      rw [← SimpleGraph.toMathlib_card_commonNeighbors]
      exact h.of_not_adj hne hnot

end MathlibStatement

theorem conway99Problem_iff_exists_isSRGWith :
    Conway99Problem ↔
      ∃ (H : _root_.SimpleGraph (Fin 99)) (_ : DecidableRel H.Adj), H.IsSRGWith 99 14 1 2 := by
  constructor
  · rintro ⟨G, inst, hG⟩
    exact ⟨G.toMathlib, inferInstance, (isStronglyRegular_iff_isSRGWith G 99 14 1 2).mp hG⟩
  · rintro ⟨H, inst, hH⟩
    refine ⟨SimpleGraph.ofMathlib H, inferInstance, ?_⟩
    exact (isStronglyRegular_iff_isSRGWith (SimpleGraph.ofMathlib H) 99 14 1 2).mpr hH

end Conway99
