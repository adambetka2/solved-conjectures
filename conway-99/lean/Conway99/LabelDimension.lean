module

public import Conway99.TipCycle
public import Conway99.LineRank

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary

open Finset Matrix Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

theorem label_dimension (h : G.IsSRGWith 99 14 1 2) :
    Module.finrank (ZMod 3) (labels G) ≤ 10 := by
  by_contra! a
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
  obtain ⟨l,n,s⟩ := (full_plane h a x).2
  exact (localStar h x).no_three n s a

theorem incidence_rank (h : G.IsSRGWith 99 14 1 2) : 89 ≤ (incidence G).rank := by
  have a := (incidence G).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, h.card, finrank_range_mulVecLin] at a
  have b := label_dimension h
  unfold labels at b
  omega

theorem gram_rank (h : G.IsSRGWith 99 14 1 2) : 26 ≤ (lineGram G).rank := by
  have := rank_identity h
  have := label_dimension h
  omega

end Conway99.Ternary
