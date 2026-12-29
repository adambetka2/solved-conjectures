module

public import Conway99.NeighborPairs
public import Conway99.ZeroNeighbors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

variable {Q U : Finset V}

lemma neighborhood_mass (h : G.IsSRGWith 99 14 1 2)
    (c : U = G.neighborFinset x ∩ P) (d : Q = G.neighborFinset x \ P) :
    mass G U U - mass G Q Q = (U.card : ℤ) - Q.card := by
  have a : U ⊆ G.neighborFinset x := by rw [c]; exact inter_subset_left
  have b : Q ⊆ G.neighborFinset x := by rw [d]; exact sdiff_subset
  have v := mass_partition G U (G.neighborFinset x) P
  have w := mass_partition G Q (G.neighborFinset x) P
  rw [← c,← d,mate_count h a] at v
  rw [← c,← d,mate_count h b, mass_symm Q U] at w
  linarith

lemma Sides.neighbor_edges (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (u : x ∈ N)
    (c : U = G.neighborFinset x ∩ P) (d : Q = G.neighborFinset x \ P) :
    mass G U P + mass G (N.erase x) Q + Q.card = 12 + 2 * (N.card : ℤ) - hit G N x := by
  have a : U ⊆ P := by rw [c]; exact inter_subset_right
  have b : Q ⊆ G.neighborFinset x := by rw [d]; exact sdiff_subset
  have l : mass G U P = mass G N U := by
    rw [mass_symm N U, mass,mass]
    refine sum_congr rfl fun i m => ?_
    have e := s.row p i
    rw [s.pos (a m)] at e
    linarith
  have j : mass G (N.erase x) Q + Q.card = mass G N Q := by
    rw [mass,sum_erase_eq_sub u,full_contact b,mass]
    ring
  have r := mass_partition G N (G.neighborFinset x) P
  rw [← c,← d,center_count h u] at r
  linarith

theorem Sides.contact_limit (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (u : x ∈ N) :
    let Q := G.neighborFinset x \ P
    3 * mass G Q Q + hit G N x * (13 - hit G N x) + 2 * mass G (N.erase x) Q ≤
      10 + 2 * (N.card : ℤ) := by
  intro Q
  let U := G.neighborFinset x ∩ P
  have c : U = G.neighborFinset x ∩ P := rfl
  have d : Q = G.neighborFinset x \ P := rfl
  have a : (U.card : ℤ) = 8 + hit G N x := by
    have j := s.row p x
    rw [s.neg u, Transport.hit_card G P] at j
    rw [c, show G.neighborFinset x ∩ P = P.filter (G.Adj x) by ext; simp [and_comm]]
    omega
  have b : (Q.card : ℤ) = 6 - hit G N x := by
    have t : Q.card + U.card = 14 := by
      rw [c,d,card_sdiff_add_card_inter, _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular]
    omega
  have v := s.neighbor_edges p h u c d
  have k := neighborhood_mass h c d
  have l := split_contacts h (disjoint_right.mp s.1 u) c d
  rw [b] at l
  have w := (s.sizes p h).1
  linarith

theorem Sides.matching (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (c : N.card ≤ 5) (u : x ∈ N) : hit G N x ≤ 1 := by
  have w := s.contact_limit p h u
  let Q := G.neighborFinset x \ P
  have z : hit G N x ≤ 5 := by
    rw [Transport.hit_card]
    have t := card_filter_le N (G.Adj x)
    omega
  by_contra! e
  have t : (N.card : ℤ) ≤ 5 := by omega
  dsimp only at w
  nlinarith [mass_nonneg (G := G) Q Q, mass_nonneg (G := G) (N.erase x) Q]

theorem Sides.third_pos (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (c : N.card ≤ 4) (u : x ∈ N) (v : y ∈ N)
    (e : G.Adj x y) {z : V} (b : G.Adj x z) (d : G.Adj y z) : z ∈ P := by
  let Q := G.neighborFinset x \ P
  have i : y ∈ Q := mem_sdiff.mpr ⟨by simpa using e,disjoint_right.mp s.1 v⟩
  have j : y ∈ N.erase x := mem_erase.mpr ⟨e.ne.symm,v⟩
  have l : hit G N x = 1 :=
    le_antisymm (s.matching p h (by omega) u) (cap_of_adj e v)
  by_contra w
  have k : z ∈ Q := mem_sdiff.mpr ⟨by simpa using b,w⟩
  have t := cap_of_adj d k
  have a : 1 ≤ mass G (N.erase x) Q :=
    t.trans (single_le_sum (f := hit G Q) (fun _ _ => hit_nonneg _ _) j)
  have f : 1 ≤ mass G Q Q :=
    t.trans (single_le_sum (f := hit G Q) (fun _ _ => hit_nonneg _ _) i)
  have r := s.contact_limit p h u
  dsimp only at r
  rw [l] at r
  obtain ⟨m,hm⟩ := mass_even G Q
  unfold Q at a f hm
  omega

end Conway99.Shift
