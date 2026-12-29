module

public import Conway99.NeutralLength
public import Conway99.SquareReversal

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

open Transport

omit [Fintype V] [DecidableEq V] in
lemma cap_of_adj (e : G.Adj x y) (m : y ∈ P) : 1 ≤ hit G P x := by
  have b := hit_nonneg (G := G) P x
  by_contra! r
  exact hit_zero (show hit G P x = 0 by omega) m e

lemma outside_sum {z : V} (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z)
    (u : y ∉ P) (v : z ∉ P) :
    ∑ i ∈ exterior G x y z, mark P i = hit G P x := by
  have r : y ∈ G.neighborFinset x := by simpa using e
  have t : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
  rw [exterior, sum_erase_eq_sub t, sum_erase_eq_sub r, mark_zero P u, mark_zero P v,
    sub_zero, sub_zero, hit_card]
  simp only [mark, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show (G.neighborFinset x).filter (· ∈ P) = P.filter (G.Adj x) by
    ext; simp [and_comm]]

lemma matching_limit (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (u : x ∉ P) (v : y ∉ P)
    (w : ∀ i ∈ P, G.Adj y i → ¬G.Adj x i ∧ ∀ j ∈ P, ¬G.Adj i j) :
    hit G P x + hit G P y ≤ 12 := by
  obtain ⟨z,a,b,_⟩ := one_parent h e
  have l : z ∉ P := fun t => (w z t b).1 a
  choose f hf uf using fun i (m : i ∈ exterior G x y z) => other_corner h e a b m
  choose d hd ud using fun i (m : i ∈ exterior G y x z) => other_corner h e.symm b a m
  have r : ∑ i ∈ exterior G y x z, mark P i =
      ∑ i ∈ exterior G x y z, (if m : i ∈ exterior G x y z then mark P (f i m) else 0) := by
    symm
    refine sum_bij' f d (fun i m => (hf i m).1) (fun j n => (hd j n).1) ?_ ?_ ?_
    · exact fun i m => (ud (f i m) (hf i m).1 i ⟨m,(hf i m).2.symm⟩).symm
    · exact fun j n => (uf (d j n) (hd j n).1 j ⟨n,(hd j n).2.symm⟩).symm
    · exact fun i m => dite_eq_left m
  rw [← outside_sum e a b v l, ← outside_sum e.symm b a u l, r, ← sum_add_distrib]
  have c : ∑ _i ∈ exterior G x y z, (1 : ℤ) = 12 := by
    have my : y ∈ G.neighborFinset x := by simpa using e
    have mz : z ∈ (G.neighborFinset x).erase y := mem_erase.mpr ⟨b.ne.symm, by simpa using a⟩
    rw [sum_const, nsmul_eq_mul, exterior, card_erase_of_mem mz, card_erase_of_mem my,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular]
    norm_num
  apply le_trans _ c.le
  refine sum_le_sum fun i m => ?_
  rw [dite_eq_left m]
  obtain ⟨n,t⟩ := hf i m
  simp only [exterior,mem_erase,_root_.SimpleGraph.mem_neighborFinset] at n
  by_cases j : f i m ∈ P
  · have l' : i ∉ P := fun ii => (w _ j n.2.2).2 i ii t.symm
    simp [mark,j,l']
  simp [mark,j]
  split <;> norm_num

lemma Sides.touch (s : Sides g P N) (p : Charged G 2 g) (m : x ∈ P) :
    (∃ i ∈ N, G.Adj x i) ↔ ∃ j ∈ P, G.Adj x j := by
  have r := s.row p x
  rw [s.pos m, hit_card, hit_card] at r
  have b : (N.filter (G.Adj x)).card = (P.filter (G.Adj x)).card := by omega
  rw [← filter_nonempty_iff, ← filter_nonempty_iff, ← card_pos, ← card_pos, b]

lemma Sides.forced_touch (s : Sides g P N) (p : Charged G 2 g) (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (u : x ∈ N) (v : y ∉ P) (l : y ∉ N) :
    ∃ i ∈ P, G.Adj y i ∧ ∃ j ∈ N, G.Adj i j := by
  by_contra! d
  have a := matching_limit h e (disjoint_right.mp s.1 u) v (by
    intro i m t
    refine ⟨fun b => d i m t x u b.symm, fun j n b => ?_⟩
    obtain ⟨k,w,r⟩ := (s.touch p m).mpr ⟨j,n,b⟩
    exact d i m t k w r)
  have by' : g y = 0 := by simp [s.2,mark,v,l]
  have bx := s.row p x
  have b := s.row p y
  rw [s.neg u] at bx
  rw [by'] at b
  linarith [hit_nonneg (G := G) N x, cap_of_adj e.symm u]

end Conway99.Shift
