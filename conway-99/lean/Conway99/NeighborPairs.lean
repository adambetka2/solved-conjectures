module

public import Conway99.SignMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

variable {Q U R : Finset V}

omit [Fintype V] in
lemma mass_partition (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) :
    mass G S (A ∩ B) + mass G S (A \ B) = mass G S A := by
  rw [mass_symm, mass_symm (G := G) S (A \ B), mass_symm (G := G) S A]
  exact sum_inter_add_sum_sdiff _ _ _

omit [DecidableEq V] in
lemma full_contact (c : Q ⊆ G.neighborFinset x) : hit G Q x = Q.card := by
  rw [Transport.hit_card, filter_true_of_mem]
  intro y m
  simpa using c m

lemma mate_count (h : G.IsSRGWith 99 14 1 2) (c : Q ⊆ G.neighborFinset x) :
    mass G Q (G.neighborFinset x) = Q.card := by
  have t (i : V) (m : i ∈ Q) : hit G (G.neighborFinset x) i = 1 := by
    have e : G.Adj i x := (show G.Adj x i by simpa using c m).symm
    rw [hit_nbr h, ite_eq_right e.ne, edge, ite_eq_left e]
    norm_num
  rw [mass, sum_congr rfl t, sum_const, nsmul_eq_mul, mul_one]

lemma center_count (h : G.IsSRGWith 99 14 1 2) (u : x ∈ N) :
    mass G N (G.neighborFinset x) = 12 + 2 * (N.card : ℤ) - hit G N x := by
  unfold mass
  simp only [hit_nbr h, sum_sub_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left u,
    sum_const, nsmul_eq_mul]
  rw [hit, sum_congr rfl (fun i (_ : i ∈ N) => Rigidity.symm (G := G) i x)]
  ring

lemma pair_capacity (h : G.IsSRGWith 99 14 1 2) (c : Q ⊆ G.neighborFinset x)
    (m : x ∉ R) (w : ∀ i ∈ R, hit G U i + hit G Q i = 2) :
    2 * (R.card : ℤ) + mass G Q Q ≤ (Q.card : ℤ) * (Q.card - 1) + 2 * mass G U R := by
  have d := pair_limit h (insert x R) Q
  rw [sum_insert m, full_contact c] at d
  have t : ∑ i ∈ R, (2 - 2*hit G U i) ≤ ∑ i ∈ R, (hit G Q i ^ 2 - hit G Q i) := by
    refine sum_le_sum fun i e => ?_
    have j := round (hit G U i)
    rw [show hit G Q i = 2 - hit G U i by linarith [w i e]]
    linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at t
  rw [mass_symm (G := G) U R]
  unfold mass at d ⊢
  linarith

lemma split_contacts (h : G.IsSRGWith 99 14 1 2)
    (ix : x ∉ P) (c : U = G.neighborFinset x ∩ P) (d : Q = G.neighborFinset x \ P) :
    2 * (P.card : ℤ) - 2 * U.card + mass G Q Q ≤
      (Q.card : ℤ) * (Q.card - 1) + 2 * (mass G U P - mass G U U) := by
  let R := P \ G.neighborFinset x
  have r : x ∉ R := fun t => ix (mem_sdiff.mp t).1
  have w (i : V) (e : i ∈ R) : hit G U i + hit G Q i = 2 := by
    obtain ⟨m,n⟩ := mem_sdiff.mp e
    have ie : i ≠ x := fun t => ix (t ▸ m)
    have a : ¬ G.Adj i x := fun j => n (by simpa using j.symm)
    rw [c,d,hit,hit,sum_inter_add_sum_sdiff]
    change hit G (G.neighborFinset x) i = _
    rw [hit_nbr h, ite_eq_right ie, edge, ite_eq_right a]
    norm_num
  have b := pair_capacity h (show Q ⊆ G.neighborFinset x by rw [d]; exact sdiff_subset) r w
  have l : R.card + U.card = P.card := by
    rw [c,inter_comm]
    exact card_sdiff_add_card_inter _ _
  have j : mass G U U + mass G U R = mass G U P := by
    have e : U = P ∩ G.neighborFinset x := c.trans (inter_comm _ _)
    conv_lhs => lhs; rhs; rw [e]
    exact mass_partition G _ _ _
  omega

end Conway99.Shift
