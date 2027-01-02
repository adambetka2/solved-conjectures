module

public import Conway99.WingMatching

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Wing

open Finset Matrix Transport Correspondence Rigidity Diagonal

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "𝔽" => ZMod 3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z i j k : V} {f : V → 𝔽}

local notation "B" => G.adjMatrix ℤ

variable {P N Q R T : Finset V} {w : V → ℤ}

lemma three_square {u v s t : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (au : u ≤ 2) (av : v ≤ 2) (as' : s ≤ 2) (at' : t ≤ 2) (d : 3 ∣ u - v - s + t) :
    2 * (u - v - s + t)^2 ≤ 9 * ((u^2 - u) + (v^2 - v) + (s^2 - s) + (t^2 - t)) := by
  have lu := Shift.round u
  have lv := Shift.round v
  have ls := Shift.round s
  have lt := Shift.round t
  by_cases z : u - v - s + t = 0
  · rw [z]
    omega
  have q : u - v - s + t = 3 ∨ u - v - s + t = -3 := by omega
  have a : (u - v - s + t)^2 = 9 := by rcases q with q | q <;> rw [q] <;> norm_num
  have l (b : ℤ) (f : b ≤ 2) : b ≤ 1 ∨ b ^ 2 - b = 2 := by
    refine or_iff_not_imp_left.mpr fun g => ?_
    rw [show b = 2 by omega]
    norm_num
  have hu' := l u au
  have hv' := l v av
  have hs' := l s as'
  have ht' := l t at'
  omega

lemma contact_bound (h : G.IsSRGWith 99 14 1 2) (p : P ⊆ G.neighborFinset x)
    (ix : i ≠ x) : hit G P i ≤ 2 := by
  calc
    _ ≤ hit G (G.neighborFinset x) i :=
      sum_le_sum_of_subset_of_nonneg p fun _ _ _ => by unfold edge; split <;> norm_num
    _ ≤ 2 := by rw [hit_nbr h, ite_eq_right ix]; unfold edge; split <;> norm_num

lemma pair_bound (h : G.IsSRGWith 99 14 1 2) (p : P ⊆ G.neighborFinset x)
    (tx : x ∉ T) : ∑ i ∈ T, (hit G P i ^ 2 - hit G P i) ≤
      (P.card : ℤ) * (P.card - 1) := by
  have u := Shift.pair_limit h (insert x T) P
  rw [sum_insert tx, Shift.full_contact p] at u
  linarith [mass_nonneg (G := G) P P]

lemma split_eval (p : w = mark P - mark N - mark Q + mark R) (i : V) :
    (B *ᵥ w) i = hit G P i - hit G N i - hit G Q i + hit G R i := by
  rw [p, mulVec_add, mulVec_sub, mulVec_sub]
  have m (D : Finset V) : (B *ᵥ mark D) i = hit G D i := Shift.mark_hit G i D
  simp only [Pi.add_apply, Pi.sub_apply, m]

lemma balance_energy (h : G.IsSRGWith 99 14 1 2)
    (t : ∀ i ∈ T, i ≠ x ∧ i ≠ y) (tx : x ∉ T) (ty : y ∉ T)
    (p : P ⊆ G.neighborFinset x) (n : N ⊆ G.neighborFinset x)
    (q : Q ⊆ G.neighborFinset y) (r : R ⊆ G.neighborFinset y)
    (cq : Q.card = P.card) (cr : R.card = N.card)
    (a : w = mark P - mark N - mark Q + mark R)
    (d : ∀ i, 3 ∣ (B *ᵥ w) i) :
    2 * ∑ i ∈ T, (B *ᵥ w) i ^ 2 ≤
      18 * ((P.card : ℤ) * (P.card - 1) + (N.card : ℤ) * (N.card - 1)) := by
  have b (i : V) (m : i ∈ T) := three_square
    (hit_nonneg (G := G) P i) (hit_nonneg N i) (hit_nonneg Q i) (hit_nonneg R i)
    (contact_bound h p (t i m).1) (contact_bound h n (t i m).1)
    (contact_bound h q (t i m).2) (contact_bound h r (t i m).2)
    (by rw [← split_eval (G := G) a]; exact d i)
  have l := sum_le_sum b
  simp only [← split_eval (G := G) a, ← mul_sum, sum_add_distrib] at l
  have yq := pair_bound h q ty
  have yr := pair_bound h r ty
  rw [cq] at yq
  rw [cr] at yr
  linarith only [l, pair_bound h p tx, pair_bound h n tx, yq, yr]

lemma narrow_energy (h : G.IsSRGWith 99 14 1 2) (e : x ≠ y)
    (p : P ⊆ G.neighborFinset x) (n : N ⊆ G.neighborFinset x)
    (q : Q ⊆ G.neighborFinset y) (r : R ⊆ G.neighborFinset y)
    (cq : Q.card = P.card) (cr : R.card = N.card)
    (a : w = mark P - mark N - mark Q + mark R)
    (d : ∀ i, 3 ∣ (B *ᵥ w) i)
    (u : (B *ᵥ w) x = (P.card : ℤ) - N.card)
    (v : (B *ᵥ w) y = (N.card : ℤ) - P.card)
    (l : ∑ i, (B *ᵥ w) i ^ 2 = 24 * ((P.card : ℤ) + N.card))
    (g : P.card + N.card ≤ 8) : P.card + N.card = 0 := by
  let T := (univ.erase x).erase y
  have t : ∀ i ∈ T, i ≠ x ∧ i ≠ y := by simp [T, and_comm]
  have tx : x ∉ T := by simp [T]
  have ty : y ∉ T := by simp [T]
  have dx := d x
  rw [u] at dx
  have k : 3 ∣ (P.card : ℤ) + N.card := by
    have j : 9 ∣ 24 * ((P.card : ℤ) + N.card) := by
      rw [← l]
      refine dvd_sum fun i _ => ?_
      exact pow_dvd_pow_of_dvd (d i) 2
    omega
  have l' : (∑ i ∈ T, (B *ᵥ w) i ^ 2) + ((N.card : ℤ) - P.card)^2 +
      ((P.card : ℤ) - N.card)^2 = 24 * ((P.card : ℤ) + N.card) := by
    rw [← sum_erase_add _ _ (mem_univ x),
      ← sum_erase_add _ _ (show y ∈ univ.erase x by simp [e.symm]), u, v] at l
    exact l
  by_cases z : P.card = 0 ∨ N.card = 0
  · have j : ∑ i ∈ T, (B *ᵥ w) i ^ 2 = 0 := by
      apply sum_eq_zero
      intro i m
      have j := d i
      rw [split_eval (G := G) a] at j ⊢
      have zero (S : Finset V) (b : S.card = 0) : hit G S i = 0 := by
        simp [card_eq_zero.mp b, hit]
      have hp := hit_nonneg (G := G) P i
      have hn := hit_nonneg (G := G) N i
      have hq := hit_nonneg (G := G) Q i
      have hr := hit_nonneg (G := G) R i
      have ap := contact_bound h p (t i m).1
      have an := contact_bound h n (t i m).1
      have aq := contact_bound h q (t i m).2
      have ar := contact_bound h r (t i m).2
      have c : hit G P i - hit G N i - hit G Q i + hit G R i = 0 := by
        rcases z with z | z
        · rw [zero P z, zero Q (cq.trans z)] at j ⊢
          omega
        · rw [zero N z, zero R (cr.trans z)] at j ⊢
          omega
      rw [c, zero_pow (by decide : 2 ≠ 0)]
    by_contra f
    have a1 : 0 < (P.card : ℤ) + N.card := by omega
    have a2 : (P.card : ℤ) + N.card < 12 := by omega
    nlinarith [mul_pos a1 (sub_pos.mpr a2), Nat.cast_nonneg (α := ℤ) P.card,
      Nat.cast_nonneg (α := ℤ) N.card]
  have b := balance_energy h t tx ty p n q r cq cr a d
  rw [show P.card = 3 by omega, show N.card = 3 by omega] at b l'
  norm_num at b l'
  omega

end Conway99.Ternary.Wing
