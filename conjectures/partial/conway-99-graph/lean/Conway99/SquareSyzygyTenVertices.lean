module

public import Conway99.SquareSyzygyClawMinimum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
local notation "F₀" => projF G
local notation "χ₀" => marker
local notation "v₀" S => (F₀) *ᵥ (χ₀) S
variable (h : G.IsSRGWith 99 14 1 2)

variable {U : Finset V}

variable {i j k x y z u v a b : V}

include h in
lemma squareSyzygy_ten_cut (v : S.card = 10) (e : 40 ≤ (∑ i ∈ S, hit G S i)) (d : Disjoint S T) :
    (T.card = 1 → (∑ i ∈ T, hit G S i) ≤ 2) ∧ (T.card = 6 → (∑ i ∈ T, hit G S i) ≤ 11) := by
  have b := squareSyzygy_set_determinant h d
  have q := squareSyzygy_set_nonnegative h T
  have t := mul_le_mul_of_nonneg_right (show (S.card : ℤ)^2 + 27 * S.card -
    9 * (∑ i ∈ S, hit G S i) ≤ 10 by rw [v]; norm_num; omega) q
  have l := sum_nonneg (s:=T) fun i _ => hit_nonneg (G:=G) T i
  have u := b.trans t
  rw [v] at u
  constructor
  · intro p
    rw [p] at u
    norm_num at u
    by_contra! w
    nlinarith
  intro p
  rw [p] at u
  norm_num at u
  by_contra! w
  nlinarith

include h in
theorem squareSyzygy_ten_vertices (v : S.card = 10) :
    (∑ i ∈ S, hit G S i) ≤ 39 := by
  by_contra! p
  have w : 40 ≤ (∑ i ∈ S, hit G S i) := by omega
  let T := univ \ S
  let U := T.filter fun i => 2 ≤ hit G S i
  have d : Disjoint S T := disjoint_left.mpr fun _ m l => (mem_sdiff.mp l).2 m
  have e : U ⊆ T := filter_subset _ _
  have g : U.card < 6 := by
    by_contra! n
    obtain ⟨R,a,b⟩ := exists_subset_card_eq n
    have q := (squareSyzygy_ten_cut h v w (d.mono_right (a.trans e))).2 b
    have t := sum_le_sum (s:=R) fun _ m => (mem_filter.mp (a m)).2
    rw [sum_const,nsmul_eq_mul,b] at t
    omega
  have k (i) (m : i ∈ T) : hit G S i ≤ (1:ℤ) + if i ∈ U then 1 else 0 := by
    by_cases q : 2 ≤ hit G S i
    · have a := (squareSyzygy_ten_cut h v w
        (d.mono_right (singleton_subset_iff.mpr m))).1 (card_singleton i)
      rw [sum_singleton] at a
      rw [ite_eq_left (show i ∈ U from mem_filter.mpr ⟨m,q⟩)]
      exact a
    split <;> omega
  have l := sum_le_sum (s:=T) k
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,
    filter_mem_eq_inter,inter_eq_right.mpr e] at l
  have b : T.card = 89 := by
    rw [show T = univ \ S from rfl,card_sdiff_of_subset (subset_univ _),card_univ,h.card,v]
  have z : (∑ i ∈ S, hit G S i) + (∑ i ∈ T, hit G S i) = 140 := by
    rw [← sum_union d,show S ∪ T = univ from union_sdiff_of_subset (subset_univ S)]
    change mass G univ S = 140
    rw [mass_symm]
    simp [mass,hit,Rigidity.degree h,v]
  have u := squareSyzygy_set_nonnegative h S
  rw [v] at u
  norm_num at u
  omega

end Conway99.Correspondence
