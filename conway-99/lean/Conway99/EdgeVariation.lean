module

public import Conway99.UniformTrace

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ} {x u v : V}

def variation (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (d : V → ℤ) :=
  ∑ i, ∑ j, edge G i j * |d i - d j|

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Selection.corner (t : Selection G P) (a : G.Adj x u) (b : G.Adj x v) (c : G.Adj u v) :
    P x v = P x u := (t.symmetric x v).trans (t.triangle b.symm a c)

lemma Selection.compare (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) (x u : V) :
    flagSum G x u (fun y v => difference P x v y u) = edge G x u * (loadAt P x - loadAt P u) := by
  by_cases a : G.Adj x u
  · obtain ⟨v,b,c⟩ := Diagonal.triangle h a
    unfold difference
    rw [flag_sub G x u (fun _ z => P x z) (fun y _ => P u y),
      flag_star h a b c (P x) (fun _ e => t.support e),
      flag_reflect G x u (fun _ z => P u z),flag_star h a.symm c b (P u) (fun _ e => t.support e),
      t.corner a b c,t.corner a.symm c b,t.symmetric u x]
    simp [edge,a,loadAt]
  simp [flag_zero a,edge,a]

lemma flag_abs (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x u : V) (f : V → V → ℤ) :
    |flagSum G x u f| ≤ flagSum G x u (fun y v => f y v ^ 2) := by
  unfold flagSum
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
  split
  · rcases le_or_gt 0 (f y v) with a|a
    · rw [abs_of_nonneg a]
      nlinarith [Int.le_self_sq (f y v)]
    rw [abs_of_neg a]
    nlinarith [Int.le_self_sq (-f y v)]
  simp

theorem Selection.variation_le (t : Selection G P) (h : G.IsSRGWith 99 14 1 2) :
    variation G (loadAt P) ≤ totalEnergy (change G P) := by
  rw [square_energy h t.weights,linkEnergy,
    ← square_reflect G (fun x u y v => difference P x u y v ^ 2)]
  refine sum_le_sum fun x _ => sum_le_sum fun u _ => ?_
  have q := flag_abs G x u (fun y v => difference P x v y u)
  rw [t.compare h,abs_mul,abs_of_nonneg (show 0 ≤ edge G x u by unfold edge; split <;> simp)] at q
  exact q

lemma variation_mark (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    variation G (mark S) = 2 * (14 * S.card - mass G S S) := by
  have E (i j : V) : edge G i j * |mark S i - mark S j| =
      mark S i * edge G i j + edge G i j * mark S j -
      2 * (mark S i * (edge G i j * mark S j)) := by
    unfold mark
    split_ifs <;> norm_num
    ring
  have a (i : V) : ∑ j, edge G i j * mark S j = hit G S i := by
    simp [mark,hit,mul_ite]
  simp only [variation,E,sum_sub_distrib,sum_add_distrib,← mul_sum,degree h,a,total h]
  rw [sum_mark,sum_mark]
  simp [mass]
  ring

lemma variation_compl (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    variation G (mark Sᶜ) = variation G (mark S) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have a (z : V) : mark Sᶜ z = 1 - mark S z := by
    by_cases w : z ∈ S <;> simp [mark,w]
  rw [a,a,sub_sub_sub_cancel_left,abs_sub_comm]

omit [Fintype V] in
lemma mass_simple (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    mass G S S ≤ (S.card : ℤ) * (S.card - 1) := by
  have q (x : V) (m : x ∈ S) : hit G S x ≤ (S.card : ℤ) - 1 := by
    rw [hit_card]
    have r : S.filter (G.Adj x) ⊆ S.erase x := by
      exact fun _ e => mem_erase.mpr ⟨(mem_filter.mp e).2.ne.symm,(mem_filter.mp e).1⟩
    have := card_le_card r
    rw [card_erase_of_mem m] at this
    have := card_pos.mpr ⟨x,m⟩
    omega
  have u := sum_le_sum (s := S) q
  simpa [mass,mul_sub] using u

lemma variation_small (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (l : 1 ≤ S.card) (u : S.card ≤ 49) :
    28 ≤ variation G (mark S) ∧ (2 ≤ S.card → 52 ≤ variation G (mark S)) ∧
    (3 ≤ S.card → 72 ≤ variation G (mark S)) := by
  rw [variation_mark h]
  have v := mass_simple G S
  have w := internal_bound h S
  have a : (1 : ℤ) ≤ S.card := by omega
  have b : (S.card : ℤ) ≤ 49 := by omega
  by_cases e : (S.card : ℤ) ≤ 8
  · refine ⟨?_,fun c => ?_,fun c => ?_⟩
    · nlinarith
    · have : (2 : ℤ) ≤ S.card := by omega
      nlinarith
    · have : (3 : ℤ) ≤ S.card := by omega
      nlinarith
  have t : 72 ≤ 2 * (14 * (S.card : ℤ) - mass G S S) := by
    have : (9 : ℤ) ≤ S.card := by omega
    nlinarith
  omega

lemma variation_cut (h : G.IsSRGWith 99 14 1 2) {S : Finset V}
    (l : 1 ≤ S.card) (u : S.card < 99) :
    28 ≤ variation G (mark S) ∧ (2 ≤ S.card → S.card ≤ 97 → 52 ≤ variation G (mark S)) ∧
    (3 ≤ S.card → S.card ≤ 96 → 72 ≤ variation G (mark S)) := by
  by_cases c : S.card ≤ 49
  · obtain ⟨t,a,b⟩ := variation_small h l c
    exact ⟨t,fun m _ => a m,fun m _ => b m⟩
  have m : Sᶜ.card = 99 - S.card := by rw [card_compl,h.card]
  have a := variation_small (S := Sᶜ) h (by omega) (by omega)
  rw [variation_compl] at a
  omega

end Conway99.Transport
