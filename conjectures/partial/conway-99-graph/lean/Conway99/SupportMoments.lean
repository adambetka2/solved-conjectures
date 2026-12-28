module

public import Conway99.BalancedRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {S T P N : Finset V} {w : V → ℤ}

lemma sum_mark (T : Finset V) (f : V → ℤ) :
    ∑ x, mark T x * f x = ∑ x ∈ T, f x := by
  simp [mark,ite_mul]

lemma single_limit (h : G.IsSRGWith 99 14 1 2)
    (out : ∀ x ∉ S, hit G T x ≠ 1) :
    16 * (T.card : ℤ) - 2 * T.card ^ 2 ≤ S.card := by
  have B (x : V) : 2 * hit G T x - hit G T x * hit G T x ≤ mark S x := by
    unfold mark
    split
    · nlinarith [sq_nonneg (hit G T x - 1)]
    · rename_i e
      rcases lt_or_gt_of_ne (out x e) with a|a <;> nlinarith
  have z := sum_le_sum (s := univ) (fun x _ => B x)
  rw [sum_sub_distrib,← mul_sum,total h,moment h,inter_self,mark_sum] at z
  linarith [mass_nonneg (G := G) T T]

lemma union_limits (h : G.IsSRGWith 99 14 1 2) (sub : T ⊆ S) (a : ℤ)
    (out : ∀ x ∉ S, 3 * hit G T x - hit G T x * hit G T x ≤ a * hit G T x) :
    30 * (T.card : ℤ) - 2 * T.card ^ 2 + mass G T T ≤
      2 * S.card + a * (14 * T.card - mass G S T) ∧
    32 * (T.card : ℤ) - 2 * T.card ^ 2 - mass G T T ≤
      2 * S.card + a * (14 * T.card - mass G S T) := by
  let f (x : V) := 3 * hit G T x - hit G T x * hit G T x
  let g (x : V) := 2 * mark S x + a * (hit G T x - mark S x * hit G T x)
  have B (x : V) : f x ≤ g x ∧ f x ≤ g x - 2 * mark T x + 2 * (mark T x * hit G T x) := by
    have d := hit_nonneg (G := G) T x
    have q : f x ≤ 2 := by
      unfold f
      rcases le_or_gt (hit G T x) 1 with t|t <;> nlinarith
    unfold g
    by_cases tx : x ∈ T
    · simp only [mark,ite_eq_left tx,ite_eq_left (sub tx),one_mul,sub_self,mul_zero,add_zero,
        mul_one,zero_add,q,true_and]
      unfold f
      rcases le_or_gt (hit G T x) 0 with t|t <;> nlinarith
    rw [mark_zero T tx,mark]
    split
    · simp [q]
    · rename_i sx
      simpa [f] using out x sx
  have E : ∑ x, f x = 30 * (T.card : ℤ) - 2 * T.card ^ 2 + mass G T T := by
    unfold f
    rw [sum_sub_distrib,← mul_sum,total h,moment h,inter_self]
    ring
  have D : ∑ x, g x = 2 * (S.card : ℤ) + a * (14 * T.card - mass G S T) := by
    unfold g
    rw [sum_add_distrib,← mul_sum,mark_sum,← mul_sum,sum_sub_distrib,total h,sum_mark]
    rfl
  have l := sum_le_sum (s := univ) (fun x _ => (B x).1)
  have r := sum_le_sum (s := univ) (fun x _ => (B x).2)
  rw [E,D] at l
  rw [E,sum_add_distrib,sum_sub_distrib,D,← mul_sum,← mul_sum,mark_sum,sum_mark] at r
  unfold mass at *
  exact ⟨l,by linarith⟩

lemma high_union (h : G.IsSRGWith 99 14 1 2) (sub : T ⊆ S)
    (out : ∀ x ∉ S, hit G T x ≠ 1 ∧ hit G T x ≠ 2) :
    30 * (T.card : ℤ) - 2 * T.card ^ 2 + mass G T T ≤ 2 * S.card ∧
    32 * (T.card : ℤ) - 2 * T.card ^ 2 - mass G T T ≤ 2 * S.card := by
  have b (x : V) (hx : x ∉ S) : 3 * hit G T x - hit G T x * hit G T x ≤ 0 * hit G T x := by
    have ⟨u,v⟩ := out x hx
    have d : hit G T x ≤ 0 ∨ 3 ≤ hit G T x := by omega
    rcases d with t|t <;> nlinarith
  simpa only [zero_mul,add_zero] using union_limits h sub 0 b

lemma three_limit (h : G.IsSRGWith 99 14 1 2) (sub : T ⊆ S)
    (out : ∀ x ∉ S, hit G T x ≠ 1 ∧ hit G T x ≠ 2) :
    62 * (T.card : ℤ) - 4 * T.card ^ 2 ≤ 4 * S.card := by
  obtain ⟨u,v⟩ := high_union h sub out
  linarith

lemma pair_limit (h : G.IsSRGWith 99 14 1 2) (hd : Disjoint P N)
    (hp : P.card = 2) (hn : N.card = 2)
    (out : ∀ x ∉ S, hit G P x ≠ 1 ∧ hit G N x ≠ 1) :
    40 ≤ S.card := by
  have B (x : V) : 2 * hit G P x - hit G P x * hit G P x +
      (2 * hit G N x - hit G N x * hit G N x) - hit G P x * hit G N x ≤ mark S x := by
    have p := hit_nonneg (G := G) P x
    have n := hit_nonneg (G := G) N x
    have a : ∀ t : ℤ, t ≠ 1 → 2*t - t*t ≤ 0 := by
      intro t e
      rcases lt_or_gt_of_ne e with r|r <;> nlinarith
    have b : ∀ t : ℤ, 2*t - t*t ≤ 1 := fun t => by nlinarith [sq_nonneg (t-1)]
    unfold mark
    split
    · by_cases e : hit G P x = 1
      · rw [e]
        rcases le_or_gt (hit G N x) 0 with r|r <;> nlinarith
      nlinarith [a _ e,b (hit G N x)]
    · rename_i f
      nlinarith [a _ (out x f).1,a _ (out x f).2]
  have z := sum_le_sum (s := univ) (fun x _ => B x)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,total h,moment h,inter_self,
    disjoint_iff_inter_eq_empty.mp hd,card_empty,hp,hn,mark_sum] at z
  norm_num at z
  have u : 40 ≤ (S.card : ℤ) := by
    linarith [mass_nonneg (G := G) P P,mass_nonneg (G := G) N N,mass_nonneg (G := G) P N]
  omega

lemma sign_limit (h : G.IsSRGWith 99 14 1 2) (hd : Disjoint P N)
    (hp : P ⊆ S) (hq : N ⊆ S) (hn : N.card = P.card)
    (out : ∀ x ∉ S, hit G P x = hit G N x) :
    124 * (P.card : ℤ) - 24 * P.card ^ 2 ≤ 4 * S.card := by
  have B (x : V) : 2 * score (hit G P x) (hit G N x) ≤
      4 * mark S x - 2 * (mark P x + mark N x) +
      2 * (mark P x * hit G P x + mark P x * hit G N x +
        (mark N x * hit G P x + mark N x * hit G N x)) := by
    have p := hit_nonneg (G := G) P x
    have n := hit_nonneg (G := G) N x
    have a := score_le _ _ p n
    have c : score (hit G P x) (hit G N x) ≤ hit G P x + hit G N x + 1 := by
      by_cases f : hit G P x + hit G N x = 0
      · have pn : hit G P x = 0 ∧ hit G N x = 0 := by omega
        norm_num [score,pn.1,pn.2]
      omega
    by_cases t : x ∈ P
    · have nt := disjoint_left.mp hd t
      simp only [mark,ite_eq_left t,ite_eq_left (hp t),ite_eq_right nt]
      linarith
    by_cases u : x ∈ N
    · simp only [mark,ite_eq_left u,ite_eq_left (hq u),ite_eq_right t]
      linarith
    rw [mark_zero P t,mark_zero N u,mark]
    split
    · linarith
    · rename_i sx
      rw [out x sx]
      linarith [score_equal (hit G N x)]
  have z := sum_le_sum (s := univ) (fun x _ => B x)
  rw [← mul_sum,score_total h hd hn,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← mul_sum,← mul_sum,mark_sum,sum_add_distrib,mark_sum,mark_sum,hn,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_mark,sum_mark,sum_mark,sum_mark] at z
  change _ ≤ _ + 2 * (mass G P P + mass G P N + (mass G N P + mass G N N)) at z
  rw [mass_symm N P] at z
  linarith [mass_nonneg (G := G) P N]

end Conway99.Transport
