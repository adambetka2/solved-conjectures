module

public import Conway99.AdjacencyRigidity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Conway99.Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem good_surplus {i o j k : ℤ} (hi : 0 ≤ i) (ho : 0 ≤ o) (hj : 0 ≤ j)
    (a : i + 2 * o + j = 5) (b : o + 2 * j + k = 5)
    (ci : i = 0 ∨ 3 ≤ i) (ck : k = 0 ∨ 3 ≤ k) :
    4 + 4 * j ≤ 2 * (i - o) := by
  omega

theorem bad_surplus {i o j k : ℤ} (hi : 0 ≤ i)
    (balance : i + o = j + k) (budget : o + k ≤ 5) :
    2 * (o - i) ≤ 5 + j := by
  omega

theorem internal_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    7 * mass G S S ≤ 2 * (S.card : ℤ) ^ 2 - 34 * S.card + 594 := by
  have ha : ∀ x : V, 5 * hit G S x - 6 +
      (if x ∈ S then 6 * hit G S x - 24 else 0) ≤ hit G S x * hit G S x := by
    intro x
    split
    · have hh := hit_bound (hit G S x - 3)
      linarith
    · simpa using hit_bound (hit G S x)
  have L := sum_le_sum (s := univ) (fun x _ => ha x)
  rw [moment h, inter_self, sum_add_distrib, ← sum_filter,
    show univ.filter (· ∈ S) = S by ext; simp, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, total h] at L
  simp only [sum_const, nsmul_eq_mul, card_univ, h.card] at L
  unfold mass
  unfold mass at L
  push_cast at L
  linarith

theorem defect_lower (h : G.IsSRGWith 99 14 1 2) (S : Finset V)
    (charge : 16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S) :
    27 ≤ S.card := by
  by_contra! a
  have b : (S.card : ℤ) ≤ 26 := by omega
  have d := internal_bound h S
  nlinarith [mul_le_mul_of_nonneg_right b (Int.natCast_nonneg S.card)]

theorem fan_bound (h : G.IsSRGWith 99 14 1 2) (y : V) (U R : Finset V)
    (hu : ∀ u ∈ U, G.Adj y u) (hy : y ∉ R) (hr : ∀ x ∈ R, hit G U x = 2) :
    2 * (R.card : ℤ) ≤ U.card * (U.card - 1 : ℤ) := by
  let f := fun x => hit G U x * hit G U x - hit G U x
  have pos : ∀ x, 0 ≤ f x := by
    intro x
    dsimp [f]
    have k := hit_nonneg (G := G) U x
    rcases eq_or_lt_of_le k with e | e
    · rw [← e]; simp
    · nlinarith
  have L : ∑ x ∈ insert y R, f x ≤ ∑ x, f x := sum_le_univ_sum_of_nonneg pos
  have hy' : hit G U y = U.card := by
    unfold hit
    rw [sum_congr rfl (g := fun _ => (1 : ℤ)) (fun u m => by simp [edge, hu u m])]
    simp
  have hR : ∑ x ∈ R, f x = 2 * R.card := by
    rw [sum_congr rfl (g := fun _ => (2 : ℤ)) (fun x m => by simp [f, hr x m])]
    simp [mul_comm]
  rw [sum_insert hy, hR] at L
  dsimp only [f] at L
  rw [hy', sum_sub_distrib, moment h, total h, inter_self] at L
  linarith [mass_nonneg (G := G) U U]

def flow (B : V → V → ℤ) (P : Finset V) (y : V) : ℤ := ∑ z ∈ P, B z y

def rev (B : V → V → ℤ) (y z : V) := B z y

def admissible (s : Prop) (i o j k : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ o ∧ 0 ≤ j ∧ i + o = j + k ∧ o + k ≤ 5 ∧
  (¬s → i + 2 * o + j = 5 ∧ o + 2 * j + k = 5 ∧ (i = 0 ∨ 3 ≤ i) ∧ (k = 0 ∨ 3 ≤ k))

def side (S P Q : Finset V) (B : V → V → ℤ) :=
  ∀ y ∈ P, admissible (y ∈ S) (flow B P y) (flow (rev B) P y)
    (flow B Q y) (flow (rev B) Q y)

omit [Fintype V] in
lemma side_bound {S P Q : Finset V} {B : V → V → ℤ} (a : side S P Q B) :
    4 * (P.card : ℤ) ≤ 9 * ∑ y ∈ P, mark S y +
      ∑ y ∈ P, ∑ z ∈ Q, (2 * mark S y - 1) * B z y := by
  have L : ∀ y ∈ P, 4 ≤ 9 * mark S y +
      (∑ z ∈ Q, (2 * mark S y - 1) * B z y) +
      2 * (flow B P y - flow (rev B) P y) := by
    intro y m
    obtain ⟨i,o,j,bal,bud,w⟩ := a y m
    rw [← mul_sum]
    change 4 ≤ 9 * mark S y + (2 * mark S y - 1) * flow B Q y + _
    by_cases e : y ∈ S
    · have h := bad_surplus i bal bud
      simp only [mark, ite_eq_left e]
      linarith
    · obtain ⟨u,v,c,d⟩ := w e
      have h := good_surplus i o j u v c d
      simp only [mark, ite_eq_right e]
      linarith
  have M := sum_le_sum L
  have eq : ∑ y ∈ P, flow B P y = ∑ y ∈ P, flow (rev B) P y := by
    unfold flow rev
    rw [sum_comm]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, eq,
    sum_const, nsmul_eq_mul] at M
  linarith

omit [Fintype V] in
theorem root_charge {S P Q : Finset V} {B : V → V → ℤ} (hB : ∀ y z, 0 ≤ B y z)
    (a : side S P Q B) (b : side S Q P (rev B)) (size : P.card + Q.card = 42) :
    168 ≤ 9 * ((∑ y ∈ P, mark S y) + ∑ z ∈ Q, mark S z) +
    2 * ∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y := by
  have l := side_bound a
  have r := side_bound b
  rw [sum_comm (s := P) (t := Q)] at l
  have h : (∑ z ∈ Q, ∑ y ∈ P, (2 * mark S y - 1) * B z y) +
      (∑ z ∈ Q, ∑ y ∈ P, (2 * mark S z - 1) * B z y) ≤
      2 * ∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have e : 0 ≤ (1 - mark S y) * (1 - mark S z) :=
      mul_nonneg (by unfold mark; split <;> norm_num) (by unfold mark; split <;> norm_num)
    linarith [mul_nonneg e (hB z y)]
  unfold rev at r
  have sz : (P.card : ℤ) + Q.card = 42 := by exact_mod_cast size
  linarith

omit [Fintype V] in
lemma exchange (T S : Finset V) (f : V → ℤ) :
    ∑ y ∈ T, mark S y * f y = ∑ y ∈ S, if y ∈ T then f y else 0 := by
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext
  simp [and_comm]

def fan (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (P : V → Finset V)
    (y : V) (n : ℕ) :=
  ∃ U : Finset V, U.card = n ∧ (∀ u ∈ U, G.Adj y u) ∧
    ∀ x ∈ R, y ∈ P x → x ≠ y ∧ hit G U x = 2

lemma single_charge (h : G.IsSRGWith 99 14 1 2) (R S : Finset V) (P : V → Finset V)
    (a : ∀ y ∈ S, fan G R P y 7) :
    (∑ x ∈ R, ∑ y ∈ P x, mark S y) ≤ 21 * (S.card : ℤ) := by
  have t : ∀ x, ∑ y ∈ P x, mark S y = ∑ y ∈ S, if y ∈ P x then (1 : ℤ) else 0 :=
    fun x => by simpa using exchange (P x) S (fun _ => 1)
  simp_rw [t]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ S, (21 : ℤ) := by
      refine sum_le_sum fun y m => ?_
      obtain ⟨U, c, u, f⟩ := a y m
      have l := fan_bound h y U (R.filter (fun x => y ∈ P x)) u
        (by simp only [mem_filter]; exact fun e => (f _ e.1 e.2).1 rfl)
        (fun x hx => (f x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2)
      rw [c] at l
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      omega
    _ = _ := by simp [mul_comm]

omit [Fintype V] in
lemma cross_exchange (P Q S : Finset V) (B : V → V → ℤ) :
    (∑ z ∈ Q, ∑ y ∈ P, mark S y * mark S z * B z y) =
      ∑ z ∈ S, ∑ y ∈ S, if z ∈ Q ∧ y ∈ P then B z y else 0 := by
  calc
    _ = ∑ z ∈ Q, mark S z * ∑ y ∈ S, if y ∈ P then B z y else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [← exchange P S (B z), mul_sum]
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [exchange]
      refine sum_congr rfl fun z _ => ?_
      by_cases m : z ∈ Q <;> simp [m]

lemma cross_charge (h : G.IsSRGWith 99 14 1 2) (R S : Finset V) (P Q : V → Finset V)
    (B : V → V → ℤ) (hn : ∀ y z, 0 ≤ B y z)
    (orient : ∀ y z, B y z + B z y = edge G y z)
    (a : ∀ z ∈ S, ∀ y ∈ S, 0 < B z y →
      fan G (R.filter (fun x => y ∈ P x)) Q z 6) :
    2 * (∑ x ∈ R, ∑ z ∈ Q x, ∑ y ∈ P x, mark S y * mark S z * B z y) ≤
      15 * mass G S S := by
  have e : mass G S S = 2 * (∑ z ∈ S, ∑ y ∈ S, B z y) := by
    unfold mass hit
    simp_rw [← orient, sum_add_distrib]
    rw [sum_comm (f := fun z y => B y z)]
    ring
  simp_rw [cross_exchange]
  rw [sum_comm, e]
  suffices l : (∑ z ∈ S, ∑ x ∈ R, ∑ y ∈ S,
      if z ∈ Q x ∧ y ∈ P x then B z y else 0) ≤ 15 * ∑ z ∈ S, ∑ y ∈ S, B z y by
    linarith
  rw [mul_sum]
  refine sum_le_sum fun z mz => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y my => ?_
  rcases eq_or_lt_of_le (hn z y) with q | q
  · simp [← q]
  obtain ⟨U,c,u,f⟩ := a z mz y my q
  let T := R.filter (fun x => z ∈ Q x ∧ y ∈ P x)
  have t : ∀ x ∈ T, x ≠ z ∧ hit G U x = 2 := by
    intro x hx
    obtain ⟨r,zq,yp⟩ := mem_filter.mp hx
    exact f x (mem_filter.mpr ⟨r,yp⟩) zq
  have l := fan_bound h z U T u (fun w => (t _ w).1 rfl) (fun x hx => (t x hx).2)
  rw [c] at l
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (show (T.card : ℤ) ≤ 15 by omega) q.le

theorem transport_bound (h : G.IsSRGWith 99 14 1 2) (S : Finset V) (P Q : V → Finset V)
    (B : V → V → ℤ) (hn : ∀ y z, 0 ≤ B y z)
    (orient : ∀ y z, B y z + B z y = edge G y z)
    (hp : ∀ x ∈ Sᶜ, side S (P x) (Q x) B)
    (hq : ∀ x ∈ Sᶜ, side S (Q x) (P x) (rev B))
    (size : ∀ x ∈ Sᶜ, (P x).card + (Q x).card = 42)
    (fp : ∀ y ∈ S, fan G Sᶜ P y 7)
    (fq : ∀ z ∈ S, fan G Sᶜ Q z 7)
    (fc : ∀ z ∈ S, ∀ y ∈ S, 0 < B z y →
      fan G (Sᶜ.filter (fun x => y ∈ P x)) Q z 6) :
    16632 ≤ 546 * (S.card : ℤ) + 15 * mass G S S := by
  have l := sum_le_sum (s := Sᶜ) (fun x m => root_charge hn (hp x m) (hq x m) (size x m))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_add_distrib] at l
  have c : (Sᶜ.card : ℤ) + S.card = 99 := by
    exact_mod_cast (card_compl_add_card S).trans h.card
  linarith [single_charge h Sᶜ S P fp, single_charge h Sᶜ S Q fq,
    cross_charge h Sᶜ S P Q B hn orient fc]

end Conway99.Transport
