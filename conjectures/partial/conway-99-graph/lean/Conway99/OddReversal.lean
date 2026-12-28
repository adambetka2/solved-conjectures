module

public import Conway99.TriangleFrame

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {D : Finset V → ℤ} {p : Finset V → V → ℤ}

lemma odd_nonzero {d : ℤ} (q : Odd d) : d ≠ 0 := by
  rw [Int.odd_iff] at q
  omega

lemma odd_reverse {d a : ℤ} (u : Odd d) (v : Odd a) : d - 2*a ≡ -d [ZMOD 4] := by
  rw [Int.odd_iff] at u v
  unfold Int.ModEq
  omega

omit [Fintype V] in
lemma sign_propagation (od : ∀ s, Odd (D s)) (op : ∀ s i, i ∉ s → Odd (p s i))
    (law : ∀ s i, i ∉ s → D (insert i s) * D s = (D s - 2 * p s i)^2)
    (pos : ∀ s i, i ∉ s → 0 < (D s - 2 * p s i) * D s) (s : Finset V) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ Odd b ∧ D s * b^2 = D ∅ * a^2 ∧
      a ≡ (-1)^s.card * b [ZMOD 4] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,by norm_num,by norm_num,odd_one,rfl,by simp⟩
  | @insert i s e ih =>
    obtain ⟨a,b,ha,hb,ob,t,f⟩ := ih
    let r := D s - 2 * p s i
    have d := od s
    have h : r * D s > 0 := pos s i e
    have s2 := sq_pos_of_ne_zero (odd_nonzero d)
    refine ⟨a*(r*D s), b*(D s)^2, mul_pos ha h,mul_pos hb s2,ob.mul d.pow,?_,?_⟩
    · have l : D (insert i s) * D s = r^2 := law s i e
      calc
        _ = (D (insert i s) * D s) * (D s * b^2) * (D s)^2 := by ring
        _ = _ := by rw [l,t]; ring
    · have m : r * D s ≡ -D s * D s [ZMOD 4] :=
        (odd_reverse d (op s i e)).mul (Int.ModEq.refl _)
      rw [card_insert_of_notMem e,pow_succ]
      convert f.mul m using 1
      ring

theorem odd_reversal (n : Odd (Fintype.card V)) (od : ∀ s, Odd (D s))
    (op : ∀ s i, i ∉ s → Odd (p s i)) (ends : D univ = D ∅)
    (law : ∀ s i, i ∉ s → D (insert i s) * D s = (D s - 2 * p s i)^2) :
    ∃ s i, i ∉ s ∧ |p s i - D s| < |p s i| := by
  by_contra! h
  have pos (s : Finset V) (i : V) (e : i ∉ s) : 0 < (D s - 2 * p s i) * D s := by
    have a := sq_le_sq.mpr (h s i e)
    have b : Odd (D s - 2 * p s i) := by
      have c := Int.odd_iff.mp (od s)
      rw [Int.odd_iff]
      omega
    exact lt_of_le_of_ne (by nlinarith) (odd_nonzero (b.mul (od s))).symm
  obtain ⟨a,b,ha,hb,ob,t,f⟩ := sign_propagation od op law pos univ
  rw [ends] at t
  have w := mul_left_cancel₀ (odd_nonzero (od ∅)) t
  have r : a = b := by nlinarith
  rw [r,card_univ,n.neg_one_pow,neg_one_mul] at f
  rw [Int.odd_iff] at ob
  unfold Int.ModEq at f
  omega

end Conway99.Transport
