module

public import Conway99.PairExchange

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {X Y Z K : Matrix V V ℤ} {x y u v : V}

lemma other_sides (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x u) :
    ∃ v w, G.Adj x v ∧ G.Adj x w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ¬G.Adj u v ∧ ¬G.Adj u w ∧ ¬G.Adj v w := by
  obtain ⟨i,a,b⟩ := Diagonal.triangle h e
  obtain ⟨v,f,g,_,_,n,_⟩ := extra_direction h e a b
  obtain ⟨j,r,t⟩ := Diagonal.triangle h f.symm
  have z : ({u,i,v,j} : Finset V).card ≤ 4 := by
    have d : ({v,j} : Finset V).card ≤ 2 := card_le_two
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right d 1)) 1)
  have k : ¬ G.neighborFinset x ⊆ {u,i,v,j} := by
    intro w
    have p := (card_le_card w).trans z
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at p
    omega
  obtain ⟨w,m,l⟩ := not_subset.mp k
  have q : G.Adj x w := by simpa using m
  simp at l
  exact ⟨v,w,f.symm,q,n.symm,Ne.symm l.1,Ne.symm l.2.2.1,fun d => g d.symm,
    fun d => l.2.1 (Diagonal.unique h e q d a b),
    fun d => l.2.2.2 (Diagonal.unique h f.symm q d r t)⟩

lemma square_exists (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x u) (f : G.Adj x v)
    (n : u ≠ v) (q : ¬G.Adj u v) : ∃ y, circuit G x u y v := by
  have b : 1 < (Diagonal.common G u v).card := by
    rw [Diagonal.two h (Diagonal.mem_across.mpr ⟨n,q⟩)]
    decide
  obtain ⟨y,a,r⟩ := exists_mem_ne b x
  obtain ⟨p,t⟩ := Diagonal.mem_common.mp a
  exact ⟨y,r.symm,n,e,p,t.symm,f.symm⟩

lemma EdgeField.reconstruct (p : EdgeField G Z) (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x u) :
    ∃ i j k, 2 * Z x u = sphere G Z x i + sphere G Z x j - sphere G Z x k := by
  obtain ⟨v,w,a,b,n,m,r,s,t,d⟩ := other_sides h e
  obtain ⟨i,l⟩ := square_exists h e a n s
  obtain ⟨j,o⟩ := square_exists h e b m t
  obtain ⟨k,g⟩ := square_exists h a b r d
  exact ⟨i,j,k,by rw [p.pair_read h l,p.pair_read h o,p.pair_read h g]; ring⟩

lemma LocalExchange.divisible (p : LocalExchange G Z) (h : G.IsSRGWith 99 14 1 2)
    {d : ℤ} (z : ∀ i j, d ∣ Z i j) (i j : V) : 6*d ∣ sphere G Z i j := by
  have r (x y : V) : 6*d ∣ pairError G Z x y := by
    by_cases e : G.Adj x y
    · obtain ⟨u,a,b⟩ := Diagonal.triangle h e
      rw [p.error_formula h e a b]
      exact mul_dvd_mul (dvd_refl _) (by
        repeat' first | apply dvd_sub | apply dvd_add | exact z _ _)
    rw [p.field.error_out e]
    exact dvd_zero _
  have t (x y : V) : 6*d ∣ (pairError G Z * Matrix.of (edge G)) x y := by
    rw [Matrix.mul_apply]
    exact dvd_sum fun _ _ => dvd_mul_of_dvd_left (r _ _) _
  rw [p.recovery h,Matrix.sub_apply,Matrix.add_apply,Matrix.transpose_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply]
  exact dvd_sub (dvd_add (t _ _) (t _ _))
    (mul_dvd_mul (by decide : (6:ℤ) ∣ 12) (dvd_add (z _ _) (z _ _)))

lemma LocalExchange.powers (p : LocalExchange G Z) (h : G.IsSRGWith 99 14 1 2)
    (n : ℕ) (i j : V) : (3:ℤ)^n ∣ Z i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    by_cases e : G.Adj i j
    · obtain ⟨x,y,u,t⟩ := p.field.reconstruct h e
      rw [← mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0),t,show (2:ℤ) * 3^(n+1) = 6 * 3^n by ring]
      exact dvd_sub (dvd_add (p.divisible h ih i x) (p.divisible h ih i y))
        (p.divisible h ih i u)
    rw [p.field.1 e]
    exact dvd_zero _

theorem pair_rigidity (h : G.IsSRGWith 99 14 1 2) : RigidPairs G := by
  intro Z e s t
  have p : LocalExchange G Z := ⟨e,s,t⟩
  ext i j
  obtain ⟨n,q⟩ := pow_unbounded_of_one_lt (Z i j).natAbs (by decide : (1:ℕ) < 3)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (p.powers h n i j)
    (by simpa only [Int.natAbs_pow,show (3:ℤ).natAbs = 3 from rfl] using q)

end Conway99.Transport

