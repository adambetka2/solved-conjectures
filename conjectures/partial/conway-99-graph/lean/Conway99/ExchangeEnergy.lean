module

public import Conway99.TargetBalance

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
variable {K : V → V → ℤ} {s : ℤ}

omit [DecidableEq V] in
lemma ExchangeLaw.row_zero (a : ExchangeLaw G K) (h : G.IsSRGWith 99 14 1 2) (i : V) :
    ∑ j, K i j = 0 := by
  let d (x : V) := ∑ j, K x j
  have E (x : V) : ∑ y, edge G x y * d y = -15 * d x := by
    have t := sum_congr (s₁ := univ) rfl (fun y _ => a x y)
    rw [sum_add_distrib,sum_comm,sum_comm (f := fun y z => K x z * edge G z y),
      sum_neg_distrib] at t
    simp only [← mul_sum,degree h,← sum_mul] at t
    unfold d
    linarith
  obtain ⟨x,_,m⟩ := exists_max_image (univ : Finset V) (fun y => |d y|) ⟨i,mem_univ i⟩
  have l : |∑ y, edge G x y * d y| ≤ ∑ y, edge G x y * |d x| := by
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun y hy => ?_)
    by_cases q : G.Adj x y
    · simpa [edge,q] using m y hy
    simp [edge,q]
  rw [E,abs_mul,← sum_mul,degree h] at l
  norm_num at l
  have v := m i (mem_univ i)
  exact abs_eq_zero.mp (show |d i| = 0 by linarith [abs_nonneg (d i)])

lemma ExchangeLaw.residual (a : ExchangeLaw G K) (h : G.IsSRGWith 99 14 1 2)
    (ss : ∀ i j, K i j ^ 2 = K j i ^ 2) (d : ∀ i, K i i = 0)
    (e : ∀ ⦃i j⦄, G.Adj i j → K i j = 0) : Residual G K := by
  have z (x : V) (hx : x ∉ rows K) (y : V) : K y x = 0 := by
    have t : K x = 0 := by simpa using hx
    have p := ss y x
    simp [t] at p
    exact p
  refine ⟨fun i => ⟨?_,a.row_zero h i,?_⟩,ss,d,fun hxy => e hxy⟩
  · intro j hj
    by_contra v
    exact mem_carrier.mp hj (z j v i)
  intro x hx
  have t := a i x
  simp only [z x hx,mul_zero,sum_const_zero,zero_add,neg_zero] at t
  rw [sum_congr rfl fun y _ => by rw [Rigidity.symm (G := G) x y,mul_comm]]
  exact t

lemma ExchangeLaw.divisible (a : ExchangeLaw G K) (p : ∀ i j, K i j = s * K j i)
    (s2 : s*s = 1) : 4 ∣ totalEnergy K := by
  let q (x : V) := ∑ y, ∑ z, edge G y z * K x y * K x z
  have ev (x : V) : ∃ t, q x = 2*t := by
    apply pairing_even (fun y z => edge G y z * K x y * K x z)
    · intro y z
      rw [Rigidity.symm (G := G) y z]
      ring
    · intro y
      simp [edge]
  choose t ht using ev
  have A (x y : V) : K x y ^ 2 =
      -(∑ z, edge G x z * K y x * K y z) - (∑ z, edge G y z * K x y * K x z) := by
    have eq (z : V) : edge G x z * K y x * K y z = (edge G x z * K z y) * K x y := by
      conv_rhs => rw [p z y,p x y]
      linear_combination -(edge G x z * K y x * K y z)*s2
    have eq' (z : V) : edge G y z * K x y * K x z = (K x z * edge G z y) * K x y := by
      rw [Rigidity.symm (G := G) y z]
      ring
    rw [sum_congr rfl fun z _ => eq z,sum_congr rfl fun z _ => eq' z,← sum_mul,← sum_mul]
    linear_combination K x y * a x y
  have E : totalEnergy K = -(∑ x, q x) - ∑ x, q x := by
    unfold totalEnergy energy
    simp_rw [A,sum_sub_distrib,sum_neg_distrib]
    rw [sum_comm (f := fun x y => ∑ z, edge G x z * K y x * K y z)]
  refine ⟨-(∑ x, t x),?_⟩
  simp only [E,ht,← mul_sum]
  ring

theorem exchange_energy (h : G.IsSRGWith 99 14 1 2) (a : ExchangeLaw G K)
    (p : ∀ i j, K i j = s * K j i) (s2 : s*s = 1)
    (d : ∀ i, K i i = 0) (e : ∀ ⦃i j⦄, G.Adj i j → K i j = 0)
    (n : K ≠ 0) : 144 ≤ totalEnergy K := by
  have r := a.residual h (fun i j => by
    rw [p i j,mul_pow,show s ^ 2 = 1 by rw [sq,s2],one_mul]) d e
  have q := r.strict h a n
  have t := a.divisible p s2
  omega

end Conway99.Transport
