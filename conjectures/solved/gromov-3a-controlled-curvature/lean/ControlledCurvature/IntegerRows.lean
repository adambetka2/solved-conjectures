module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.NatPrime
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Finset

namespace Gromov.Controlled

variable {q : ℕ} {u v : Fin q → ℤ}

private lemma common_power {k : ℕ} (hu : univ.gcd u = 1) {a : ℤ}
    (h : ∀ i, a ∣ (u i)^k) : IsUnit a := by
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hn
  have he : (p : ℤ) ∣ univ.gcd u := by
    refine dvd_gcd fun i _ => Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow (n := k) ?_)
    rw [← Int.natAbs_pow]
    exact hpa.trans (Int.natAbs_dvd_natAbs.mpr (h i))
  rw [hu,Int.natCast_dvd,Int.natAbs_one] at he
  exact hp.not_dvd_one he

private lemma integral_scale (hv : univ.gcd v = 1) {A B : ℤ}
    (h : ∀ i, B ∣ A * (v i)^2) : B ∣ A := by
  let w : Fin q → ℤ := fun i => (v i)^2
  have hunit : IsUnit (univ.gcd w) :=
    common_power (k := 2) hv (fun i => gcd_dvd (f := w) (mem_univ i))
  have he : B ∣ univ.gcd (fun i => A * w i) := dvd_gcd fun i _ => h i
  have hd := he.trans (gcd_mul_left' univ w A).dvd
  exact hd.trans (by simpa using mul_dvd_mul (dvd_refl A) (isUnit_iff_dvd_one.mp hunit))

private lemma even_of_circle {a b c : ℤ} (h : a^2+b^2=c^2) (hc : 2 ∣ c) : 2 ∣ a := by
  have he := congrArg (fun z : ℤ => z % 4) h
  change (a^2+b^2)%4 = c^2%4 at he
  rw [Int.add_emod,Int.sq_emod_four,Int.sq_emod_four,Int.sq_emod_four] at he
  omega

theorem integer_obstruction {A B : ℤ} {l : Fin q}
    (hu : univ.gcd u = 1) (hv : univ.gcd v = 1)
    (ha : 0 < A) (hb : 0 < B) {t e : ℤ} (heq : (q:ℤ)*e = 4*t)
    (ho : Odd t) (hs : Squarefree (3*t))
    (hr : 2*A = q*(u l)^2)
    (hh : ∀ i, B*(u i)^2 + A*(v i)^2 = B*(u l)^2)
    (h4 : 2*(q:ℤ)*(∑ i, (v i)^4) = 3*B^2) : False := by
  have hd : B ∣ A := by
    apply integral_scale hv
    intro i
    exact ⟨(u l)^2 - (u i)^2, by linarith [hh i]⟩
  obtain ⟨d,rfl⟩ := hd
  have hdpos : 0 < d := pos_of_mul_pos_right ha hb.le
  have hc (i) : (u i)^2 + d*(v i)^2 = (u l)^2 := by
    apply mul_left_cancel₀ hb.ne'
    linarith [hh i]
  have hB : 2*B*d = q*(u l)^2 := by linarith
  have hsq : 3*(q:ℤ)*(u l)^4 = d*d*(8*∑ i, (v i)^4) := by
    have hq : (q:ℤ) ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hr
      linarith
    apply mul_left_cancel₀ hq
    calc
      _ = 3*(2*B*d)^2 := by rw [hB]; ring
      _ = 4*d^2*(3*B^2) := by ring
      _ = _ := by rw [← h4]; ring
  have hf : 3*t*(u l)^4 = d*d*(2*e*(∑ i, (v i)^4)) := by
    have hh := congrArg (fun z : ℤ => e*z) hsq
    have hx := congrArg (fun z : ℤ => 3*z*(u l)^4) heq
    linarith only [hh,hx]
  have he := hs.dvd_of_squarefree_of_mul_dvd_mul_right
    (show d*d ∣ 3*t*(u l)^4 from ⟨_,hf⟩)
  have hone : d = 1 := by
    have hunit : IsUnit d := by
      apply common_power (k := 4) hu
      intro i
      have hi : d ∣ (u l)^2 - (u i)^2 := ⟨(v i)^2,by linarith [hc i]⟩
      rw [show (u i)^4 = (u l)^4 - ((u l)^2 - (u i)^2)*((u l)^2 + (u i)^2) by ring]
      exact dvd_sub he (dvd_mul_of_dvd_left hi _)
    rcases Int.isUnit_iff.mp hunit with h|h <;> omega
  subst d
  have hodd := Int.odd_iff.mp ho
  have hl : 2 ∣ u l := by
    have heven : 2 ∣ 3*t*(u l)^4 := ⟨e*(∑ i, (v i)^4),by linarith [hf]⟩
    have hmul := (show Prime (2:ℤ) from Int.prime_two).dvd_or_dvd heven
    rcases hmul with h | h
    · omega
    exact Int.prime_two.dvd_of_dvd_pow h
  have hu' : (2:ℤ) ∣ univ.gcd u := dvd_gcd fun i _ =>
    even_of_circle (by simpa using hc i : (u i)^2+(v i)^2=(u l)^2) hl
  rw [hu] at hu'
  omega

end Gromov.Controlled
end
