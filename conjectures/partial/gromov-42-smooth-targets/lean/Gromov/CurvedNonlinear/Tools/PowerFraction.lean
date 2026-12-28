module

public import Gromov.CurvedNonlinear.Tools.ControlledPoint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open Polynomial
open scoped Classical

variable {A B : Type} [CommRing A] [CommRing B]
    {H t : A} {k : ℕ} {u : A →+* B} {z : B}

def prefixValue (u : A →+* B) (z : B) (a : ℕ → A) (n : ℕ) :=
  ∑ i ∈ Finset.range n, u (a i) * z^i

lemma prefix_lift (he : u H * z = u t ^ k) (a : ℕ → A) (n : ℕ) :
    ∃ b, (u H)^n * prefixValue u z a (n+1) = u b := by
  refine ⟨∑ i ∈ Finset.range (n+1), H^(n-i) * a i * (t^k)^i,?_⟩
  rw [prefixValue,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,← he,mul_pow,← mul_assoc,← Nat.sub_add_cancel hh,
    pow_add,Nat.add_sub_cancel]
  ring

lemma return_fraction (hc : clears H t k) (hi : Function.Injective u)
    (hu : IsUnit (u H)) (he : u H * z = u t ^ k) (a : ℕ → A) (m n : ℕ) (b d : A)
    (hd : u t ^ m * (prefixValue u z a n + u b * z^n) = u d) :
    ∃ f, prefixValue u z a n + u b * z^n = u f := by
  induction n generalizing b with
  | zero => exact ⟨b,by simp [prefixValue]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := prefix_lift he a n
    have hh : H ∣ t^(m+k*(n+1)) * b := by
      refine ⟨H^n * d - t^m * v,hi ?_⟩
      simp only [map_mul,map_pow,map_sub,← hd,← hv,pow_add,pow_mul,← he,mul_pow,pow_succ]
      ring
    obtain ⟨f,hf⟩ := hc.bound b _ hh
    have he' : u b * z = u f := by
      apply hu.mul_right_inj.mp
      rw [mul_left_comm (u H),he,mul_comm,← map_pow,← map_mul,hf,map_mul]
    have heq : prefixValue u z a (n+1) + u b * z^(n+1) =
        prefixValue u z a n + u (a n + f) * z^n := by
      rw [prefixValue,Finset.sum_range_succ,prefixValue,map_add,pow_succ',← mul_assoc,he']
      ring
    rw [heq] at hd ⊢
    exact ih _ hd

lemma fraction_dvd [Algebra A B] (hc : clears H t k)
    (hi : Function.Injective (algebraMap A B))
    (hu : IsUnit (algebraMap A B H)) (he : algebraMap A B H * z = algebraMap A B t ^ k)
    {x : B} (hx : x ∈ Algebra.adjoin A {z}) {d : A}
    (hd : algebraMap A B d = algebraMap A B t * x) : t ∣ d := by
  let u := algebraMap A B
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p,hp⟩ := hx
  have heq : x = prefixValue u z p.coeff (p.natDegree+1) := by
    have hh := congrArg (aeval z) (as_sum_range_C_mul_X_pow p)
    simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X] at hh
    exact hp.symm.trans hh
  obtain ⟨a,ha⟩ := return_fraction hc hi hu he p.coeff 1 (p.natDegree+1) 0 d (by
    simp only [map_zero,zero_mul,add_zero,pow_one]
    rw [← heq]; exact hd.symm)
  simp only [map_zero,zero_mul,add_zero] at ha
  exact ⟨a,hi (by rw [map_mul,← ha,← heq];exact hd)⟩

theorem power_extension (hc : clears H t k) :
    ∃ (L : Type) (_ : CommRing L) (v : A →+* L), v t ∈ nonZeroDivisors L ∧
      v H ∣ v t^k ∧ ∀ x, v t ∣ v x → t ∣ x := by
  let L := Localization.Away (H*t)
  let u := algebraMap A L
  have hh : H*t ∈ nonZeroDivisors A := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    rw [mul_assoc] at hx
    exact hc.scalar _ (hc.regular _ hx)
  have hi : Function.Injective u :=
    IsLocalization.injective L (Submonoid.powers_le.mpr hh)
  have hunit : IsUnit (u H * u t) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hu : IsUnit (u H) := isUnit_of_mul_isUnit_left hunit
  have ht : IsUnit (u t) := isUnit_of_mul_isUnit_right hunit
  obtain ⟨z,hz⟩ := (show u H ∣ u t^k from hu.dvd)
  let S := Algebra.adjoin A {z}
  let v := algebraMap A S
  refine ⟨S,_,v,?_,?_,?_⟩
  · apply mem_nonZeroDivisors_iff_left.mpr
    intro x hx
    apply Subtype.ext
    exact ht.mul_right_eq_zero.mp (congrArg S.val hx)
  · refine ⟨⟨z,Algebra.self_mem_adjoin_singleton A z⟩,?_⟩
    apply Subtype.ext
    change S.val (v t ^ k) = _
    rw [map_pow]
    exact hz
  intro x hx
  obtain ⟨b,hb⟩ := hx
  exact fraction_dvd hc hi hu hz.symm b.property (congrArg S.val hb)

end Gromov.CurvedNonlinear.Characteristic.Simple
end
