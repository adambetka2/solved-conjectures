module

public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open scoped Classical

variable {A B : Type} [CommRing A] [CommRing B]
    {I : Ideal A} {h : A}

def powerKer (I : Ideal A) (h : A) (k : ℕ) : Ideal A where
  carrier := {x | h^k * x ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change h^k * (x+y) ∈ I
    rw [mul_add]
    exact I.add_mem hx hy
  smul_mem' := by
    intro x y hy
    change h^k * (x*y) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left _ hy

lemma regular_power [IsNoetherianRing A] (I : Ideal A) (h : A) :
    ∃ k : ℕ, ∀ b, h^(k+1) * b ∈ I → h^k * b ∈ I := by
  let f : ℕ →o Submodule A A :=
    { toFun := powerKer I h
      monotone' := by
        intro n m hnm b hb
        change h^m * b ∈ I
        rw [← Nat.sub_add_cancel hnm,pow_add,mul_assoc]
        exact I.mul_mem_left _ hb }
  obtain ⟨k,hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) f
  refine ⟨k,fun b hb => ?_⟩
  change b ∈ f k
  rw [hk (k+1) (by omega)]
  exact hb

structure boundedDivision (J : Ideal B) (H c : B) (k : ℕ) : Prop where
  scalar : ∀ b, c*b ∈ J → b ∈ J
  regular : ∀ b, H*b ∈ J → b ∈ J
  bound : ∀ x y (n : ℕ), H*y - c^n*x ∈ J → ∃ b, H*b - c^k*x ∈ J

lemma multiply_inverse (I : Ideal A) (d : A) (hd : IsUnit d) (x : A) (h : d*x ∈ I) :
    x ∈ I := by
  obtain ⟨e,he⟩ := hd.exists_left_inv
  have hh := I.mul_mem_left e h
  rwa [← mul_assoc,he,one_mul] at hh

theorem power_kernel_bound {u : B →+* A} {c H : B} {m k : ℕ}
    (hc : IsUnit (u c)) (hm : ∀ b, u H ^ (m+1) * b ∈ I → u H ^ m * b ∈ I)
    (hu : ∀ f, u f ∈ I ⊔ Ideal.span {u H^(m+1)} →
      c^k*f ∈ I.comap u ⊔ Ideal.span {H^(m+1)}) :
    boundedDivision ((powerKer I (u H) m).comap u) H c k := by
  constructor
  · intro b hb
    change u H^m * u (c*b) ∈ I at hb
    rw [map_mul,mul_left_comm] at hb
    exact multiply_inverse I _ hc _ hb
  · intro b hb
    apply hm
    change u H^m * u (H*b) ∈ I at hb
    rw [map_mul,← mul_assoc,← pow_succ] at hb
    exact hb
  intro x y n hy
  let L := I ⊔ Ideal.span {u H^(m+1)}
  change u H^m * u (H*y-c^n*x) ∈ I at hy
  rw [map_sub,map_mul,map_mul,map_pow,mul_sub,← mul_assoc,← pow_succ,
    mul_left_comm _ (u c ^ n)] at hy
  have hh : u (H^m*x) ∈ L := by
    rw [map_mul,map_pow]
    apply multiply_inverse L _ (hc.pow n)
    have hv : u H ^ (m+1) * u y ∈ L := Ideal.mem_sup_right
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    simpa using L.sub_mem hv (Ideal.mem_sup_left hy)
  obtain ⟨z,hz,r,hr,he⟩ := Submodule.mem_sup.mp (hu _ hh)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hr
  refine ⟨b,?_⟩
  have hg : H^m * (H*b - c^k*x) = -z := by
    rw [mul_sub,← mul_assoc,← pow_succ,← hb,mul_left_comm _ (c^k),← he]
    abel
  change u H^m * u (H*b - c^k*x) ∈ I
  rw [← map_pow,← map_mul,hg,map_neg]
  exact I.neg_mem hz

end Gromov.CurvedNonlinear.Characteristic.Simple
end
