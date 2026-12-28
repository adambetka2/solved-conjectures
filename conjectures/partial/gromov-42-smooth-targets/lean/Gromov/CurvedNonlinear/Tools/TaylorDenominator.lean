module

public import Gromov.CurvedNonlinear.Tools.BracketRadius

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries
open scoped Classical

variable {ι R F : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : R →+* F} {D : ι → Derivation ℚ R R}
    {Q P : Ideal R} {h : R} {m : ℕ}

def shortEq (m : ℕ) {A : Type} [CommRing A] (f g : MvPowerSeries ι A) :=
  ∀ a : ι →₀ ℕ, a.degree < m → coeff a f = coeff a g

omit [Fintype ι] [CharZero F] in
lemma shortEq.mul {u v w z : MvPowerSeries ι F} (h : shortEq m u v) (k : shortEq m w z) :
    shortEq m (u*w) (v*z) := by
  intro a ha
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have he := Finset.mem_antidiagonal.mp hb
  have hh : b.1.degree + b.2.degree < m := by rw [← map_add,he];exact ha
  rw [h _ (by omega),k _ (by omega)]

omit [Fintype ι] [CharZero F] in
lemma shortEq.add {u v w z : MvPowerSeries ι F} (h : shortEq m u v) (k : shortEq m w z) :
    shortEq m (u+w) (v+z) := by
  intro a ha
  rw [map_add,map_add,h a ha,k a ha]

omit [Fintype ι] [CharZero F] in
lemma shortEq.left {u v : MvPowerSeries ι F} (h : shortEq m u v) (z : MvPowerSeries ι F) :
    shortEq m (z*u) (z*v) := shortEq.mul (fun _ _ => rfl) h

omit [CharZero F] [Algebra ℚ R] in
lemma short_fraction (hf : Slice.Fractions p) (m : ℕ) (g : MvPowerSeries ι F) :
    ∃ (d : R) (b : MvPowerSeries ι R), p d ≠ 0 ∧ shortEq m (C (p d) * g) (MvPowerSeries.map p b) := by
  let L := (Finsupp.finite_of_degree_lt (σ := ι) m).toFinset
  choose t a ht ha using fun i => hf (coeff i g)
  let d := ∏ i ∈ L, t i
  let b : MvPowerSeries ι R := fun i => a i * ∏ j ∈ L.erase i, t j
  refine ⟨d,b,by unfold d;rw [map_prod];exact Finset.prod_ne_zero_iff.mpr fun i _ => ht _,?_⟩
  intro i hi
  have hh : i ∈ L := by simpa [L] using hi
  rw [coeff_C_mul,coeff_map]
  change p d * _ = p (a i * _)
  rw [show d = _ from (Finset.mul_prod_erase L t hh).symm,map_mul,map_mul,ha]
  ring

def symbolicIdeal (D : ι → Derivation ℚ R R) (Q : Ideal R) :=
  Ideal.span (universalTaylor D '' (Q : Set R))

lemma taylor_image (hc : Commutes D) (p : R →+* F) (f : R) :
    MvPowerSeries.map p (universalTaylor D f) = Slice.taylor hc p f := by
  ext a
  rw [coeff_map,Slice.coeff_taylor]
  change p (_ * algebraMap ℚ R (Slice.fact a : ℚ)⁻¹) = _
  rw [map_mul,← RingHom.comp_apply,
    RingHom.ext_rat (p.comp (algebraMap ℚ R)) (algebraMap ℚ F),map_inv₀,map_natCast,div_eq_mul_inv]

theorem shadow_relation (hd : Commutes D) (hf : Slice.Fractions p)
    {G : MvPowerSeries ι F} (h : G ∈ Q.map (Slice.taylor hd p)) (m : ℕ) :
    ∃ (d : R) (B : MvPowerSeries ι R), p d ≠ 0 ∧ B ∈ symbolicIdeal D Q ∧
      shortEq m (C (p d) * G) (MvPowerSeries.map p B) := by
  change G ∈ Submodule.span _ (Slice.taylor hd p '' (Q : Set R)) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    refine ⟨1,universalTaylor D f,by simp,Ideal.subset_span (Set.mem_image_of_mem _ hf),?_⟩
    rw [taylor_image hd,map_one,map_one,one_mul]
    exact fun _ _ => rfl
  | zero =>
    refine ⟨1,0,by simp,Ideal.zero_mem _,?_⟩
    rw [mul_zero,map_zero]; exact fun _ _ => rfl
  | add x y _ _ hx hy =>
    obtain ⟨a,A,ha,hA,he⟩ := hx
    obtain ⟨b,B,hb,hB,he'⟩ := hy
    refine ⟨a*b,C b*A+C a*B,by rw [map_mul];exact mul_ne_zero ha hb,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hA) (Ideal.mul_mem_left _ _ hB),?_⟩
    rw [map_mul,map_mul,map_add,map_mul,map_mul,map_C,map_C,mul_add,
      mul_comm (C (p a)) (C (p b)),mul_assoc, mul_comm (C (p b)) (C (p a)),mul_assoc]
    exact (he.left _).add (he'.left _)
  | smul a x _ hx =>
    obtain ⟨b,B,hb,hB,he⟩ := hx
    obtain ⟨d,A,ha,ha'⟩ := short_fraction hf m a
    refine ⟨d*b,A*B,by rw [map_mul];exact mul_ne_zero ha hb,Ideal.mul_mem_left _ _ hB,?_⟩
    rw [smul_eq_mul,map_mul,map_mul,map_mul,mul_mul_mul_comm]
    exact ha'.mul he

theorem clear_taylor (hd : Commutes D) (hf : Slice.Fractions p)
    (hG : Slice.taylor hd p h ∈ Q.map (Slice.taylor hd p)) (m : ℕ) :
    ∃ (d : R) (B : MvPowerSeries ι R), p d ≠ 0 ∧ B ∈ symbolicIdeal D Q ∧
      ∀ a : ι →₀ ℕ, a.degree < m → coeff a (C d * universalTaylor D h - B) ∈ RingHom.ker p := by
  obtain ⟨d,B,hd',hb,he⟩ := shadow_relation hd hf hG m
  refine ⟨d,B,hd',hb,fun a ha => ?_⟩
  rw [RingHom.mem_ker,← coeff_map,map_sub,map_mul,map_C,taylor_image hd,map_sub,he _ ha,sub_self]

end Gromov.CurvedNonlinear.Characteristic.Simple
end
