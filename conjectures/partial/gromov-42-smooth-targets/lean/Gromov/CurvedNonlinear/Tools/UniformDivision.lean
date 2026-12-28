module

public import Gromov.CurvedNonlinear.Tools.InitialExponents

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
    {Q G : Ideal R} {h : R} {m : ℕ}

def uniformLift (hd : Commutes D) (p : R →+* F) (Q : Ideal R) (c : R)
    (w : (ι →₀ ℕ) →+ ℕ) (k : ℕ) :=
  ∀ T : Ideal (MvPowerSeries ι R), RingHom.ker (undoWeight p w c) ≤ T →
    (∀ B ∈ symbolicIdeal D Q, dilation w c B ∈ T) →
      ∀ f, undoWeight p w c f ∈ Q.map (Slice.taylor hd p) → C c^k * f ∈ T

theorem uniform_division (hd : Commutes D) (hf : Slice.Fractions p)
    (Q : Ideal R) (hl : RingHom.ker p < G) :
    ∃ (c : R) (w : (ι →₀ ℕ) →+ ℕ) (k : ℕ), c ∈ G ∧ p c ≠ 0 ∧
      (∀ a, a ≠ 0 → 0 < w a) ∧ uniformLift hd p Q c w k := by
  let I := Q.map (Slice.taylor hd p)
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  obtain ⟨J,hJ,a,w,c,k,g,B,d,hA,hw,hc,hc',hB,hg,he⟩ := initial_family hd hf Q hl
  refine ⟨c,w,k,hc,hc',hw,?_⟩
  let u := undoWeight p w c
  intro T hT hB' f hf'
  have aux (x y : MvPowerSeries ι R) (hx : u x = u y) (hy : y ∈ T) : x ∈ T := by
    have hh : x - y ∈ RingHom.ker u := by rw [RingHom.mem_ker,map_sub,hx,sub_self]
    simpa using T.add_mem (hT hh) hy
  have hm (i : J) : C c^k * g i ∈ T := by
    apply aux _ _ _ (T.mul_mem_left (C (d i)) (hB' _ (hB i)))
    rw [map_mul,map_pow,map_mul,show u (C c) = _ from undo_C c,
      show u (C (d i)) = _ from undo_C _,show u (dilation w c _) = _ from undo_dilation hc' _]
    exact he i
  have hi (i : J) : u (g i) ∈ I := by
    have hl : symbolicIdeal D Q ≤ I.comap (MvPowerSeries.map p) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      change MvPowerSeries.map p (universalTaylor D x) ∈ I
      rw [taylor_image hd]
      exact Ideal.mem_map_of_mem _ hx
    have hh := Ideal.mul_mem_left I (C (p (d i))) (hl (hB i) :
      MvPowerSeries.map p (B i) ∈ I)
    rw [← he i] at hh
    have hv := Ideal.mul_mem_left I (C (p c)⁻¹ ^ k) hh
    rw [← mul_assoc,← mul_pow,← map_mul,inv_mul_cancel₀ hc',map_one,one_pow,one_mul] at hv
    exact hv
  obtain ⟨H,hH⟩ := series_division hg f
  let Z := f - ∑ j, g j * H j
  have hz : u Z = 0 := by
    have hz' : u Z ∈ I := by
      unfold Z
      rw [map_sub,map_sum]
      exact I.sub_mem hf' (I.sum_mem fun i _ => by rw [map_mul];exact I.mul_mem_right _ (hi i))
    by_contra hn
    obtain ⟨n,hna,hz⟩ := hA (u Z) hz' hn
    apply hz
    rw [show u = _ from rfl,undo_coeff,show coeff n Z = 0 from hH n hna,map_zero,mul_zero]
  have hu : C c^k * Z ∈ T := hT (by rw [RingHom.mem_ker,map_mul,show undoWeight p w c Z = 0 from hz,mul_zero])
  unfold Z at hu
  rw [mul_sub,Finset.mul_sum] at hu
  have hv := T.sum_mem (t := Finset.univ) (f := fun i => C c^k * (g i * H i))
    (fun i _ => by rw [← mul_assoc];exact T.mul_mem_right _ (hm i))
  simpa using T.add_mem hu hv

end Gromov.CurvedNonlinear.Characteristic.Simple
end
