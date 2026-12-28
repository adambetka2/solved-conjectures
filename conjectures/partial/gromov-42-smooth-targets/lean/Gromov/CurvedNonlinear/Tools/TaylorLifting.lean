module

public import Gromov.CurvedNonlinear.Tools.PowerKernel
public import Gromov.CurvedNonlinear.Tools.UniformDivision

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
    {Q G : Ideal R} {h c : R} {m k : ℕ} {w : (ι →₀ ℕ) →+ ℕ} {hd : Commutes D}

def liftedSeries (D : ι → Derivation ℚ R R) (w : (ι →₀ ℕ) →+ ℕ) (c f : R) :=
  dilation w c (universalTaylor D f)

lemma lifted_series (hd : Commutes D) (hc : p c ≠ 0) (f : R) :
    undoWeight p w c (liftedSeries D w c f) = Slice.taylor hd p f := by
  rw [liftedSeries,undo_dilation hc,taylor_image hd]

lemma uniform_power (hc : p c ≠ 0)
    (hu : uniformLift hd p (Q ⊔ Ideal.span {h^(m+1)}) c w k) :
    ∀ f, undoWeight p w c f ∈ Q.map (Slice.taylor hd p) ⊔ Ideal.span {Slice.taylor hd p h^(m+1)} →
      C c^k*f ∈ (Q.map (Slice.taylor hd p)).comap (undoWeight p w c) ⊔
        Ideal.span {liftedSeries D w c h^(m+1)} := by
  let I := Q.map (Slice.taylor hd p)
  let T := I.comap (undoWeight p w c) ⊔ Ideal.span {liftedSeries D w c h^(m+1)}
  have hm : RingHom.ker (undoWeight p w c) ≤ T := by
    intro x hx
    apply Ideal.mem_sup_left
    change undoWeight p w c x ∈ I
    rw [RingHom.mem_ker.mp hx]
    exact I.zero_mem
  have hh (B : MvPowerSeries ι R) (hB : B ∈ symbolicIdeal D (Q ⊔ Ideal.span {h^(m+1)})) :
      dilation w c B ∈ T := by
    change B ∈ T.comap (dilation w c)
    suffices he : symbolicIdeal D (Q ⊔ Ideal.span {h^(m+1)}) ≤ T.comap (dilation w c) from he hB
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hz
    have hh : liftedSeries D w c x - liftedSeries D w c h^(m+1) * liftedSeries D w c b ∈
        I.comap (undoWeight p w c) := by
      rw [Ideal.mem_comap,map_sub,map_mul,map_pow,lifted_series hd hc,lifted_series hd hc,
        lifted_series hd hc,← he,hb,map_add,map_mul,map_pow,add_sub_cancel_right]
      exact Ideal.mem_map_of_mem _ hy
    change liftedSeries D w c x ∈ T
    exact (T.sub_mem_iff_left (Ideal.mem_sup_right
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ (liftedSeries D w c b))))).mp
      (Ideal.mem_sup_left hh)
  have he := hu T hm hh
  rw [Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_pow] at he
  exact he

lemma weighted_bound (hc : p c ≠ 0)
    (hu : uniformLift hd p (Q ⊔ Ideal.span {h^(m+1)}) c w k)
    (hm : ∀ b, Slice.taylor hd p h ^ (m+1) * b ∈ Q.map (Slice.taylor hd p) →
      Slice.taylor hd p h ^ m * b ∈ Q.map (Slice.taylor hd p)) :
    boundedDivision ((powerKer (Q.map (Slice.taylor hd p)) (Slice.taylor hd p h) m).comap
      (undoWeight p w c)) (liftedSeries D w c h) (C c) k := by
  have hh := uniform_power hc hu
  rw [← lifted_series hd (w := w) hc h] at hm hh ⊢
  apply power_kernel_bound _ hm hh
  rw [undo_C]
  exact (isUnit_iff_ne_zero.mpr hc).map _

end Gromov.CurvedNonlinear.Characteristic.Simple
end
